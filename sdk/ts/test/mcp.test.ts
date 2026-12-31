import { spawn, spawnSync } from "node:child_process";
import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { createInterface } from "node:readline";
import { afterEach, describe, expect, it } from "vitest";
import {
  mcpLaunchConfig,
  nativeVersion,
  openStore,
  resolveMcpBinPath,
  resolveTaskMemBinary,
  taskMemBinaryCandidates,
} from "../src/index.ts";

const tempDirs: string[] = [];

function makeTempDir(prefix: string): string {
  const dir = mkdtempSync(path.join(tmpdir(), prefix));
  tempDirs.push(dir);
  return dir;
}

afterEach(() => {
  for (const dir of tempDirs.splice(0, tempDirs.length)) {
    rmSync(dir, { recursive: true, force: true, maxRetries: 5 });
  }
});

interface JsonRpcResponse {
  readonly jsonrpc: "2.0";
  readonly id?: number;
  readonly result?: Record<string, unknown>;
  readonly error?: { readonly code: number; readonly message: string };
}

class StdioMcpSession {
  readonly #proc;
  readonly #pending = new Map<number, (msg: JsonRpcResponse) => void>();
  #nextId = 1;
  #stderr = "";

  constructor(command: string, args: readonly string[], env?: Readonly<Record<string, string>>) {
    this.#proc = spawn(command, [...args], {
      env: { ...process.env, ...env },
      stdio: ["pipe", "pipe", "pipe"],
    });
    this.#proc.stderr.setEncoding("utf8");
    this.#proc.stderr.on("data", (chunk: string) => {
      this.#stderr += chunk;
    });
    const rl = createInterface({ input: this.#proc.stdout });
    rl.on("line", (line) => {
      const trimmed = line.trim();
      if (!trimmed) return;
      const msg = JSON.parse(trimmed) as JsonRpcResponse;
      if (typeof msg.id === "number") {
        const resolve = this.#pending.get(msg.id);
        if (resolve) {
          this.#pending.delete(msg.id);
          resolve(msg);
        }
      }
    });
  }

  get stderr(): string {
    return this.#stderr;
  }

  notify(method: string, params?: Record<string, unknown>): void {
    const payload =
      params !== undefined
        ? { jsonrpc: "2.0", method, params }
        : { jsonrpc: "2.0", method };
    this.#proc.stdin.write(`${JSON.stringify(payload)}\n`);
  }

  request(method: string, params?: Record<string, unknown>): Promise<JsonRpcResponse> {
    const id = this.#nextId++;
    const payload =
      params !== undefined
        ? { jsonrpc: "2.0", id, method, params }
        : { jsonrpc: "2.0", id, method };
    return new Promise<JsonRpcResponse>((resolve, reject) => {
      const timer = setTimeout(() => {
        this.#pending.delete(id);
        reject(new Error(`MCP request '${method}' timed out. stderr=${this.#stderr}`));
      }, 15_000);
      this.#pending.set(id, (msg) => {
        clearTimeout(timer);
        resolve(msg);
      });
      this.#proc.stdin.write(`${JSON.stringify(payload)}\n`);
    });
  }

  async close(): Promise<number | null> {
    this.#proc.stdin.end();
    return new Promise<number | null>((resolve) => {
      const timer = setTimeout(() => {
        this.#proc.kill("SIGKILL");
        resolve(null);
      }, 5_000);
      this.#proc.once("exit", (code) => {
        clearTimeout(timer);
        resolve(code);
      });
    });
  }
}

describe("Embedded N-API MCP server and launch helpers", () => {
  it("runs taskmem-mcp --version and --help cleanly", () => {
    const bin = path.resolve(import.meta.dirname, "..", "dist", "bin", "taskmem-mcp.js");
    const ver = spawnSync(process.execPath, [bin, "--version"], { encoding: "utf8" });
    expect(ver.status).toBe(0);
    expect(ver.stdout.trim()).toBe(`TaskMem ${nativeVersion()}`);

    const help = spawnSync(process.execPath, [bin, "--help"], { encoding: "utf8" });
    expect(help.status).toBe(0);
    expect(help.stdout).toContain("Usage: taskmem-mcp");
  });

  it("spawns embedded taskmem-mcp via mcpLaunchConfig and executes core + coordination tools end-to-end", async () => {
    const dir = makeTempDir("taskmem-mcp-e2e-");
    const dbPath = path.join(dir, "mcp.sqlite3");

    // Ensure dist/bin/taskmem-mcp.js is exercised directly (exact runtime consumer path).
    const distBin = path.resolve(import.meta.dirname, "..", "dist", "bin", "taskmem-mcp.js");
    const launch = mcpLaunchConfig({
      dbPath,
      namespace: "mcp-e2e",
      tools: "core,coordination",
    });
    expect(launch.command).toBe(process.execPath);
    expect(resolveMcpBinPath()).toMatch(/taskmem-mcp\.(js|ts)$/);
    // Replace src/bin/taskmem-mcp.ts with compiled dist/bin/taskmem-mcp.js so we test the shipped JS entrypoint.
    const args = [distBin, ...launch.args.slice(1)];

    const session = new StdioMcpSession(launch.command, args, launch.env);
    try {
      const init = await session.request("initialize", {
        protocolVersion: "2024-11-05",
        capabilities: {},
        clientInfo: { name: "sdk-vitest", version: "1.0.0" },
      });
      expect(init.error).toBeUndefined();
      const serverInfo = init.result?.["serverInfo"] as { name?: string; version?: string };
      expect(serverInfo.name).toBe("TaskMem");
      expect(serverInfo.version).toBe(nativeVersion());

      session.notify("notifications/initialized");

      const listRes = await session.request("tools/list", {});
      const tools = (listRes.result?.["tools"] as Array<{ name: string }>).map((t) => t.name);
      expect(tools).toEqual(
        expect.arrayContaining([
          "wake",
          "recall",
          "note",
          "fact",
          "lookup",
          "verify",
          "zoom",
          "stats",
          "changes",
          "lease_acquire",
          "lease_renew",
          "lease_release",
          "lease_status",
          "lease_drop",
        ]),
      );

      const noteCall = await session.request("tools/call", {
        name: "note",
        arguments: {
          text: "Ship embedded N-API MCP server without separate binary staging.",
          kind: "decision",
          source: "sdk/mcp-test",
        },
      });
      expect(noteCall.error).toBeUndefined();
      expect(noteCall.result?.["isError"]).not.toBe(true);

      const factCall = await session.request("tools/call", {
        name: "fact",
        arguments: {
          key: "mcp_mode",
          text: "embedded-napi",
          source: "sdk/mcp-test",
        },
      });
      expect(factCall.result?.["isError"]).not.toBe(true);

      const wakeCall = await session.request("tools/call", {
        name: "wake",
        arguments: { query: "embedded N-API MCP" },
      });
      const wakeContent = wakeCall.result?.["content"] as Array<{ text: string }>;
      expect(wakeContent[0]?.text).toContain("embedded N-API MCP server");

      const leaseCall = await session.request("tools/call", {
        name: "lease_acquire",
        arguments: { scope: "deploy:prod", holder: "bot-1", ttl_secs: 60 },
      });
      expect(leaseCall.result?.["isError"]).not.toBe(true);
      const leaseStructured = leaseCall.result?.["structuredContent"] as {
        acquired?: boolean;
        lease?: { scope: string; holder: string; epoch: number };
      };
      expect(leaseStructured.acquired).toBe(true);
      expect(leaseStructured.lease?.scope).toBe("deploy:prod");
    } finally {
      const code = await session.close();
      expect(code).toBe(0);
    }

    // Verify via in-process N-API store that MCP writes persisted cleanly.
    await using store = await openStore({ dbPath, namespace: "mcp-e2e" });
    const lookup = await store.lookup(["mcp_mode"]);
    expect(lookup.answer["mcp_mode"]).toBe("embedded-napi");
    const leases = await store.leaseStatus({ scope: "deploy:prod" });
    expect(leases.leases).toHaveLength(1);
    expect(leases.leases[0]?.holder).toBe("bot-1");
  });

  it("formats standalone binary launch configs and orders binary discovery candidates", () => {
    const cfg = mcpLaunchConfig({
      mode: "binary",
      binaryPath: "/opt/bin/taskmem",
      dbPath: "/tmp/demo.sqlite3",
      namespace: "demo",
      coordination: true,
      registerPromotion: "off",
      maxFrameBytes: 1_048_576,
    });
    expect(cfg).toEqual({
      command: "/opt/bin/taskmem",
      args: [
        "--db",
        "/tmp/demo.sqlite3",
        "--namespace",
        "demo",
        "mcp",
        "--tools",
        "core,coordination",
        "--register-promotion",
        "off",
        "--max-frame-bytes",
        "1048576",
      ],
    });

    const candidates = taskMemBinaryCandidates({
      binaryPath: "/explicit/taskmem",
      resourcesPath: "/app/resources",
      entryDir: "/app/dist",
      homeDir: "/home/tester",
      platform: "linux",
      env: { PATH: "/usr/local/bin:/usr/bin" },
    });

    expect(candidates[0]).toEqual({ source: "explicit", path: "/explicit/taskmem" });
    expect(candidates.some((c) => c.source === "bundled" && c.path === "/app/resources/bin/taskmem")).toBe(true);
    expect(candidates.some((c) => c.source === "system" && c.path === "/home/tester/.local/share/taskmem/bin/taskmem")).toBe(true);

    const winCandidates = taskMemBinaryCandidates({
      binaryPath: "C:\\explicit\\taskmem.exe",
      resourcesPath: "C:\\app\\resources",
      entryDir: "C:\\app\\dist",
      homeDir: "C:\\Users\\tester",
      platform: "win32",
      env: { PATH: "C:\\Tools;C:\\Windows\\System32" },
    });
    expect(winCandidates[0]).toEqual({ source: "explicit", path: "C:\\explicit\\taskmem.exe" });
    expect(winCandidates.some((c) => c.source === "bundled" && c.path === "C:\\app\\resources\\bin\\taskmem.exe")).toBe(true);
    expect(winCandidates.some((c) => c.source === "system" && c.path === "C:\\Tools\\taskmem.exe")).toBe(true);

    // Non-existent path returns undefined when nothing matches verify().
    const unresolved = resolveTaskMemBinary({
      binaryPath: "/definitely/missing/taskmem",
      env: { PATH: "" },
      homeDir: "/definitely/missing",
      resourcesPath: undefined,
      entryDir: "/definitely/missing",
      verify: () => false,
    });
    expect(unresolved).toBeUndefined();
  });
});
