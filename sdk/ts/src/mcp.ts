import { spawnSync } from "node:child_process";
import { accessSync, constants as fsConstants, existsSync, statSync } from "node:fs";
import { homedir } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { decodeNativeError } from "./errors.ts";
import { loadNativeAddon } from "./native.ts";
import type { McpServeOptions } from "./types.ts";

/**
 * Runs the Rust `rmcp` stdio MCP server in-process using the bundled N-API addon.
 * Intended to be called from a dedicated MCP server process (such as `dist/bin/taskmem-mcp.js`)
 * where Rust owns `stdin` and `stdout` exclusively.
 */
export async function serveMcpStdio(options: McpServeOptions = {}): Promise<void> {
  const addon = loadNativeAddon(options.nativePath);
  const payload: Record<string, unknown> = {};
  if (options.dbPath !== undefined) payload["db_path"] = options.dbPath;
  if (options.namespace !== undefined) payload["namespace"] = options.namespace;
  if (options.workspace !== undefined) payload["workspace"] = options.workspace;
  if (options.profileOwner !== undefined) payload["profile_owner"] = options.profileOwner;
  if (options.noCreate !== undefined) payload["no_create"] = options.noCreate;
  if (options.registerPromotion !== undefined) {
    payload["register_promotion"] = options.registerPromotion;
  }
  if (options.tools !== undefined) payload["tools"] = options.tools;
  if (options.coordination !== undefined) payload["coordination"] = options.coordination;
  if (options.maxFrameBytes !== undefined) payload["max_frame_bytes"] = options.maxFrameBytes;
  if (options.repository !== undefined) payload["repository"] = options.repository;
  if (options.profileOnly !== undefined) payload["profile_only"] = options.profileOnly;

  try {
    await addon.serveMcpStdio(JSON.stringify(payload));
  } catch (err) {
    throw decodeNativeError(err);
  }
}

function asarUnpacked(p: string): string {
  return p.replace(/app\.asar([/\\])/, "app.asar.unpacked$1");
}

/**
 * Resolves the executable JS script (`dist/bin/taskmem-mcp.js`, or `src/bin/taskmem-mcp.ts` in
 * source runs) that launches the embedded N-API MCP server.
 */
export function resolveMcpBinPath(): string {
  const here = path.dirname(fileURLToPath(import.meta.url));
  const distCandidate = asarUnpacked(path.join(here, "bin", "taskmem-mcp.js"));
  if (existsSync(distCandidate)) return distCandidate;
  const srcCandidate = path.join(here, "bin", "taskmem-mcp.ts");
  if (existsSync(srcCandidate)) return srcCandidate;
  return distCandidate;
}

export interface McpLaunchConfig {
  readonly command: string;
  readonly args: readonly string[];
  readonly env?: Readonly<Record<string, string>>;
}

export interface McpLaunchOptions extends McpServeOptions {
  /**
   * `"embedded"` (default) launches the SDK's built-in `taskmem-mcp` script backed by the N-API
   * addon (zero separate `taskmem` CLI binary required). `"binary"` launches a standalone `taskmem`
   * executable via `binaryPath` or `resolveTaskMemBinary()`.
   */
  readonly mode?: "embedded" | "binary";
  /** Override Node/Bun/Electron runtime executable for `"embedded"` mode. Defaults to `process.execPath`. */
  readonly runtimeCommand?: string;
  /** Explicit standalone `taskmem` binary path (implies `mode: "binary"` when set). */
  readonly binaryPath?: string;
}

function formatMcpArgs(options: McpServeOptions, isStandaloneBinary: boolean): string[] {
  const args: string[] = [];
  if (options.dbPath !== undefined) args.push("--db", options.dbPath);
  if (options.namespace !== undefined) args.push("--namespace", options.namespace);
  if (options.workspace !== undefined) args.push("--workspace", options.workspace);
  if (options.profileOwner !== undefined) args.push("--profile-owner", options.profileOwner);
  if (options.noCreate) args.push("--no-create");

  if (isStandaloneBinary) {
    args.push("mcp");
  }

  let toolsArg: string | undefined = options.tools;
  if (options.coordination) {
    if (!toolsArg) toolsArg = "core,coordination";
    else if (!toolsArg.includes("coordination")) toolsArg = `${toolsArg},coordination`;
  }
  if (toolsArg !== undefined) args.push("--tools", toolsArg);
  if (options.registerPromotion !== undefined) {
    args.push("--register-promotion", options.registerPromotion);
  }
  if (options.maxFrameBytes !== undefined) {
    args.push("--max-frame-bytes", String(options.maxFrameBytes));
  }
  if (!isStandaloneBinary) {
    if (options.repository !== undefined) args.push("--repository", options.repository);
    if (options.profileOnly) args.push("--profile-only");
  }
  return args;
}

/**
 * Builds a ready-to-spawn `{ command, args, env }` MCP stdio launch configuration for coding
 * agents (Claude Code, Codex, Antigravity, lbot Spaces, etc.).
 *
 * By default (`mode: "embedded"`), spawns `process.execPath` running the SDK's bundled
 * `taskmem-mcp` entrypoint backed by the N-API addon — no separate `taskmem` binary is needed.
 */
export function mcpLaunchConfig(options: McpLaunchOptions = {}): McpLaunchConfig {
  const mode = options.mode ?? (options.binaryPath ? "binary" : "embedded");
  if (mode === "binary") {
    const command = options.binaryPath ?? resolveTaskMemBinary()?.path ?? taskMemBinaryName();
    return {
      command,
      args: formatMcpArgs(options, true),
    };
  }

  const command = options.runtimeCommand ?? process.execPath;
  const binScript = resolveMcpBinPath();
  const env: Record<string, string> = {};
  if ("electron" in process.versions) {
    env["ELECTRON_RUN_AS_NODE"] = "1";
  }
  const nativePath = options.nativePath ?? process.env["TASKMEM_NAPI_PATH"];
  if (nativePath) {
    env["TASKMEM_NAPI_PATH"] = nativePath;
  }

  return {
    command,
    args: [binScript, ...formatMcpArgs(options, false)],
    ...(Object.keys(env).length > 0 ? { env } : {}),
  };
}

// ---------------------------------------------------------------------------
// Optional standalone `taskmem` binary discovery helpers

export type TaskMemBinarySource = "explicit" | "bundled" | "system";

export interface TaskMemBinaryCandidate {
  readonly source: TaskMemBinarySource;
  readonly path: string;
}

export interface ResolveTaskMemBinaryOptions {
  readonly binaryPath?: string;
  readonly env?: Readonly<Record<string, string | undefined>>;
  readonly platform?: NodeJS.Platform;
  readonly resourcesPath?: string | undefined;
  readonly entryDir?: string;
  readonly homeDir?: string;
  readonly verify?: (candidate: string) => boolean;
}

export function taskMemBinaryName(platform: NodeJS.Platform = process.platform): string {
  return platform === "win32" ? "taskmem.exe" : "taskmem";
}

function isExecutableFile(candidate: string, platform: NodeJS.Platform): boolean {
  try {
    const stat = statSync(candidate);
    if (!stat.isFile() || stat.size === 0) return false;
    if (platform !== "win32") accessSync(candidate, fsConstants.X_OK);
    return true;
  } catch {
    return false;
  }
}

export function taskMemBinaryCandidates(
  options: ResolveTaskMemBinaryOptions = {},
): readonly TaskMemBinaryCandidate[] {
  const env = options.env ?? process.env;
  const platform = options.platform ?? process.platform;
  const pathMod = platform === "win32" ? path.win32 : path.posix;
  const binName = taskMemBinaryName(platform);
  const pathDirs = (env["PATH"] ?? "").split(pathMod.delimiter).filter(Boolean);
  const onPath = (command: string): readonly string[] => {
    const file =
      platform === "win32" && !command.toLowerCase().endsWith(".exe") ? `${command}.exe` : command;
    return pathDirs.map((dir) => pathMod.join(dir, file));
  };

  const explicit = (options.binaryPath ?? env["TASKMEM_BIN"])?.trim() ?? "";
  const resourcesPath =
    "resourcesPath" in options
      ? options.resourcesPath
      : (process as NodeJS.Process & { resourcesPath?: string }).resourcesPath;
  const entryDir = options.entryDir ?? path.dirname(fileURLToPath(import.meta.url));
  const homeDir = options.homeDir ?? homedir();

  const hasDir = explicit.includes("/") || explicit.includes("\\");
  const raw: TaskMemBinaryCandidate[] = [
    ...(explicit.length === 0
      ? []
      : (hasDir ? [pathMod.resolve(explicit)] : onPath(explicit)).map((p) => ({
          source: "explicit" as const,
          path: p,
        }))),
    ...[
      ...(typeof resourcesPath === "string" && resourcesPath.length > 0
        ? [pathMod.join(resourcesPath, "bin", binName)]
        : []),
      pathMod.resolve(entryDir, "bin", binName),
      pathMod.resolve(entryDir, "..", "bin", binName),
    ].map((p) => ({ source: "bundled" as const, path: p })),
    ...[
      ...onPath("taskmem"),
      pathMod.join(homeDir, ".local", "share", "taskmem", "bin", binName),
      pathMod.join(homeDir, ".local", "bin", binName),
    ].map((p) => ({ source: "system" as const, path: p })),
  ];

  const seen = new Set<string>();
  return raw.filter((c) => {
    if (seen.has(c.path)) return false;
    seen.add(c.path);
    return true;
  });
}

export function resolveTaskMemBinary(
  options: ResolveTaskMemBinaryOptions = {},
): TaskMemBinaryCandidate | undefined {
  const platform = options.platform ?? process.platform;
  return taskMemBinaryCandidates(options).find(
    (c) => isExecutableFile(c.path, platform) && (options.verify?.(c.path) ?? true),
  );
}

export function isTaskMemBinaryRunnable(candidate: string, timeoutMs = 10_000): boolean {
  const run = spawnSync(candidate, ["--version"], {
    stdio: "ignore",
    timeout: timeoutMs,
    windowsHide: true,
  });
  return run.error === undefined && run.status === 0;
}
