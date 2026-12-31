import { spawnSync } from "node:child_process";
import { existsSync } from "node:fs";
import { createRequire } from "node:module";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { TaskMemAddonLoadError } from "./errors.ts";

export interface NativeStoreHandle {
  readonly namespace: string;
  readonly profileOwner: string;
  readonly dbPath: string | null;
  readonly isClosed: boolean;
  call(op: string, paramsJson: string): Promise<string>;
  close(): Promise<void>;
}

export interface NativeAddon {
  openStore(optionsJson: string): Promise<NativeStoreHandle>;
  callStatic(op: string, paramsJson: string): Promise<string>;
  serveMcpStdio(optionsJson: string): Promise<void>;
  version(): string;
  namespaceForRootSync(root: string): string;
}

export interface PlatformBindingInfo {
  readonly triple: string;
  readonly packageName: string;
  readonly binaryFileName: string;
}

const SCOPE = "@lucasacoutinho";

function detectLinuxLibc(): "gnu" | "musl" {
  try {
    const report = (process as NodeJS.Process & { report?: { getReport?: () => unknown } }).report?.getReport?.();
    if (typeof report === "object" && report !== null && "header" in report) {
      const header = (report as { header?: { glibcVersionRuntime?: string } }).header;
      if (header && "glibcVersionRuntime" in header) {
        return header.glibcVersionRuntime ? "gnu" : "musl";
      }
    }
  } catch {
    // Fall back to filesystem / ldd detection.
  }
  if (existsSync("/etc/alpine-release")) return "musl";
  try {
    const ldd = spawnSync("ldd", ["--version"], { encoding: "utf8", timeout: 2000 });
    if (`${ldd.stdout ?? ""}${ldd.stderr ?? ""}`.toLowerCase().includes("musl")) {
      return "musl";
    }
  } catch {
    // Default to glibc on Linux.
  }
  return "gnu";
}

export function resolvePlatformBinding(
  platform: NodeJS.Platform = process.platform,
  arch: string = process.arch,
): PlatformBindingInfo | undefined {
  let triple: string | undefined;
  if (platform === "linux" && arch === "x64") {
    triple = `linux-x64-${detectLinuxLibc()}`;
  } else if (platform === "linux" && arch === "arm64") {
    triple = `linux-arm64-${detectLinuxLibc()}`;
  } else if (platform === "darwin" && arch === "arm64") {
    triple = "darwin-arm64";
  } else if (platform === "win32" && arch === "x64") {
    triple = "win32-x64-msvc";
  }
  if (!triple) return undefined;
  return {
    triple,
    packageName: `${SCOPE}/taskmem-${triple}`,
    binaryFileName: `taskmem.${triple}.node`,
  };
}

function asarUnpackedPath(candidate: string): string {
  return candidate.replace(/app\.asar([/\\])/, "app.asar.unpacked$1");
}

function devCdylibName(platform: NodeJS.Platform): string {
  if (platform === "darwin") return "libtaskmem_napi.dylib";
  if (platform === "win32") return "taskmem_napi.dll";
  return "libtaskmem_napi.so";
}

const addonCache = new Map<string, NativeAddon>();

export function loadNativeAddon(explicitPath?: string): NativeAddon {
  const envOverride = explicitPath ?? process.env["TASKMEM_NAPI_PATH"]?.trim() ?? "";
  const cacheKey = envOverride || "__default__";
  const cached = addonCache.get(cacheKey);
  if (cached) return cached;

  const require = createRequire(import.meta.url);
  const attempts: string[] = [];

  const tryLoad = (target: string): NativeAddon | undefined => {
    const resolved = asarUnpackedPath(target);
    try {
      const mod = require(resolved) as NativeAddon;
      if (mod && typeof mod.openStore === "function" && typeof mod.callStatic === "function") {
        addonCache.set(cacheKey, mod);
        return mod;
      }
      attempts.push(`${resolved}: loaded module did not expose expected TaskMem N-API bindings`);
    } catch (err) {
      attempts.push(`${resolved}: ${err instanceof Error ? err.message : String(err)}`);
    }
    return undefined;
  };

  if (envOverride.length > 0) {
    const loaded = tryLoad(path.resolve(envOverride));
    if (loaded) return loaded;
    throw new TaskMemAddonLoadError({
      class: "addon_load",
      cliType: "AddonLoadError",
      message: `Failed to load TaskMem native addon from explicit path '${envOverride}': ${attempts.join("; ")}`,
    });
  }

  const info = resolvePlatformBinding();
  const here = path.dirname(fileURLToPath(import.meta.url));
  const pkgRoot = path.resolve(here, "..");

  // 1. Installed optional platform package (standard npm / pnpm / Electron distribution).
  if (info) {
    try {
      const pkgEntry = require.resolve(info.packageName);
      const loaded = tryLoad(pkgEntry);
      if (loaded) return loaded;
    } catch (err) {
      attempts.push(`${info.packageName}: ${err instanceof Error ? err.message : String(err)}`);
    }

    // 2. Local staged `.node` inside sdk/ts/native/ or sdk/ts/npm/<triple>/.
    for (const candidate of [
      path.join(pkgRoot, "native", info.binaryFileName),
      path.join(pkgRoot, "npm", info.triple, info.binaryFileName),
    ]) {
      if (existsSync(asarUnpackedPath(candidate))) {
        const loaded = tryLoad(candidate);
        if (loaded) return loaded;
      }
    }
  }

  // 3. Monorepo Rust cargo target fallback during local development.
  const repoRoot = path.resolve(pkgRoot, "..", "..");
  const cdylib = devCdylibName(process.platform);
  for (const profile of ["release", "debug"] as const) {
    const candidate = path.join(repoRoot, "target", profile, cdylib);
    if (existsSync(candidate)) {
      const loaded = tryLoad(candidate);
      if (loaded) return loaded;
    }
  }

  const targetHint = info
    ? `Expected optional package '${info.packageName}' (${info.binaryFileName})`
    : `Unsupported platform ${process.platform}/${process.arch}`;
  throw new TaskMemAddonLoadError({
    class: "addon_load",
    cliType: "AddonLoadError",
    message: `Could not load the TaskMem native addon. ${targetHint}. Set TASKMEM_NAPI_PATH or run 'pnpm build:native' in sdk/ts. Attempts: ${attempts.join(" | ")}`,
  });
}
