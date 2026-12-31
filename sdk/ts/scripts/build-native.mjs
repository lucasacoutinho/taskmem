#!/usr/bin/env node
// Builds `crates/taskmem-napi` for the current host and copies the `.node` addon into
// `sdk/ts/native/taskmem.<triple>.node` (and optionally into `sdk/ts/npm/<triple>/`).
import { spawnSync } from "node:child_process";
import { copyFileSync, existsSync, mkdirSync, readFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const sdkDir = path.resolve(__dirname, "..");
const repoRoot = path.resolve(sdkDir, "..", "..");

const args = new Set(process.argv.slice(2));
const release = args.has("--release");
const stageNpm = args.has("--stage-npm");

function detectLinuxLibc() {
  if (process.platform !== "linux") return undefined;
  try {
    const report = process.report?.getReport?.();
    if (typeof report === "object" && report !== null && "header" in report) {
      const header = report.header;
      if (header && typeof header === "object" && "glibcVersionRuntime" in header) {
        return header.glibcVersionRuntime ? "gnu" : "musl";
      }
    }
  } catch {
    // Fallback below
  }
  if (existsSync("/etc/alpine-release")) return "musl";
  try {
    const ldd = spawnSync("ldd", ["--version"], { encoding: "utf8" });
    if (`${ldd.stdout ?? ""}${ldd.stderr ?? ""}`.toLowerCase().includes("musl")) return "musl";
  } catch {
    // Assume glibc
  }
  return "gnu";
}

function hostTriple() {
  if (process.platform === "linux" && process.arch === "x64") {
    return `linux-x64-${detectLinuxLibc() ?? "gnu"}`;
  }
  if (process.platform === "linux" && process.arch === "arm64") {
    return `linux-arm64-${detectLinuxLibc() ?? "gnu"}`;
  }
  if (process.platform === "darwin" && process.arch === "arm64") {
    return "darwin-arm64";
  }
  if (process.platform === "win32" && process.arch === "x64") {
    return "win32-x64-msvc";
  }
  return `${process.platform}-${process.arch}`;
}

function cdylibFilename() {
  if (process.platform === "darwin") return "libtaskmem_napi.dylib";
  if (process.platform === "win32") return "taskmem_napi.dll";
  return "libtaskmem_napi.so";
}

const cargoArgs = ["build", "-p", "taskmem-napi", "--locked"];
if (release) cargoArgs.push("--release");

const env = { ...process.env };
if (env["RUSTC_WRAPPER"] === undefined) env["RUSTC_WRAPPER"] = "";

const build = spawnSync("cargo", cargoArgs, {
  cwd: repoRoot,
  env,
  stdio: "inherit",
});
if (build.status !== 0) {
  process.exit(build.status ?? 1);
}

const profile = release ? "release" : "debug";
const built = path.join(repoRoot, "target", profile, cdylibFilename());
if (!existsSync(built)) {
  console.error(`Expected compiled cdylib at ${built}`);
  process.exit(1);
}

const triple = hostTriple();
const fileName = `taskmem.${triple}.node`;
const nativeDir = path.join(sdkDir, "native");
mkdirSync(nativeDir, { recursive: true });
const dest = path.join(nativeDir, fileName);
copyFileSync(built, dest);
console.log(`Staged native addon -> ${path.relative(repoRoot, dest)}`);

if (stageNpm) {
  const pkgDir = path.join(sdkDir, "npm", triple);
  if (!existsSync(path.join(pkgDir, "package.json"))) {
    console.error(`No npm platform package directory at ${pkgDir}`);
    process.exit(1);
  }
  const pkg = JSON.parse(readFileSync(path.join(pkgDir, "package.json"), "utf8"));
  const pkgDest = path.join(pkgDir, pkg.main ?? fileName);
  copyFileSync(built, pkgDest);
  console.log(`Staged npm platform binary -> ${path.relative(repoRoot, pkgDest)}`);
}
