#!/usr/bin/env node
// One-time local bootstrap for npm Trusted Publishing (OIDC).
// npmjs.com requires each package name to exist before a GitHub Actions Trusted Publisher can be
// configured in its web Settings -> Trusted Publisher tab.
//
// This script publishes a minimal `0.0.0-bootstrap` stub under `--tag bootstrap` (leaving `latest`
// untouched) for any of the 6 `@lucasacoutinho/taskmem*` packages that do not yet exist on npm,
// using your interactive `npm login` session (no long-lived NPM_TOKEN in GitHub Secrets).
import { spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const sdkDir = path.resolve(__dirname, "..");

const manifests = [
  path.join(sdkDir, "package.json"),
  path.join(sdkDir, "npm", "darwin-arm64", "package.json"),
  path.join(sdkDir, "npm", "linux-arm64-gnu", "package.json"),
  path.join(sdkDir, "npm", "linux-x64-gnu", "package.json"),
  path.join(sdkDir, "npm", "linux-x64-musl", "package.json"),
  path.join(sdkDir, "npm", "win32-x64-msvc", "package.json"),
];

const dryRun = process.argv.includes("--dry-run");

const who = spawnSync("npm", ["whoami"], { encoding: "utf8" });
if (!dryRun && who.status !== 0) {
  console.error("Not logged in to npm. Run `npm login` first (passkey/2FA web login), then re-run this script.");
  process.exit(1);
}
if (who.status === 0) {
  console.log(`Authenticated on npm as: ${who.stdout.trim()}`);
}

const pkgNames = [];
for (const manifestPath of manifests) {
  const pkg = JSON.parse(readFileSync(manifestPath, "utf8"));
  pkgNames.push(pkg.name);
  const encoded = pkg.name.replace("/", "%2F");
  const resp = await fetch(`https://registry.npmjs.org/${encoded}`);
  if (resp.status === 200) {
    console.log(`[skip] ${pkg.name} already exists on npm.`);
    continue;
  }
  if (resp.status !== 404) {
    console.error(`Unexpected HTTP ${resp.status} checking ${pkg.name}`);
    process.exit(1);
  }

  const stubDir = mkdtempSync(path.join(tmpdir(), "taskmem-npm-bootstrap-"));
  try {
    const stubPkg = {
      name: pkg.name,
      version: "0.0.0-bootstrap",
      description: pkg.description,
      license: pkg.license ?? "MIT",
      repository: pkg.repository,
      publishConfig: { access: "public" },
      ...(pkg.os ? { os: pkg.os } : {}),
      ...(pkg.cpu ? { cpu: pkg.cpu } : {}),
      ...(pkg.libc ? { libc: pkg.libc } : {}),
    };
    writeFileSync(path.join(stubDir, "package.json"), `${JSON.stringify(stubPkg, null, 2)}\n`, "utf8");
    writeFileSync(
      path.join(stubDir, "README.md"),
      `# ${pkg.name}\n\nBootstrap placeholder for npm OIDC Trusted Publishing. Real releases are published from GitHub Actions (\`lucasacoutinho/taskmem\`).\n`,
      "utf8",
    );

    const args = ["publish", "--access", "public", "--tag", "bootstrap"];
    if (dryRun) args.push("--dry-run");
    console.log(`[publish] ${pkg.name}@0.0.0-bootstrap${dryRun ? " (dry-run)" : ""}...`);
    const pub = spawnSync("npm", args, { cwd: stubDir, stdio: "inherit" });
    if (pub.status !== 0) {
      process.exit(pub.status ?? 1);
    }
  } finally {
    rmSync(stubDir, { recursive: true, force: true });
  }
}

console.log("\nConfigure GitHub Actions Trusted Publishing on each package:");
console.log("  Owner:       lucasacoutinho");
console.log("  Repository:  taskmem");
console.log("  Workflow:    release.yml");
console.log("  Environment: npm");
console.log("  (Then set Publishing access -> 'Require two-factor authentication and disallow tokens')\n");
for (const name of pkgNames) {
  console.log(`  https://www.npmjs.com/package/${name}/access`);
}
