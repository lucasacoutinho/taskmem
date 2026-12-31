#!/usr/bin/env node
// Validates `npm pack --dry-run --json` output for `@lucasacoutinho/taskmem`.
import { readFileSync } from "node:fs";

const raw = readFileSync(0, "utf8").trim();
const parsed = JSON.parse(raw);
const pack = Array.isArray(parsed) ? parsed[0] : parsed;
if (!pack || !Array.isArray(pack.files)) {
  console.error("Unexpected npm pack JSON output");
  process.exit(1);
}

const paths = new Set(pack.files.map((f) => f.path));
const required = [
  "package.json",
  "README.md",
  "dist/index.js",
  "dist/index.d.ts",
  "dist/effect/index.js",
  "dist/effect/index.d.ts",
  "dist/mcp.js",
  "dist/mcp.d.ts",
  "dist/bin/taskmem-mcp.js",
];

const missing = required.filter((p) => !paths.has(p));
if (missing.length > 0) {
  console.error("Missing required files in npm pack:", missing);
  process.exit(1);
}

const forbidden = [...paths].filter(
  (p) =>
    p.endsWith(".node") ||
    p.startsWith("src/") ||
    p.startsWith("test/") ||
    p.startsWith("native/") ||
    p.startsWith("npm/"),
);
if (forbidden.length > 0) {
  console.error("Unexpected files in root npm pack:", forbidden);
  process.exit(1);
}

console.log(`npm pack verified: ${pack.name}@${pack.version} (${pack.files.length} files, ${pack.size} bytes)`);
