#!/usr/bin/env node
import { serveMcpStdio } from "../mcp.ts";
import { nativeVersion } from "../store.ts";
import type { McpServeOptions, RegisterPromotionMode } from "../types.ts";

const HELP = `Usage: taskmem-mcp [options]

Run TaskMem's stdio MCP server using the bundled Node-API native addon.

Options:
  --db <path>                   SQLite path (default: ~/.taskmem/memory.sqlite3)
  --namespace <name>            Memory namespace (default: default)
  --workspace <path>            Git checkout path for namespace binding
  --profile-owner <owner>       Shared user profile owner
  --tools <mode>                core | full | core,coordination | full,coordination
  --coordination                Enable coordination tools and MCP events extension
  --repository <id>             Canonical repository ID for scoped profile/reads
  --profile-only                Expose only the profile tool (unbound mode)
  --no-create                   Fail if the database file does not exist
  --register-promotion <mode>   auto | off
  --max-frame-bytes <n>         Maximum JSON-RPC frame size in bytes
  --version                     Print native TaskMem version and exit
  -h, --help                    Show this help message and exit
`;

function parseArgs(argv: readonly string[]): McpServeOptions | "help" | "version" {
  let dbPath: string | undefined = process.env["TASKMEM_DB"];
  let namespace: string | undefined = process.env["TASKMEM_NAMESPACE"];
  let workspace: string | undefined = process.env["TASKMEM_WORKSPACE"];
  let profileOwner: string | undefined = process.env["TASKMEM_PROFILE_OWNER"];
  let tools: McpServeOptions["tools"];
  let coordination: boolean | undefined;
  let repository: string | undefined;
  let profileOnly: boolean | undefined;
  let noCreate: boolean | undefined;
  let registerPromotion: RegisterPromotionMode | undefined;
  let maxFrameBytes: number | undefined;

  const takeValue = (flag: string, i: number, inline?: string): [string, number] => {
    if (inline !== undefined) return [inline, i];
    const next = argv[i + 1];
    if (next === undefined) {
      throw new Error(`Missing value for ${flag}`);
    }
    return [next, i + 1];
  };

  for (let i = 0; i < argv.length; i++) {
    const raw = argv[i]!;
    const eq = raw.indexOf("=");
    const flag = eq >= 0 ? raw.slice(0, eq) : raw;
    const inline = eq >= 0 ? raw.slice(eq + 1) : undefined;

    switch (flag) {
      case "-h":
      case "--help":
        return "help";
      case "--version":
        return "version";
      case "--db": {
        [dbPath, i] = takeValue(flag, i, inline);
        break;
      }
      case "--namespace": {
        [namespace, i] = takeValue(flag, i, inline);
        break;
      }
      case "--workspace": {
        [workspace, i] = takeValue(flag, i, inline);
        break;
      }
      case "--profile-owner": {
        [profileOwner, i] = takeValue(flag, i, inline);
        break;
      }
      case "--tools": {
        let val: string;
        [val, i] = takeValue(flag, i, inline);
        tools = val as McpServeOptions["tools"];
        break;
      }
      case "--coordination":
        coordination = true;
        break;
      case "--repository": {
        [repository, i] = takeValue(flag, i, inline);
        break;
      }
      case "--profile-only":
        profileOnly = true;
        break;
      case "--no-create":
        noCreate = true;
        break;
      case "--register-promotion": {
        let val: string;
        [val, i] = takeValue(flag, i, inline);
        if (val !== "auto" && val !== "off") {
          throw new Error(`Invalid --register-promotion value: ${val}`);
        }
        registerPromotion = val;
        break;
      }
      case "--max-frame-bytes": {
        let val: string;
        [val, i] = takeValue(flag, i, inline);
        const parsed = Number.parseInt(val, 10);
        if (!Number.isFinite(parsed) || parsed <= 0) {
          throw new Error(`Invalid --max-frame-bytes value: ${val}`);
        }
        maxFrameBytes = parsed;
        break;
      }
      default:
        throw new Error(`Unknown option: ${raw}`);
    }
  }

  return {
    ...(dbPath !== undefined ? { dbPath } : {}),
    ...(namespace !== undefined ? { namespace } : {}),
    ...(workspace !== undefined ? { workspace } : {}),
    ...(profileOwner !== undefined ? { profileOwner } : {}),
    ...(tools !== undefined ? { tools } : {}),
    ...(coordination !== undefined ? { coordination } : {}),
    ...(repository !== undefined ? { repository } : {}),
    ...(profileOnly !== undefined ? { profileOnly } : {}),
    ...(noCreate !== undefined ? { noCreate } : {}),
    ...(registerPromotion !== undefined ? { registerPromotion } : {}),
    ...(maxFrameBytes !== undefined ? { maxFrameBytes } : {}),
  };
}

async function main(): Promise<void> {
  const parsed = parseArgs(process.argv.slice(2));
  if (parsed === "help") {
    process.stdout.write(HELP);
    return;
  }
  if (parsed === "version") {
    process.stdout.write(`TaskMem ${nativeVersion()}\n`);
    return;
  }
  await serveMcpStdio(parsed);
}

main().catch((err) => {
  const msg = err instanceof Error ? err.message : String(err);
  process.stderr.write(`taskmem-mcp: ${msg}\n`);
  process.exit(1);
});
