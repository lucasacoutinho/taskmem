import { execFile } from "node:child_process";
import { randomUUID } from "node:crypto";
import { homedir } from "node:os";
import { join } from "node:path";
import type { ExtensionAPI } from "@oh-my-pi/pi-coding-agent";

export default function (pi: ExtensionAPI) {
  pi.on("input", async (event, ctx) => {
    if (event.source !== "interactive" || !ctx.hasUI || event.images?.length) return;
    const payload = {
      hook_event_name: "UserPromptSubmit", session_id: ctx.sessionManager.getSessionId(),
      turn_id: randomUUID(), cwd: ctx.cwd, source: event.source, prompt: event.text,
    };
    const message = await new Promise<string>((resolve) => {
      const child = execFile(join(homedir(), ".local/share/taskmem/venv/bin/taskmem-harness"), ["omp"],
        { timeout: 3000, maxBuffer: 16384 }, (err, out) => resolve(err ? "TaskMem hook unavailable." : out.trim()));
      child.stdin?.on("error", () => {});
      child.stdin?.end(JSON.stringify(payload));
    });
    if (message) ctx.ui.notify(message, "info");
  });
}
