import { execFile } from "node:child_process";
import { randomUUID } from "node:crypto";
import { homedir } from "node:os";
import { join } from "node:path";
import type { ExtensionAPI } from "@oh-my-pi/pi-coding-agent";

const harness = join(homedir(), ".local/share/taskmem/venv/bin/taskmem-harness");

function send(payload: object): Promise<string> {
  return new Promise<string>((resolve) => {
    const child = execFile(harness, ["omp"], { timeout: 3000, maxBuffer: 16384 },
      (err, out) => resolve(err ? "TaskMem hook unavailable." : out.trim()));
    child.stdin?.on("error", () => {});
    child.stdin?.end(JSON.stringify(payload));
  });
}

export default function (pi: ExtensionAPI) {
  pi.on("input", async (event, ctx) => {
    if (event.source !== "interactive" || !ctx.hasUI || event.images?.length) return;
    const message = await send({
      hook_event_name: "UserPromptSubmit", session_id: ctx.sessionManager.getSessionId(),
      turn_id: randomUUID(), cwd: ctx.cwd, source: event.source, prompt: event.text,
    });
    if (message) ctx.ui.notify(message, "info");
  });

  // agent_end fires when the agent loop settles. A retry or continuation sets willContinue,
  // and subagents and print or RPC runs do not use the "tui" mode.
  let sent = 0;
  pi.on("agent_end", (event, ctx) => {
    if (event.willContinue === true || ctx.mode !== "tui") return;
    const last = event.messages.findLast((m) => m.role === "assistant");
    if (last?.role !== "assistant" || last.stopReason !== "stop" || last.timestamp === sent) return;
    sent = last.timestamp;
    let text = "";
    for (const part of last.content) if (part.type === "text") text += part.text;
    void send({
      hook_event_name: "Stop", source: "interactive", session_id: ctx.sessionManager.getSessionId(),
      cwd: ctx.cwd, last_assistant_message: text,
    });
  });
}
