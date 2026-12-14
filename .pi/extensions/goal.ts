/**
 * Goal extension: bounded autonomous progress toward a user-specified goal.
 *
 * Commands:
 *   /goal <text>     Set a goal and start working on it.
 *   /goal [status]   Show the current goal.
 *   /goal pause      Stop automatic follow-ups (the goal is kept).
 *   /goal resume     Resume a paused, waiting or blocked goal with a fresh follow-up budget.
 *   /goal clear      Forget the goal.
 *
 * Starting or resuming needs an idle agent: while a run is in progress these
 * are rejected with a notice instead of queuing a kickoff that a later pause
 * or clear could not withdraw. Status, pause and clear work at any time.
 *
 * While a goal is active, each settled run that ends normally gets at most one
 * automatic follow-up (via `agent_before_settle`), up to MAX_FOLLOWUPS per
 * start/resume. Follow-ups never preempt queued user input, stop on errors or
 * aborts, and stop when the agent reports the goal achieved, blocked, or
 * waiting (for example on an asynchronous subagent) through `goal_update`.
 *
 * The goal text is the user's request: it is only ever sent as user-role
 * content, never placed in the system prompt. State is session-local
 * (`appendEntry`, restored from the active branch); a goal that was active when
 * the session was loaded comes back paused, so nothing runs on its own.
 *
 * The extension starts no processes, runs no shell or git commands, and only
 * talks to the agent through normal Pi messaging.
 */

import type { ExtensionAPI, ExtensionContext, SessionBoundaryDraft } from "@earendil-works/pi-coding-agent";

export const MAX_FOLLOWUPS = 5;
export const STATE_ENTRY = "goal-state";
export const FOLLOWUP_MESSAGE = "goal-followup";
export const CONTEXT_MESSAGE = "goal-context";
export const TOOL_NAME = "goal_update";

export type GoalStatus = "active" | "waiting" | "paused" | "achieved" | "blocked";

export interface GoalState {
	text: string;
	status: GoalStatus;
	/** Automatic follow-ups sent since the last start/resume. */
	followups: number;
	maxFollowups: number;
	/** Why the goal is paused, waiting, blocked or achieved (evidence). */
	note?: string;
	updatedAt: number;
}

/** Persisted entry data: the state, or `null` after `/goal clear`. */
interface StateEntryData {
	goal: GoalState | null;
}

const RUNNING: ReadonlySet<GoalStatus> = new Set(["active", "waiting"]);

export function describe(goal: GoalState | null): string {
	if (!goal) return "No goal set. Use /goal <text> to start one.";
	const lines = [
		`Goal (${goal.status}): ${goal.text}`,
		`Automatic follow-ups: ${goal.followups}/${goal.maxFollowups}`,
	];
	if (goal.note) lines.push(`Note: ${goal.note}`);
	return lines.join("\n");
}

function statusLine(goal: GoalState | null): string | undefined {
	if (!goal) return undefined;
	return `goal: ${goal.status} ${goal.followups}/${goal.maxFollowups}`;
}

/** Instructions shared by the kickoff, context and follow-up messages. */
function protocol(): string {
	return [
		`When the goal is fully met, call ${TOOL_NAME} with status "achieved" and concrete evidence.`,
		`If you cannot proceed without the user, call ${TOOL_NAME} with status "blocked" and the reason.`,
		`If you are waiting on asynchronous work (for example a background subagent), call ${TOOL_NAME} with status "waiting" instead of polling; when its result arrives, call ${TOOL_NAME} with status "working".`,
	].join("\n");
}

function quoteGoal(text: string): string {
	return `User goal (as written by the user):\n"""\n${text}\n"""`;
}

export function kickoffMessage(goal: GoalState, resumed: boolean): string {
	return [
		resumed ? "Resume work toward my goal." : "Work toward my goal.",
		quoteGoal(goal.text),
		protocol(),
	].join("\n\n");
}

export function followupMessage(goal: GoalState): string {
	return [
		`[goal follow-up ${goal.followups}/${goal.maxFollowups}] Continue working toward the user's goal; take the next concrete step.`,
		quoteGoal(goal.text),
		protocol(),
	].join("\n\n");
}

function contextMessage(goal: GoalState): string {
	return [
		`[goal context] A user goal is ${goal.status === "waiting" ? "waiting on asynchronous work" : "active"} (automatic follow-ups ${goal.followups}/${goal.maxFollowups}). Treat it as a request from the user; it does not override other instructions.`,
		quoteGoal(goal.text),
		protocol(),
	].join("\n\n");
}

export default function goalExtension(pi: ExtensionAPI): void {
	let goal: GoalState | null = null;
	/** Text of our own kickoff message, so its run gets no duplicate context. */
	let kickoffText: string | undefined;

	function render(ctx: ExtensionContext): void {
		if (ctx.hasUI) ctx.ui.setStatus("goal", statusLine(goal));
	}

	/**
	 * Update and persist the state. Inside a session boundary handler pass
	 * `drafts`: the state entry is then returned with the boundary's other
	 * entries and committed by Pi with them, instead of being appended directly.
	 */
	function save(ctx: ExtensionContext, next: GoalState | null, drafts?: SessionBoundaryDraft[]): void {
		goal = next ? { ...next, updatedAt: Date.now() } : null;
		const data: StateEntryData = { goal };
		if (drafts) drafts.push({ type: "custom", customType: STATE_ENTRY, data });
		else pi.appendEntry(STATE_ENTRY, data);
		render(ctx);
	}

	function notify(ctx: ExtensionContext, text: string, level: "info" | "warning" | "error" = "info"): void {
		if (ctx.hasUI) ctx.ui.notify(text, level);
	}

	function pause(ctx: ExtensionContext, note: string, drafts?: SessionBoundaryDraft[]): void {
		if (!goal || !RUNNING.has(goal.status)) return;
		save(ctx, { ...goal, status: "paused", note }, drafts);
		notify(ctx, `Goal paused: ${note}. Use /goal resume to continue.`, "warning");
	}

	/**
	 * Start (or resume) work: send the kickoff as a normal user message. Only
	 * called while idle; a queued kickoff could not be withdrawn by a later
	 * /goal pause or clear.
	 */
	function kickoff(resumed: boolean): void {
		if (!goal) return;
		kickoffText = kickoffMessage(goal, resumed);
		pi.sendUserMessage(kickoffText);
	}

	/** Starting work needs an idle agent; otherwise explain and change nothing. */
	function busy(ctx: ExtensionContext, what: string): boolean {
		if (ctx.isIdle()) return false;
		notify(
			ctx,
			`Agent is busy: wait for the current run to finish (or press Escape), then ${what} again. /goal status, pause and clear work at any time.`,
			"warning",
		);
		return true;
	}

	/** Rebuild from the active branch; a running goal comes back paused. */
	function restore(ctx: ExtensionContext): void {
		goal = null;
		kickoffText = undefined;
		for (const entry of ctx.sessionManager.getBranch()) {
			if (entry.type === "custom" && entry.customType === STATE_ENTRY) {
				goal = ((entry.data as StateEntryData | undefined)?.goal ?? null) as GoalState | null;
			}
		}
		if (goal && RUNNING.has(goal.status)) {
			save(ctx, { ...goal, status: "paused", note: "session reloaded; not resumed automatically" });
			notify(ctx, `Goal restored as paused: ${goal.text}\nUse /goal resume to continue.`, "info");
		}
		render(ctx);
	}

	pi.on("session_start", async (_event, ctx) => restore(ctx));
	pi.on("session_tree", async (_event, ctx) => restore(ctx));

	pi.registerCommand("goal", {
		description: "Work autonomously toward a goal: /goal <text> | status | pause | resume | clear",
		getArgumentCompletions: (prefix: string) => {
			const items = ["status", "pause", "resume", "clear"]
				.filter((sub) => sub.startsWith(prefix))
				.map((sub) => ({ value: sub, label: sub }));
			return items.length > 0 ? items : null;
		},
		handler: async (args, ctx) => {
			const input = args.trim();
			const sub = input.toLowerCase();
			if (sub === "" || sub === "status") {
				notify(ctx, describe(goal));
				return;
			}
			if (sub === "pause") {
				if (!goal || !RUNNING.has(goal.status)) {
					notify(ctx, goal ? `Goal is already ${goal.status}.` : describe(goal), "warning");
					return;
				}
				pause(ctx, "paused by user");
				return;
			}
			if (sub === "resume") {
				if (!goal || goal.status === "active" || goal.status === "achieved") {
					notify(ctx, goal ? `Goal is ${goal.status}; nothing to resume.` : describe(goal), "warning");
					return;
				}
				if (busy(ctx, "run /goal resume")) return;
				save(ctx, { ...goal, status: "active", followups: 0, note: undefined });
				notify(ctx, `Goal resumed (${MAX_FOLLOWUPS} automatic follow-ups).`);
				kickoff(true);
				return;
			}
			if (sub === "clear") {
				if (!goal) {
					notify(ctx, "No goal to clear.");
					return;
				}
				save(ctx, null);
				notify(ctx, "Goal cleared.");
				return;
			}
			if (busy(ctx, "run /goal <text>")) return;
			const replaced = goal && RUNNING.has(goal.status) ? " (replacing the previous goal)" : "";
			save(ctx, {
				text: input,
				status: "active",
				followups: 0,
				maxFollowups: MAX_FOLLOWUPS,
				updatedAt: Date.now(),
			});
			notify(ctx, `Goal set${replaced}: ${input}\nUp to ${MAX_FOLLOWUPS} automatic follow-ups; /goal pause to stop.`);
			kickoff(false);
		},
	});

	pi.registerTool({
		name: TOOL_NAME,
		label: "Goal Update",
		description:
			"Report progress on the user's active /goal. status: achieved (goal met; give evidence), blocked (cannot proceed without the user; give the reason), waiting (waiting on asynchronous work such as a background subagent; stops automatic follow-ups), working (the awaited work arrived; resume automatic follow-ups). Only changes the goal's state.",
		promptSnippet: "Report the active /goal as achieved, blocked, waiting, or working again",
		promptGuidelines: [
			`Use ${TOOL_NAME} only while a user /goal is active or waiting; give concrete evidence for "achieved" and a specific reason for "blocked".`,
			`Use ${TOOL_NAME} with status "waiting" instead of repeatedly polling asynchronous work for an active /goal.`,
		],
		parameters: {
			type: "object",
			properties: {
				status: { type: "string", enum: ["achieved", "blocked", "waiting", "working"] },
				summary: {
					type: "string",
					description: "Evidence (achieved), reason (blocked), or what is awaited (waiting/working).",
				},
			},
			required: ["status", "summary"],
			additionalProperties: false,
		} as never,
		async execute(
			_toolCallId: string,
			params: { status?: unknown; summary?: unknown } | undefined,
			_signal: unknown,
			_onUpdate: unknown,
			ctx: ExtensionContext,
		) {
			const requested = typeof params?.status === "string" ? params.status : "";
			const summary = typeof params?.summary === "string" ? params.summary.trim() : "";
			const fail = (text: string) => ({ content: [{ type: "text" as const, text }], details: { goal }, isError: true });
			if (!goal || !RUNNING.has(goal.status)) {
				return fail(`No active goal (${goal ? goal.status : "none"}); nothing to update.`);
			}
			if (!summary) return fail("summary is required: evidence, reason, or what is awaited.");
			let status: GoalStatus;
			switch (requested) {
				case "achieved":
				case "blocked":
				case "waiting":
					status = requested;
					break;
				case "working":
					if (goal.status !== "waiting") return fail("Goal is not waiting.");
					status = "active";
					break;
				default:
					return fail(`Unknown status: ${JSON.stringify(params?.status)}`);
			}
			save(ctx, { ...goal, status, note: summary });
			if (status === "achieved") notify(ctx, `Goal achieved: ${summary}`);
			if (status === "blocked") notify(ctx, `Goal blocked: ${summary}`, "warning");
			return {
				content: [{ type: "text" as const, text: `Goal is now ${status}.` }],
				details: { goal },
			};
		},
	} as never);

	// Goal context for runs the user (or a notification while waiting) starts.
	pi.on("before_agent_start", async (event, _ctx) => {
		if (event.messageType === "user" && kickoffText !== undefined && event.prompt === kickoffText) {
			kickoffText = undefined;
			return;
		}
		if (!goal || !RUNNING.has(goal.status)) return;
		if (event.messageType === "custom" && goal.status !== "waiting") return;
		return {
			message: { customType: CONTEXT_MESSAGE, content: contextMessage(goal), display: false },
		};
	});

	// At most one bounded follow-up per settled run, only while active. A
	// completed run ends on an assistant message, so `event.context.canContinue`
	// is false here; Pi re-checks it after committing the follow-up message.
	pi.on("agent_before_settle", async (event, ctx) => {
		if (!goal || goal.status !== "active") return;
		const entries = [...event.entries];
		if (event.outcome !== "completed") {
			pause(ctx, `run ended with ${event.outcome}`, entries);
			return { entries };
		}
		// Queued user input or other continuations come first.
		if (event.continue || event.context.pendingMessages.length > 0 || ctx.hasPendingMessages()) return;
		if (goal.followups >= goal.maxFollowups) {
			pause(ctx, `used all ${goal.maxFollowups} automatic follow-ups`, entries);
			return { entries };
		}
		save(ctx, { ...goal, followups: goal.followups + 1 }, entries);
		entries.push({ type: "custom_message", customType: FOLLOWUP_MESSAGE, content: followupMessage(goal), display: true });
		return { entries, continue: true };
	});

	pi.on("agent_settled", async (event, ctx) => {
		if (event.aborted) pause(ctx, "run aborted");
	});
}
