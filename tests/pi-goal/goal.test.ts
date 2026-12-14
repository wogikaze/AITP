// Offline tests for .pi/extensions/goal.ts: a fake Pi API drives the real
// handlers. Run with: node --test tests/pi-goal/
import assert from "node:assert/strict";
import { test } from "node:test";
import goalExtension, {
	CONTEXT_MESSAGE,
	FOLLOWUP_MESSAGE,
	MAX_FOLLOWUPS,
	STATE_ENTRY,
	TOOL_NAME,
} from "../../.pi/extensions/goal.ts";

type Handler = (event: any, ctx: any) => any;

function harness(initialBranch: any[] = []) {
	const handlers = new Map<string, Handler[]>();
	const commands = new Map<string, any>();
	const tools = new Map<string, any>();
	const sent: { text: string; options?: any }[] = [];
	let branch = initialBranch;
	const notes: string[] = [];
	const status: { value?: string } = {};
	const counters = { appendEntry: 0 };
	const pi = {
		on(name: string, handler: Handler) {
			handlers.set(name, [...(handlers.get(name) ?? []), handler]);
			return () => {};
		},
		registerCommand(name: string, options: any) {
			commands.set(name, options);
		},
		registerTool(tool: any) {
			tools.set(tool.name, tool);
		},
		appendEntry(customType: string, data: unknown) {
			counters.appendEntry++;
			branch.push({ type: "custom", customType, data });
		},
		sendUserMessage(text: string, options?: any) {
			sent.push({ text, options });
		},
	};
	const state = { idle: true, pending: false };
	const ctx = {
		hasUI: true,
		isIdle: () => state.idle,
		hasPendingMessages: () => state.pending,
		sessionManager: { getBranch: () => branch },
		ui: {
			notify: (text: string) => notes.push(text),
			setStatus: (_key: string, value?: string) => {
				status.value = value;
			},
		},
	};
	goalExtension(pi as any);
	const emit = async (name: string, event: any = {}) => {
		let result: any;
		for (const handler of handlers.get(name) ?? []) result = (await handler({ type: name, ...event }, ctx)) ?? result;
		return result;
	};
	const command = (args: string) => commands.get("goal").handler(args, ctx);
	const tool = (params: any) => tools.get(TOOL_NAME).execute("id", params, undefined, undefined, ctx);
	/**
	 * Emit `agent_before_settle` as Pi does after an ordinary completed run: the
	 * transcript ends on an assistant message, so `canContinue` is false before
	 * any drafts. Returned drafts are committed to the branch like Pi does.
	 */
	const settle = async (overrides: any = {}) => {
		const appendsBefore = counters.appendEntry;
		const result = await emit("agent_before_settle", {
			entries: [],
			continue: false,
			outcome: "completed",
			context: { pendingMessages: [], canContinue: false },
			...overrides,
		});
		assert.equal(counters.appendEntry, appendsBefore, "boundary handlers must return drafts, not append");
		for (const draft of result?.entries ?? []) branch.push(draft);
		return result;
	};
	const lastState = () =>
		[...branch].reverse().find((e) => e.type === "custom" && e.customType === STATE_ENTRY)?.data.goal;
	const setBranch = (next: any[]) => {
		branch = next;
	};
	return { emit, command, tool, settle, sent, notes, status, state, lastState, setBranch, branch: () => branch };
}

test("/goal <text> persists an active goal and sends one kickoff as user input", async () => {
	const h = harness();
	await h.emit("session_start", { reason: "startup" });
	await h.command("make the tests pass");
	assert.equal(h.lastState().status, "active");
	assert.equal(h.lastState().text, "make the tests pass");
	assert.equal(h.sent.length, 1);
	assert.match(h.sent[0].text, /make the tests pass/);
	assert.equal(h.sent[0].options, undefined);
	assert.match(h.status.value ?? "", /goal: active 0\/5/);
	// The kickoff run gets no duplicate context message.
	assert.equal(await h.emit("before_agent_start", { messageType: "user", prompt: h.sent[0].text }), undefined);
	// Later user runs get the goal as a user-role context message, not system prompt.
	const start = await h.emit("before_agent_start", { messageType: "user", prompt: "hi" });
	assert.equal(start.message.customType, CONTEXT_MESSAGE);
	assert.equal(start.systemPrompt, undefined);
});

test("a completed final assistant reply (canContinue false) gets a follow-up", async () => {
	const h = harness();
	await h.command("goal");
	const result = await h.settle();
	assert.equal(result.continue, true);
	const [stateDraft, followup] = result.entries;
	// The new state is committed with the follow-up, as a boundary draft.
	assert.deepEqual([stateDraft.type, stateDraft.customType], ["custom", STATE_ENTRY]);
	assert.equal(stateDraft.data.goal.followups, 1);
	assert.deepEqual([followup.type, followup.customType, followup.display], ["custom_message", FOLLOWUP_MESSAGE, true]);
	assert.match(followup.content, /goal follow-up 1\/5/);
	assert.equal(h.lastState().followups, 1);
});

test("starting or resuming while busy is rejected without queuing anything", async () => {
	const h = harness();
	h.state.idle = false;
	await h.command("goal text");
	assert.equal(h.lastState(), undefined);
	assert.equal(h.sent.length, 0);
	assert.match(h.notes.at(-1) ?? "", /busy/);

	h.state.idle = true;
	await h.command("first goal");
	h.state.idle = false;
	// Replacing while busy changes nothing.
	await h.command("second goal");
	assert.equal(h.lastState().text, "first goal");
	// Pause, status and clear still work while busy.
	await h.command("pause");
	assert.equal(h.lastState().status, "paused");
	await h.command("status");
	assert.match(h.notes.at(-1) ?? "", /Goal \(paused\): first goal/);
	await h.command("resume");
	assert.equal(h.lastState().status, "paused");
	assert.match(h.notes.at(-1) ?? "", /busy/);
	await h.command("clear");
	assert.equal(h.lastState(), null);
	assert.equal(h.sent.length, 1);
});

test("follow-ups are bounded and then the goal pauses", async () => {
	const h = harness();
	await h.command("long goal");
	for (let i = 1; i <= MAX_FOLLOWUPS; i++) {
		const result = await h.settle();
		assert.equal(result.continue, true);
		assert.match(result.entries.at(-1).content, new RegExp(`${i}/${MAX_FOLLOWUPS}`));
	}
	const exhausted = await h.settle();
	assert.notEqual(exhausted.continue, true);
	assert.equal(h.lastState().status, "paused");
	assert.match(h.lastState().note, /automatic follow-ups/);
	assert.equal(await h.settle(), undefined);
});

test("follow-ups preserve earlier proposals and yield to queued input", async () => {
	const h = harness();
	await h.command("goal");
	const earlier = { type: "custom", customType: "other", data: 1 };
	const result = await h.settle({ entries: [earlier] });
	assert.deepEqual(result.entries[0], earlier);
	assert.equal(await h.settle({ context: { pendingMessages: [{}], canContinue: true } }), undefined);
	h.state.pending = true;
	assert.equal(await h.settle(), undefined);
	h.state.pending = false;
	assert.equal(await h.settle({ continue: true }), undefined);
	assert.equal(h.lastState().followups, 1);
});

test("errors and aborts pause the goal", async () => {
	const h = harness();
	await h.command("goal");
	const errored = await h.settle({ outcome: "error" });
	assert.notEqual(errored.continue, true);
	assert.equal(h.lastState().status, "paused");
	assert.match(h.lastState().note, /error/);
	await h.command("resume");
	assert.equal(h.lastState().status, "active");
	assert.equal(h.lastState().followups, 0);
	await h.emit("agent_settled", { aborted: true });
	assert.equal(h.lastState().status, "paused");
	assert.match(h.lastState().note, /aborted/);
});

test("pause, status, resume and clear", async () => {
	const h = harness();
	await h.command("");
	assert.match(h.notes.at(-1) ?? "", /No goal set/);
	await h.command("goal");
	await h.command("pause");
	assert.equal(h.lastState().status, "paused");
	assert.equal(await h.settle(), undefined);
	await h.command("status");
	assert.match(h.notes.at(-1) ?? "", /Goal \(paused\): goal/);
	await h.command("resume");
	assert.equal(h.sent.length, 2);
	assert.match(h.sent[1].text, /^Resume work/);
	await h.command("clear");
	assert.equal(h.lastState(), null);
	assert.equal(h.status.value, undefined);
	assert.equal(await h.settle(), undefined);
});

test("goal_update: achieved/blocked stop follow-ups; waiting stops until working", async () => {
	const h = harness();
	assert.equal((await h.tool({ status: "achieved", summary: "x" })).isError, true);
	await h.command("goal");
	assert.equal((await h.tool({ status: "achieved", summary: " " })).isError, true);
	assert.equal((await h.tool({ status: "working", summary: "x" })).isError, true);

	await h.tool({ status: "waiting", summary: "subagent review running" });
	assert.equal(h.lastState().status, "waiting");
	assert.equal(await h.settle(), undefined);
	// A notification run while waiting carries the goal context; no follow-up.
	const start = await h.emit("before_agent_start", { messageType: "custom", message: {} });
	assert.equal(start.message.customType, CONTEXT_MESSAGE);
	await h.tool({ status: "working", summary: "review arrived" });
	assert.equal((await h.settle()).continue, true);

	await h.tool({ status: "achieved", summary: "cargo test passes" });
	assert.equal(h.lastState().status, "achieved");
	assert.equal(await h.settle(), undefined);
	assert.equal((await h.tool({ status: "blocked", summary: "x" })).isError, true);
	await h.command("resume");
	assert.equal(h.lastState().status, "achieved");
});

test("goal_update rejects malformed parameters without changing the goal", async () => {
	const h = harness();
	await h.command("goal");
	for (const params of [undefined, {}, { status: "achieved" }, { status: 3, summary: "x" }, { status: "done", summary: "x" }, { status: "achieved", summary: 7 }]) {
		const result = await h.tool(params);
		assert.equal(result.isError, true, JSON.stringify(params));
		assert.equal(h.lastState().status, "active");
	}
	const ok = await h.tool({ status: "blocked", summary: "  needs credentials  " });
	assert.equal(ok.isError, undefined);
	assert.equal(h.lastState().note, "needs credentials");
});

test("state follows the active branch; a restored running goal comes back paused", async () => {
	const active = { type: "custom", customType: STATE_ENTRY, data: { goal: { text: "old", status: "active", followups: 2, maxFollowups: 5, updatedAt: 0 } } };
	const h = harness([active]);
	await h.emit("session_start", { reason: "startup" });
	assert.equal(h.lastState().status, "paused");
	assert.equal(h.lastState().followups, 2);
	assert.equal(h.sent.length, 0);
	assert.equal(await h.settle(), undefined);

	// /tree to a branch where the goal was later cleared: only that branch counts.
	h.setBranch([active, { type: "custom", customType: STATE_ENTRY, data: { goal: null } }]);
	await h.emit("session_tree", {});
	assert.equal(h.lastState(), null);
	assert.equal(h.status.value, undefined);
	await h.command("status");
	assert.match(h.notes.at(-1) ?? "", /No goal set/);

	// A branch without any goal entries has no goal.
	h.setBranch([{ type: "message" }]);
	await h.emit("session_tree", {});
	assert.equal(h.status.value, undefined);
	assert.equal(h.branch().length, 1);
});
