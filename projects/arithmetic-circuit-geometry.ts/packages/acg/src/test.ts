import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import test from "node:test";

import {
    adversarialPair,
    audit,
    figure,
    replay,
    allEncodings,
    collisionTrace,
    digest,
    encodingTable,
    firstCollision,
    validateCase,
    type Case,
} from "./index.js";

const sendAll: Case = {
    schema: "acg.case/v1",
    id: "eq-2-send-all",
    claim: "protocol.eq.oneway",
    ports: ["A", "B"],
    task: { kind: "eq.bits", width: 2, output: "B" },
    model: { rounds: 1, randomness: "none", error: "exact", cost: "worst-bits" },
    protocol: { from: "A", to: "B", encode: "identity", decode: "equals" },
};

const firstBit: Case = {
    ...sendAll,
    id: "eq-2-first-bit",
    protocol: { from: "A", to: "B", encode: "first-bit", decode: "equals" },
};

test("fixtures validate and expand to tables", () => {
    assert.equal(validateCase(sendAll), null);
    assert.equal(validateCase(firstBit), null);
    assert.deepEqual(encodingTable(sendAll), [0, 1, 2, 3]);
    assert.deepEqual(encodingTable(firstBit), [0, 0, 1, 1]);
});

test("identity has no collision, first-bit collides on (0, 1)", () => {
    assert.equal(firstCollision([0, 1, 2, 3]), null);
    const pair = adversarialPair([0, 0, 1, 1]);
    assert.deepEqual(pair, { keep_true: [0, 0], force_false: [1, 0], message: 0 });
});

test("all sixteen one-bit encodings collide", () => {
    const tables = [...allEncodings(4, 2)];
    assert.equal(tables.length, 16);
    for (const table of tables) {
        assert.notEqual(adversarialPair(table), null);
    }
});

test("collision trace shows two runs with identical message and opposite goals", () => {
    const trace = collisionTrace(encodingTable(firstBit));
    assert.ok(trace);
    assert.equal(trace[0]!.message, trace[1]!.message);
    assert.equal(trace[0]!.expected, true);
    assert.equal(trace[1]!.expected, false);
});

test("digest matches the Rust acg-core implementation", () => {
    // 取自 `acg audit` 的真实输出，跨语言一致性核对。
    assert.equal(digest([0, 1, 2, 3]), "64dbcbc3ab5bf1a5");
    assert.equal(digest([0, 0, 1, 1]), "dc7ec1b945652785");
});

test("rejects unknown schema and ports", () => {
    assert.notEqual(validateCase({ ...sendAll, schema: "acg.case/v9" }), null);
    assert.notEqual(validateCase({ ...sendAll, ports: ["A", "C"] }), null);
});

test("binding replays the two fixtures with the correct cost and scope", () => {
    const report = audit();
    assert.deepEqual(report.send_all, replay(sendAll));
    assert.deepEqual(report.one_bit, replay(firstBit));
    assert.equal(report.send_all.scope, "checked-finite");
    assert.equal(report.send_all.worst_cost_bits, 2);
    assert.equal(report.one_bit.scope, "counterexample");
    assert.equal(report.one_bit.worst_cost_bits, 1);
    assert.deepEqual(report.sweep, { tables: 16, all_collide: true });
    assert.throws(() => replay({ ...sendAll, schema: "unsupported" }));
});

test("figure is deterministic and refuses mismatched sources", () => {
    const full = figure("eq2-collision", [sendAll, firstBit]);
    assert.deepEqual(full, figure("eq2-collision", [sendAll, firstBit]));
    assert.equal(full.summary.drawn_rows, 8);
    assert.equal(full.summary.bob, 0);
    assert.equal(full.summary.claim, "protocol.eq.oneway");
    assert.deepEqual(full.summary.sources.map(({ id, input_digest }) => [id, input_digest]), [
        ["eq-2-send-all", "64dbcbc3ab5bf1a5"],
        ["eq-2-first-bit", "dc7ec1b945652785"],
    ]);
    assert.match(full.svg, /<svg[ >]/);
    assert.throws(() => figure("eq2-collision", [firstBit, sendAll]));
    assert.throws(() => figure("eq2-collision", [sendAll, { ...firstBit, model: { ...firstBit.model, error: "approximate" } }]));
});

test("the workspace has exactly one command and no Rust binaries", () => {
    const root = new URL("../../../../../", import.meta.url);
    const metadata = JSON.parse(execFileSync("cargo", ["metadata", "--locked", "--no-deps", "--format-version", "1"], {
        cwd: fileURLToPath(root), encoding: "utf8",
    })) as { packages: { name: string; targets: { kind: string[] }[] }[] };
    for (const pkg of metadata.packages) {
        assert.ok(pkg.targets.every(({ kind }) => !kind.includes("bin") && !kind.includes("example")), pkg.name);
    }

    const lock = JSON.parse(readFileSync(new URL("package-lock.json", root), "utf8")) as {
        packages: Record<string, { link?: boolean; resolved?: string }>;
    };
    const dirs = ["", ...new Set(Object.values(lock.packages).flatMap(({ link, resolved }) =>
        link && resolved ? [resolved + "/"] : [],
    ))];
    const commands = dirs.flatMap((dir) => {
        const pkg = JSON.parse(readFileSync(new URL(dir + "package.json", root), "utf8"));
        if (pkg.bin === undefined) return [];
        const bin = typeof pkg.bin === "string" ? { [pkg.name]: pkg.bin } : pkg.bin;
        return Object.entries(bin).map(([name, file]) => [dir, name, file]);
    });
    assert.deepEqual(commands, [
        ["projects/arithmetic-circuit-geometry.ts/packages/acg/", "acg", "./dist/cli.js"],
    ]);
});
