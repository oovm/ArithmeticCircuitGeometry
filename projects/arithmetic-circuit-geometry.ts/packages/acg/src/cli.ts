#!/usr/bin/env node
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { createCli } from "@wae/commander";
import { audit, replay, type Case } from "./index.js";

const cli = createCli("acg");
cli.locales(fileURLToPath(new URL("../locales/", import.meta.url)));
cli.intro("cli.intro");

cli.command("replay", "cli.replay").actionCtx((options, _args, ctx) => {
    const files = options._;
    if (files.length !== 1) throw new Error("Usage: acg replay <case.json>");
    const input = JSON.parse(readFileSync(String(files[0]), "utf8")) as Case;
    ctx.stdout(JSON.stringify(replay(input), null, 2));
    return 0;
});

cli.command("audit", "cli.audit").actionCtx((options, _args, ctx) => {
    if (options._.length !== 0) throw new Error("Usage: acg audit");
    ctx.stdout(JSON.stringify(audit(), null, 2));
    return 0;
});

try {
    process.exitCode = await cli.parse(process.argv);
} catch (error) {
    process.stderr.write(`${error instanceof Error ? error.message : String(error)}\n`);
    process.exitCode = 2;
}
