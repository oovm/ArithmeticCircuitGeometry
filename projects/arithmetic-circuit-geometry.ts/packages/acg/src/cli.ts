#!/usr/bin/env node
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { createCli } from "@wae/commander";
import { checkPlates, figureDir, renderCatalog, writePlates } from "./figures.js";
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

cli.command("figure", "cli.figure")
    .option("--out <directory>", "cli.out")
    .actionCtx((options, _args, ctx) => {
        const [id] = options._;
        if (id === undefined || options._.length !== 1) throw new Error("Usage: acg figure <id> [--out <directory>]");
        const out = typeof options.out === "string" ? options.out : "target/preview";
        writePlates(out, renderCatalog(id));
        ctx.stdout(`Wrote ${id} to ${out}`);
        return 0;
    });

cli.command("figures", "cli.figures").actionCtx((options, _args, ctx) => {
    const [mode] = options._;
    if (options._.length !== 1 || (mode !== "build" && mode !== "check")) throw new Error("Usage: acg figures build|check");
    const plates = renderCatalog();
    if (mode === "check") checkPlates(plates);
    else writePlates(figureDir, plates);
    ctx.stdout(`${plates.length} figure(s): ${mode} OK`);
    return 0;
});

try {
    process.exitCode = await cli.parse(process.argv);
} catch (error) {
    process.stderr.write(`${error instanceof Error ? error.message : String(error)}\n`);
    process.exitCode = 2;
}
