// The TS host resolves the catalog and owns the output files.
import { createHash } from "node:crypto";
import { mkdirSync, mkdtempSync, readFileSync, readdirSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { figure, type Case } from "./index.js";

export const figureDir = "documentation/figures";
interface Entry { id: string; cases: string[]; chapter: string; }
interface Plate { entry: Entry; files: Record<string, string>; }

const name = /^[a-z0-9]+(?:-[a-z0-9]+)*$/;
function readJson(path: string): unknown {
    return JSON.parse(readFileSync(path, "utf8"));
}

export function renderCatalog(id?: string): Plate[] {
    const raw = readJson(join(figureDir, "catalog.json"));
    if (!Array.isArray(raw) || raw.length === 0) throw new Error("The figure catalog is empty or invalid");
    const found = new Set<string>();
    const entries = raw as Entry[];
    for (const entry of entries) {
        if (!entry || typeof entry.id !== "string" || !name.test(entry.id) || found.has(entry.id) ||
            typeof entry.chapter !== "string" || !name.test(entry.chapter) ||
            !Array.isArray(entry.cases) || !entry.cases.every((key) => typeof key === "string" && name.test(key))) {
            throw new Error(`Invalid or duplicate figure entry: ${JSON.stringify(entry)}`);
        }
        found.add(entry.id);
    }
    const selected = id === undefined ? entries : entries.filter((entry) => entry.id === id);
    if (selected.length === 0) throw new Error(`Unknown figure ${id}`);
    return selected.map((entry) => {
        const cases = entry.cases.map((key) => {
            const input = readJson(join("specifications/fixtures", key + ".json")) as Case;
            if (input.id !== key) throw new Error(`${entry.id}: fixture ID does not match ${key}`);
            return input;
        });
        const { svg, summary } = figure(entry.id, cases);
        if (summary.id !== entry.id || summary.truncated) throw new Error(`${entry.id}: invalid figure result`);
        const report = { ...summary, svg_sha256: createHash("sha256").update(svg).digest("hex") };
        return { entry, files: { [entry.id + ".svg"]: svg, [entry.id + ".json"]: JSON.stringify(report, null, 2) + "\n" } };
    });
}

export function writePlates(out: string, plates: Plate[]): void {
    mkdirSync(out, { recursive: true });
    const staging = mkdtempSync(join(out, ".acg-"));
    try {
        const files = plates.flatMap(({ files }) => Object.entries(files));
        for (const [file, bytes] of files) writeFileSync(join(staging, file), bytes);
        for (const [file] of files) renameSync(join(staging, file), join(out, file));
    } finally {
        rmSync(staging, { recursive: true, force: true });
    }
}

export function checkPlates(plates: Plate[]): void {
    const expected = new Set(["catalog.json"]);
    for (const { entry, files } of plates) {
        for (const [file, bytes] of Object.entries(files)) {
            expected.add(file);
            const path = join(figureDir, file);
            if (readFileSync(path, "utf8") !== bytes) throw new Error(`Stale figure artifact: ${path}`);
        }
        const chapterPath = join("documentation/chapters", entry.chapter + ".md");
        const chapter = readFileSync(chapterPath, "utf8");
        if (!chapter.includes(`](../figures/${entry.id}.svg)`)) throw new Error(`Missing ${entry.id} in ${chapterPath}`);
    }
    for (const file of readdirSync(figureDir)) {
        if (/\.(json|svg)$/.test(file) && !expected.has(file)) throw new Error(`Uncatalogued figure artifact: ${file}`);
    }
}
