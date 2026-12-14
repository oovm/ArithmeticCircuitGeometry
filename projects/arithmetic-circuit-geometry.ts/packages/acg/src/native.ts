import { createRequire } from "node:module";
import type { Case, Outcome } from "./index.js";

interface Binding {
    replay(request: string): string;
    audit(): string;
}

export interface AuditReport {
    schema: string;
    send_all: Outcome;
    one_bit: Outcome;
    sweep: { tables: number; all_collide: boolean };
}

let cached: Binding | undefined;
function binding(): Binding {
    if (cached !== undefined) return cached;
    try {
        const require = createRequire(import.meta.url);
        cached = require("../native/acg.node") as Binding;
        return cached;
    } catch (cause) {
        throw new Error(`Cannot load the ACG Node-API library on ${process.platform}/${process.arch}. Build it with npm run build:native.`, { cause });
    }
}

export function replay(input: Case): Outcome {
    return JSON.parse(binding().replay(JSON.stringify(input))) as Outcome;
}

export function audit(): AuditReport {
    return JSON.parse(binding().audit()) as AuditReport;
}
