/**
 * ACG 类型化 SDK：承接 `acg.case/v1` 输入、`acg.result/v1` 输出，
 * 并提供碰撞检测与协议执行轨迹，供讲义前端直接消费。
 *
 * 约定与 Rust 侧一致：输入按字典序枚举、高位在前；页面不得自行推断
 * 某个数学命题已获证明——证明状态只读自 blueprint 索引。
 */

export const CASE_SCHEMA = "acg.case/v1";
export const RESULT_SCHEMA = "acg.result/v1";

export type Scope = "checked-finite" | "counterexample" | "inconclusive";

export interface CaseTask {
    kind: string;
    width: number;
    output: string;
}

export interface CaseModel {
    rounds: number;
    randomness: string;
    error: string;
    cost: string;
}

export interface CaseProtocol {
    from: string;
    to: string;
    encode: string;
    decode: string;
}

export interface Case {
    schema: string;
    id: string;
    claim: string;
    ports: string[];
    task: CaseTask;
    model: CaseModel;
    protocol: CaseProtocol;
}

export interface Failure {
    alice: number;
    bob: number;
    expected: boolean;
    message: number;
    note: string;
}

export interface Outcome {
    schema: string;
    id: string;
    input_digest: string;
    model: string;
    scope: Scope;
    worst_cost_bits: number;
    first_failure: Failure | null;
    trace: string[];
}

export interface AdversarialPair {
    keep_true: [number, number];
    force_false: [number, number];
    message: number;
}

/** 结构校验：返回错误信息，合法时返回 null。 */
export function validateCase(case_: Case): string | null {
    if (case_.schema !== CASE_SCHEMA) return `不支持的 schema 版本 ${case_.schema}`;
    if (case_.ports.join(",") !== "A,B") return "未声明端口组合";
    if (case_.task.kind !== "eq.bits") return `不支持的任务类型 ${case_.task.kind}`;
    if (case_.task.width < 1 || case_.task.width > 8) return "位宽超出有限枚举范围";
    if (case_.task.output !== "B") return "输出端口非法";
    if (
        case_.model.rounds !== 1 ||
        case_.model.randomness !== "none" ||
        case_.model.error !== "exact" ||
        case_.model.cost !== "worst-bits"
    ) {
        return "仅支持单轮、无随机、精确、worst-bits 模型";
    }
    if (case_.protocol.from !== "A" || case_.protocol.to !== "B") return "首版仅支持 A 到 B 的单向协议";
    if (!["identity", "first-bit"].includes(case_.protocol.encode)) return "未知协议 encode";
    if (case_.protocol.decode !== "equals") return "未知协议 decode";
    if (case_.claim !== "protocol.eq.oneway") return "未知命题";
    return null;
}

/** 把协议展开成编码表（与 Rust `encoding_table` 同构）。 */
export function encodingTable(case_: Case): number[] {
    const domain = 1 << case_.task.width;
    if (case_.protocol.encode === "identity") {
        return Array.from({ length: domain }, (_, i) => i);
    }
    return Array.from({ length: domain }, (_, input) => (input >> (case_.task.width - 1)) & 1);
}

/** 首个相撞输入对（字典序）。 */
export function firstCollision(encode: number[]): [number, number] | null {
    for (let a1 = 0; a1 < encode.length; a1++) {
        for (let a2 = a1 + 1; a2 < encode.length; a2++) {
            if (encode[a1] === encode[a2]) return [a1, a2];
        }
    }
    return null;
}

/** 碰撞给出的对抗见证：任何解码器至少输掉两次运行之一。 */
export function adversarialPair(encode: number[]): AdversarialPair | null {
    const collision = firstCollision(encode);
    if (collision === null) return null;
    const [a1, a2] = collision;
    return { keep_true: [a1, a1], force_false: [a2, a1], message: encode[a1] as number };
}

/** 按字典序枚举全部编码表 `messages^domain`，调用方负责限额。 */
export function* allEncodings(domain: number, messages: number): Generator<number[]> {
    const total = messages ** domain;
    for (let code = 0; code < total; code++) {
        const table = new Array<number>(domain);
        let rest = code;
        for (let slot = domain - 1; slot >= 0; slot--) {
            table[slot] = rest % messages;
            rest = Math.floor(rest / messages);
        }
        yield table;
    }
}

/** 一次运行的轨迹步：消息、Bob 本地输入、期望值。 */
export interface RunStep {
    alice: number;
    bob: number;
    message: number;
    expected: boolean;
}

/** 碰撞对的两次运行轨迹——前端选中任意碰撞即可展示"两条消息相同、目标相反"。 */
export function collisionTrace(encode: number[]): RunStep[] | null {
    const pair = adversarialPair(encode);
    if (pair === null) return null;
    return [
        { alice: pair.keep_true[0], bob: pair.keep_true[1], message: pair.message, expected: true },
        { alice: pair.force_false[0], bob: pair.force_false[1], message: pair.message, expected: false },
    ];
}

/** 实例内容摘要：与 Rust `acg-core::digest` 一致的 64 位 FNV-1a。 */
export function digest(encode: number[]): string {
    const mask = (1n << 64n) - 1n;
    const prime = 0x100000001b3n;
    let hash = 0xcbf29ce484222325n;
    for (const value of encode) {
        for (let shift = 0; shift < 8; shift++) {
            const byte = (BigInt(value) >> BigInt(8 * shift)) & 0xffn;
            hash = (hash ^ byte) & mask;
            hash = (hash * prime) & mask;
        }
    }
    return hash.toString(16).padStart(16, "0");
}

/** 读取离线 `acg.result/v1` 并核对摘要与范围的一致性（不做数学推断）。 */
export function loadOutcome(outcome: Outcome, encode: number[]): string | null {
    if (outcome.schema !== RESULT_SCHEMA) return "结果 schema 不符";
    if (outcome.input_digest !== digest(encode)) return "输入摘要与编码表不符";
    if (!["checked-finite", "counterexample", "inconclusive"].includes(outcome.scope)) {
        return "未知的检查范围";
    }
    return null;
}

export { audit, figure, replay, type AuditReport, type FigureReport, type FigureSummary } from "./native.js";
