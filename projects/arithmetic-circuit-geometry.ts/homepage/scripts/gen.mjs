// 离线结果生成：调用 ACG SDK 的 audit 输出与 blueprint 索引，落到 data/。
// 页面只读取本目录产物，不在浏览器中推断证明状态。
import { audit } from "../../packages/acg/dist/index.js";
import { mkdirSync, writeFileSync, copyFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const here = dirname(fileURLToPath(import.meta.url));
const root = join(here, "..", "..", "..", "..");
const data = join(here, "..", "data");
mkdirSync(data, { recursive: true });

writeFileSync(join(data, "audit.json"), JSON.stringify(audit(), null, 2) + "\n");

copyFileSync(join(root, "documentation", "blueprint", "index.json"),
    join(data, "blueprint.json"));

console.log("generated data/audit.json and data/blueprint.json");
