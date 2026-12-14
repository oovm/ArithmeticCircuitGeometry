// 极简静态服务器：node scripts/serve.mjs [port]
import { createServer } from "node:http";
import { readFile } from "node:fs/promises";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const here = dirname(fileURLToPath(import.meta.url));
const root = join(here, "..");
const port = Number(process.argv[2] ?? 8085);

const types = {
    ".html": "text/html; charset=utf-8",
    ".js": "text/javascript; charset=utf-8",
    ".css": "text/css; charset=utf-8",
    ".json": "application/json; charset=utf-8",
};

createServer(async (req, res) => {
    const url = new URL(req.url ?? "/", "http://localhost");
    let path = decodeURIComponent(url.pathname).replace(/^\/+/, "");
    if (path === "" || path.includes("..")) {
        if (path === "") path = "site/index.html";
        else return res.writeHead(400).end("bad path");
    }
    if (!path.startsWith("site/") && !path.startsWith("data/")) path = join("site", path);
    const full = join(root, ...path.split("/"));
    try {
        const body = await readFile(full);
        res.writeHead(200, {
            "content-type": types[full.slice(full.lastIndexOf("."))] ?? "application/octet-stream",
            "cache-control": "no-store",
        });
        res.end(body);
    } catch {
        res.writeHead(404).end("not found");
    }
}).listen(port, () => console.log(`acg homepage: http://localhost:${port}/`));
