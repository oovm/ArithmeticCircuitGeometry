// Stage the Cargo cdylib under the extension used by Node.
import { execFileSync } from "node:child_process";
import { copyFileSync, mkdirSync } from "node:fs";
import { fileURLToPath } from "node:url";

const root = fileURLToPath(new URL("../../../../../", import.meta.url));
const output = execFileSync("cargo", ["build", "--locked", "-p", "acg-napi", "--message-format=json"], {
    cwd: root, encoding: "utf8", stdio: ["ignore", "pipe", "inherit"],
});
const artifact = output.trim().split(/\r?\n/).map(JSON.parse).find((event) =>
    event.reason === "compiler-artifact" && event.target.name === "acg_napi" && event.target.kind.includes("cdylib"));
const library = artifact?.filenames.find((file) => /\.(dll|so|dylib)$/.test(file));
if (!library) throw new Error("Cargo did not produce the ACG Node-API library");
const native = new URL("../native/", import.meta.url);
mkdirSync(native, { recursive: true });
copyFileSync(library, new URL("acg.node", native));
