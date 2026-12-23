// 证据台：只渲染离线 acg.result/v1 与 acg.blueprint/v1，不做任何数学推断。
const audit = await fetch("../data/audit.json").then((r) => r.json());
const blueprint = await fetch("../data/blueprint.json").then((r) => r.json());

const eqBits = (value, width) =>
  Array.from({ length: width }, (_, i) => (value >> (width - 1 - i)) & 1);

const bitRow = (bits) =>
  `<div class="bits">${bits.map((b) => `<span class="bit${b ? " on" : ""}">${b}</span>`).join("")}</div>`;

const parsePair = (line) => {
  const m = line.match(/\((\d+), (\d+)\)/);
  return m ? [Number(m[1]), Number(m[2])] : null;
};

const statusClass = (status) => status === "checked-lean" ? "checked" : status === "paper" ? "paper" : "planned";
const firstLecture = (entry) => Number.parseInt(entry.chapter, 10);

const claim = blueprint.theorems.find((t) => t.id === "protocol.eq.oneway");
document.getElementById("claim-body").innerHTML = `
  <dl class="kv">
    <dt>陈述</dt><dd>${claim.statement}</dd>
    <dt>模型</dt><dd>${audit.one_bit.model}</dd>
    <dt>证明状态</dt><dd><span class="pill ${statusClass(claim.status)}">${claim.status}</span></dd>
    <dt>Lean 声明</dt><dd class="mono">${claim.lean.join(" · ") || "—"}</dd>
    <dt>核验</dt><dd class="mono">${claim.verified ? `commit ${claim.verified.commit} · axioms ${claim.verified.axioms.join(", ")}` : "—"}</dd>
  </dl>`;

const fail = audit.one_bit.first_failure;
const width = audit.one_bit.worst_cost_bits;
const kt = parsePair(audit.one_bit.trace.find((t) => t.startsWith("collision keep_true")));
const ff = parsePair(audit.one_bit.trace.find((t) => t.startsWith("collision force_false")));
const runs = [
  { title: "运行一 · Bob 取 a₁ 为自己输入", alice: kt[0], bob: kt[1], expected: true },
  { title: "运行二 · 同消息同 Bob 输入，Alice 换成 a₂", alice: ff[0], bob: ff[1], expected: false },
];
document.getElementById("runs-body").innerHTML = runs
  .map(
    (r) => `
  <div class="cell run">
    <h3>${r.title}</h3>
    <div class="verdict" style="color:var(--muted)">Alice 输入</div>
    ${bitRow(eqBits(r.alice, width))}
    <div class="verdict" style="color:var(--muted)">发出消息（两条运行相同）</div>
    ${bitRow(eqBits(fail.message, 1))}
    <div class="verdict" style="color:var(--muted)">Bob 本地输入</div>
    ${bitRow(eqBits(r.bob, width))}
    <div class="verdict">判定期望 <b class="ok">${r.expected}</b></div>
  </div>`
  )
  .join("");

document.getElementById("sweep-body").innerHTML = `
  <p>一比特编码表共 <b class="mono">${audit.sweep.tables}</b> 张，
  全部存在相撞输入：<b>${audit.sweep.all_collide ? "是" : "否"}</b>。
  范围 <span class="mono">checked-finite</span>——该枚举不替代对任意规模的证明，
  一般下界见 <span class="mono">protocol.eq.oneway</span> 的 Lean 声明。</p>
  <p>正例回放（发全部输入）：<span class="mono">${audit.send_all.trace.join(" · ")}</span></p>`;

document.getElementById("blueprint-body").innerHTML = `
  <table>
    <thead><tr><th>ID</th><th>状态</th><th>Lean 声明</th><th>讲义</th></tr></thead>
    <tbody>
      ${blueprint.theorems
        .slice()
        .sort((a, b) => firstLecture(a) - firstLecture(b))
        .map(
          (t) => `<tr>
            <td class="mono">${t.id}</td>
            <td><span class="pill ${statusClass(t.status)}">${t.status}</span></td>
            <td class="mono">${t.lean.length ? t.lean.length + " 项" : "—"}</td>
            <td class="mono">第 ${t.chapter.split(",").join("、")} 讲</td>
          </tr>`
        )
        .join("")}
    </tbody>
  </table>
  <p class="mono" style="color:var(--muted);margin-top:12px">toolchain ${blueprint.toolchain.lean} · mathlib ${blueprint.toolchain.mathlib}</p>`;

document.getElementById("digest").textContent =
  `digest ${audit.send_all.input_digest} / ${audit.one_bit.input_digest}`;
