# ACG 文档与形式化蓝图

本目录承载两类内容：`chapters/` 是讲义《电路、熵谱与变分演化》（ACGN）正文，
`blueprint/` 是定理索引与形式化对应。讲次是展示位置，Lean 全名是证明位置，
二者允许独立变化，靠稳定的 Blueprint ID 连接。

## 状态定义

| 状态 | 含义 |
| --- | --- |
| `planned` | 命题与假设已在蓝图定稿，尚无机器核验证明 |
| `paper` | 讲义完成且可复核 |
| `checked-lean` | 已构建具体声明、核对量词与常数、记录工具链与公理检查 |

升为 `checked-lean` 前须核对量词、常数和模型；若只证明特例，给特例独立 ID。
声明变化或假设失配时撤回原验证标记。实验结果（`acg.result/v1`）可以关联同一
ID，但不改变证明状态。

## 索引

- [blueprint/index.json](./blueprint/index.json)：机器可读的定理索引。
- [chapters/README.md](./chapters/README.md)：讲义目录与锚点。
- [references.bib](./references.bib)：文献库。

## 复核方法

```shell
# 在 projects/arithmetic-circuit-geometry.lean/acg 下
lake build ACGTest        # 构建全部声明并打印公理依赖
```

`ACGTest/M0.lean` 中的 `#print axioms` 输出只允许
`[propext, Classical.choice, Quot.sound]`。
