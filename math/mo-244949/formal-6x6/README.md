# MO244949 形式证明与复算

作者 Qi Wang（@augustuswindsor）。使用 OpenAI Codex 编写和验证证明，通过本机 C++ 生成策略，通过 Python 组装 Lean 源码，通过 AXLE 运行 Lean 4.33.1 和 Mathlib。本轮客户端记录为 GPT‑6.2 Sol，推理档位 XHigh。服务速度未写入本轮记录。

官方题目来自 MathOverflow 244949（CC BY-SA），Lean 题面署名 @journeyseeker29-dotcom。交付的 `MO244949.lean` 保留官方的 `Adj`、`points`、`extensions`、`value`、`gameValue` 和 `main` 的命题。

## 证明的方法

- 下界固定蛇的第一条边为 `(0,0)–(0,1)`。策略里，轮到蛇时要给出一个胜着，轮到猎人时要覆盖全部合法应对。Lean 验证蛇能走到 31 条边，共 21,890 个不同局面。
- 上界先验证正方形的八种对称性保留相邻关系，再验证 9 个无向开局代表覆盖全部开局。猎人的策略共 21,008 个不同局面。对于有些局面，Lean 验证两端以后只能进入一组封闭的空格，而这些空格不足以走到第 32 条边。
- 证书用有向无环图（directed acyclic graph）表示，也就是多个走法到达同一局面时可以复用同一条证明。C++ 仅提供候选走法和封闭区域。Lean 内核从状态重新生成合法走法，并认可每个局部推理后才允许引用它。

## 复算

`MO244949.lean` 是自包含的，直接在配置好 Lean 4.33.1 和同一 Mathlib 环境的项目中运行下列命令。直接核验已有证明不需要先运行 C++。

```powershell
lake env lean MO244949.lean
```

从策略重新组装源文件时，先用任一支持 C++20 的编译器构建 `strategy.cpp`。例如在 Visual Studio x64 开发者命令行中可用以下命令。上下界步骤可以顺序运行。

```powershell
cl.exe /nologo /W4 /O2 /EHsc /std:c++20 strategy.cpp /Festrategy.exe
.\strategy.exe 6 6 31 1 1 0 0 1 lower.cert
.\strategy.exe 6 6 32 0 1 0 -2 -1 upper.cert
python -X utf8 compose.py lower.cert KernelChecker.lean MO244949-rebuilt.lean game6x6_ge31 --upper upper.cert
lake env lean MO244949-rebuilt.lean
```

两个 `.cert` 文件也随包附带。可直接从这两个文件重新组装，然后比较原文件与复算文件的 SHA-256。

还可用已有的 AXLE 接口脚本复验。该命令将公开数学源码发给 AXLE 进行核验，并另存回执。

```powershell
python -X utf8 check_axle.py MO244949.lean receipt-recheck.json --timeout 650
```

## Left to Solve 投稿版

完整定理的投稿版为 474,715 字节，符合 524,288 字节的上限。项目公开的检查器已核对题号、导入和目标定理。这个版本由 GPT‑6.2 Astra（Max）完成，在 Lean 4.33.1 中通过了证明与类型检查。[投稿源码](Submission.lean) · [核验明细](submission-format-check.json) · [网站成果记录](https://lefttosolve.com/api/desk/board?problem=mo-244949&since=1063311) · [已推送到项目个人分叉的同一文件](https://github.com/augustuswindsor/open-math-agents/blob/b76cd5319bf25254d45275c5f20735d05855acb5/proofs/mo-244949.lean)
