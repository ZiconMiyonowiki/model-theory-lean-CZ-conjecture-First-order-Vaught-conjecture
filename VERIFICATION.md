# Verification record · 2026-12-13

The two source modules were compiled together in a clean Lake project, with no dependencies outside the Lean distribution. Neither proof module imports the other. The audit runs after compilation.

| Check | Observed result |
| --- | --- |
| Toolchain | Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, x86_64 Windows |
| `lake build` | Passed with no warnings or errors |
| Source scan | No `sorry`, `admit`, `sorryAx`, or `native_decide` in the Lean files |
| `lake env lean -DwarningAsError=true Audit.lean` | Passed for all 7,954 constants across the two modules |
| `lake env leanchecker CherlinZilber VaughtCheck` | Both modules passed kernel replay |

## Axiom audit

| Module | Constants | Theorem entries | Union of dependencies on axioms |
| --- | ---: | ---: | --- |
| CherlinZilber | 7,662 | 3,217 | `propext`, `Classical.choice`, `Quot.sound` |
| VaughtCheck | 292 | 129 | `propext` |

The counts include private declarations and automatically generated entries. A theorem entry count does not measure the number of independent mathematical results. The 81 explicit `#print axioms` checks in VaughtCheck report no axioms for the statements they inspect. The module-wide audit also covers generated declarations.

The check uses Lean's `collectAxioms` on the compiled constants and rejects every axiom outside the allowlist. It also rejects declarations that introduce axioms in either module. Kernel replay is performed with the same Lean distribution.

## SHA-256

The hashes cover the UTF-8 files with LF line endings in this snapshot.

```text
d548b180acd98dd4bb60df127c9b06b05f174521f2fdf3bff2ccff89abe41009  CherlinZilber.lean
e63941029b4ad37707a4cd398258b5512f1e387c10ea70aadd0be8cbc1ed47f0  VaughtCheck.lean
683b47cba2859c5ce13c486d29b19b3f29cc52cf3e11b262d275af59e6a631f8  Audit.lean
```

## Scope

CherlinZilber combines the low-rank results and the conditional rank-four obstruction in one file. The source header was updated for distribution. The snapshot includes the equivalence in `separationIff` and leaves the existence of a rank-four example open. The mathematical declarations and proofs were retained. VaughtCheck contains the standalone collection of back-and-forth and auxiliary results. The archive omits workbench data, unpublished drafts, local paths, and compiled artifacts.

本次检查针对两个 Lean 模块中的形式化陈述。声明数量包含自动生成的辅助项。秩四结论保留精确秩四的假设，Vaught 部分保留各引理的局部假设。核验范围不包括两个总猜想、研究草稿或数学结果的首创性。
