# model-theory-lean-CZ-conjecture-First-order-Vaught-conjecture
Attempt to formalize the approach of CZ conjecture/First order Vaught conjecture

**Cherlin–Zilber and first-order Vaught · 2026-12-13**

Two self-contained Lean developments on finite Morley rank groups and countable model theory. The results cover low ranks, reductions, and auxiliary lemmas. **Both conjectures remain open in this project.**

本仓库收录 Cherlin–Zilber 猜想的低秩结果与等价归约，以及一阶 Vaught 研究中的局部引理。两项总猜想均未在本项目中得到证明或反例。

## Reproduce the checks · 复验

The toolchain is pinned to Lean **4.36.0**. The proofs import only `Std` and `Init`. No external packages are required.

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --verbose CherlinZilber VaughtCheck
```

[Audit.lean](Audit.lean) checks the transitive axiom dependencies of every constant in the two compiled modules. It rejects new axioms and all dependencies outside `propext`, `Classical.choice` and `Quot.sound`, including `sorryAx`. The last command replays the module declarations through Lean’s kernel.

## Cherlin–Zilber

The [conjecture](CherlinZilber.lean#L304) is a proposition defined using relative Morley rank in an ambient first-order structure. The following results use the definitions in this file. Names below belong to `CherlinZilber.Three`.

| Lean declaration | Scope |
| --- | --- |
| [multiplicativeReduction](CherlinZilber.lean#L25532) | Equivalent formulation using a multiplicative matrix map whose image contains an infinite set definable in the pure field. |
| [properSubgroupGap](CherlinZilber.lean#L26490) | A proper definable subgroup of rank at least *k* + 3 forces ambient group rank at least *k* + 5. |
| [rankThreeAlgebraic](CherlinZilber.lean#L28940) | Algebraicity under the standing group hypotheses and the assumption that the rank is below four. |
| [atLeastFourIff](CherlinZilber.lean#L28955) | Reduction of the conjecture to finite ranks at least four. |
| [rankFourStructure](CherlinZilber.lean#L30394) | Under the exact rank-four hypothesis, derives structural constraints including the absence of involutions and elements of order three. |
| [fourDifferences](CherlinZilber.lean#L30411) | At rank four, the differences from each nonidentity conjugacy class give exactly the set of single commutators. |
| [algebraicTwoOrThree](CherlinZilber.lean#L32993) | The algebraic target for an infinite group entails the existence of an element of order two or three. |
| [fourNotAlgebraic](CherlinZilber.lean#L33205) | The exact rank-four hypotheses rule out the algebraic target. |
| [fourIsCounterexample](CherlinZilber.lean#L33231) | Any group satisfying those hypotheses would refute the stated conjecture. |
| [separationIff](CherlinZilber.lean#L33254) | Equivalent reduction to the absence of exact rank-four examples and algebraicity at all finite ranks at least five. |

The rank-four statements are conditional. The existence of a group satisfying those hypotheses remains unresolved here.

`separationIff` 证明了以下等价关系。CZ 猜想成立，当且仅当不存在满足原假设的精确秩四群，且所有有限秩至少五的目标群均满足代数化结论。这两项仍待解决。

## First-order Vaught

[VaughtCheck.lean](VaughtCheck.lean) contains lemmas for the study of countable models. Each theorem states its own hypotheses. The file includes finite matching systems, well-founded support arguments, transfer along iterated images, and compatible maps on increasing layers.

| Lean declaration | Scope |
| --- | --- |
| [VaughtCheck.fromSystem](VaughtCheck.lean#L67) | Derives back-and-forth equivalence from a matching system. |
| [VaughtCheck.noPlateauOfSupport](VaughtCheck.lean#L264) | Derives a descent obstruction under explicit support hypotheses. |
| [VaughtCheck.deepTransfer](VaughtCheck.lean#L410) | Transfers iterated-image conditions across a back-and-forth relation. |
| [VaughtCheck.Layers.uniqueLimit](VaughtCheck.lean#L1404) | Proves uniqueness of the map assembled from compatible layers. |

一阶 Vaught 部分只覆盖文件中明确陈述的引理。完整的模型构造、模型谱结论和 AFK 一阶化研究稿均在本次核验范围以外。

## Verification record · 核验记录

See [VERIFICATION.md](VERIFICATION.md) for the build environment, source hashes, and audit results. Verification applies to the Lean statements as written. Mathematical interpretation and novelty require separate review.
