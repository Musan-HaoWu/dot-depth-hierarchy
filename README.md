# Every Level of the Dot-Depth Hierarchy Is Decidable

**v3** · [Paper (32 pages)](paper/paper.pdf) · [LaTeX](paper/paper.tex) · [Lean 4 proofs](lean/) · [Verification log](lean/verification.log) · [v2 archive](https://github.com/Musan-HaoWu/dot-depth-hierarchy/tree/v2) · [v1 archive](https://github.com/Musan-HaoWu/dot-depth-hierarchy/tree/v1)

**Authors**

- [Hao Wu](https://musan-haowu.github.io/) ([ORCID](https://orcid.org/0000-0001-9368-4744)) — Institute of Science and Technology Austria (ISTA)
- Liangran Zhao ([ORCID](https://orcid.org/0009-0006-4316-5528)) — School of Computer Science, Peking University (PKU)

**Theorem.** Given a deterministic finite automaton and an integer or half-integer level of the dot-depth hierarchy, one can decide whether the language of the automaton belongs to that level. The algorithm also decides covering and separation. It works for concatenation hierarchies over any finite quotient-closed Boolean base given by finite tables.

[TCS500 #178](https://vaclavrozhon.github.io/TCS500/index.html#TCS-6561) asks for decidability at each fixed integer level. The [formal statement](lean/Definitions/hex_ec/hex_7f/Def_TCS500_A_Automata.lean#L66) is `AtlasA.TCS6561`. We also prove that a single machine decides membership when the integer level is part of the input.

> **AI disclosure**
>
> We used OpenAI Codex agents for much of the research, formalization and writing. We take responsibility for the paper and continue to review and revise it.

## What changed in v3

[Version 2](https://github.com/Musan-HaoWu/dot-depth-hierarchy/tree/v2) computed a finite quotient for all choices of accepting states at an integer level. In v3 we compute one finite model **before the tree query is given**. Each edge can require either preservation of positive tests in one direction or agreement in both directions. The level may change from edge to edge. Star-shaped trees already suffice for covering, separation and membership.

We obtained our [original integer-level result](https://arxiv.org/abs/2612.46894v1) independently of Peng and Wu. This version gives a new proof of [their finite model theorem](https://hexagonmath.org/2612.12009v2) and adopts their separation of the row rules from the construction of the rows. [Section 1](paper/section/01-model.tex) details the relationship.

- [Section 3](paper/section/03-trees.tex) uses universal trees to handle both kinds of edges in a single query.
- [Section 7](paper/section/07-lifting.tex) bounds the cost of splitting an entire tree by the heights of the two factor orders. [Appendix A](paper/section/sharpness.tex) shows that the bound is sharp under the abstract hypotheses.
- [Section 8](paper/section/08-products.tex) uses binary cuts and idempotent powers to extend coverage from generators to products of arbitrary length.

| Result | Lean theorem |
| --- | --- |
| Finite model over an arbitrary finite quotient-closed Boolean base | [`DirectTests.Finite.Query.arbitrary_base`](lean/Direct/V7Application.lean#L59) |
| Membership at integer and half levels | [`DirectTests.Finite.membership`](lean/Direct/DirectConclusion.lean#L24) |
| Covering at integer and half levels | [`DirectTests.Finite.covering`](lean/Direct/DirectConclusion.lean#L50) |
| Integer level supplied as input | [`DirectTests.Finite.uniform_machine`](lean/Direct/DirectConclusion.lean#L103) |
| TCS500 fixed-level statement | [`TCS500.Atlas.TCS6561`](lean/Direct/DirectConclusion.lean#L109) |

## The hierarchy

Level zero distinguishes only the empty word ε from nonempty words. Polynomial closure gives the next half level. Boolean closure then gives the next integer level.

<p align="center">
  DD<sub>0</sub>(<i>A</i>) = {∅, {ε}, <i>A</i><sup>+</sup>, <i>A</i><sup>∗</sup>}<br>
  DD<sub><i>k</i>+1</sub>(<i>A</i>) = Bool(Pol(DD<sub><i>k</i></sub>(<i>A</i>)))
</p>

**Pol** takes finite unions of marked products <i>L</i><sub>0</sub> <i>a</i><sub>1</sub> <i>L</i><sub>1</sub> ⋯ <i>a</i><sub><i>r</i></sub> <i>L</i><sub><i>r</i></sub>, where the letters come from <i>A</i> and the languages from the previous level. **Bool** closes the resulting class under union, intersection and complement. A product with no marked letters carries a language over to the next level.

For example, over {<i>a</i>, <i>b</i>}, the language of words ending in <i>a</i> belongs to level one by the marked product <i>A</i><sup>∗</sup> <i>a</i> {ε}. It cannot belong to level zero because it contains <i>a</i> and excludes <i>b</i>.

## Reproduce the results

From the repository root, run the offline consistency check. It compares the Lean sources with the archived log and checks the paper, PDF and project files against their SHA-256 manifests.

```sh
python3 -B lean/check.py --paper
```

The [Lean guide](lean/README.md) explains how to rebuild from source and replay the proofs in a fresh kernel environment.

To build the manuscript with pdfLaTeX, run the following command from the repository root. It places the output in a temporary directory, preserving the archived PDF.

```sh
build_dir="$(mktemp -d)"
latexmk -cd -pdf -interaction=nonstopmode -halt-on-error -outdir="$build_dir" paper/paper.tex
```

## License

We license the original Lean formalization, build and verification scripts, and accompanying documentation, including this README, under the [Apache License, Version 2.0](LICENSE) (`Apache-2.0`).

The [Formalpedia definitions](lean/Definitions/) retain their [upstream Apache 2.0 license](lean/LICENSE.formalpedia) and [attribution](lean/NOTICE.md).

The project license excludes the [manuscript](paper/), including its LaTeX source and PDF. No separate license for the manuscript is granted here.

The [LIPIcs class](paper/lipics-v2021.cls) retains its [template license](paper/LICENSE-lipics.md).
