# Every Level of the Dot-Depth Hierarchy Is Decidable

**v2** · [Paper (48 pages)](paper/paper.pdf) · [LaTeX](paper/paper.tex) · [Lean 4 proofs](lean/) · [Verification log](lean/verification.log) · [中文导读](paper/README-zh.md) · [v1 archive](https://github.com/Musan-HaoWu/dot-depth-hierarchy/tree/v1)

**Authors**

- [Hao Wu](https://musan-haowu.github.io/) ([ORCID](https://orcid.org/0000-0001-9368-4744)) — Institute of Science and Technology Austria (ISTA)
- Liangran Zhao ([ORCID](https://orcid.org/0009-0006-4316-5528)) — School of Computer Science, Peking University (PKU)

**Theorem.** Given a deterministic finite automaton over a finite nonempty alphabet and a nonnegative integer $h$, one can decide whether its language belongs to level $h$ of the dot-depth hierarchy.

[TCS500 #178](https://vaclavrozhon.github.io/TCS500/index.html#TCS-6561) asks for decidability at each fixed level. The [formal statement](lean/Definitions/hex_ec/hex_7f/Def_TCS500_A_Automata.lean#L66) is `AtlasA.TCS6561`. We also prove that a single machine decides membership when the level is part of the input.

> **AI disclosure**
>
> We used OpenAI Codex agents for much of the research, formalization and writing. We take responsibility for the paper. See [Provenance and formalization](paper/section/provenance.tex) on page 47 for details.

## What changed in v2

The [earlier proof](https://github.com/Musan-HaoWu/dot-depth-hierarchy/tree/v1) uses tree certificates. This version constructs a finite quotient that works for every choice of accepting states. A certificate tells the algorithm when it can stop refining the quotient.

[Section 3](paper/section/03-universal.tex) treats finite colored sets with several preorders. The universal tree theorem reduces inclusion of two families of finite trees to a single finite test. [Section 5](paper/section/05-realization.tex) gives two proofs of transfer. Repeating a chain of colors at the highest grade suffices for the decision procedure. Expanding a branching tree gives one common witness for every grade.

| Proof | Fixed level | Level supplied as input |
| --- | --- | --- |
| [§5.7 Repeated chain](lean/Direct/V6ChainMachine.lean) | `TCS500.Atlas.TCS6561ByChain` | `DirectTests.Finite.uniformByChain` |
| [§5.8 Common root](lean/Direct/DirectConclusion.lean) | `TCS500.Atlas.TCS6561` | `DirectTests.Finite.uniform_machine` |

## The hierarchy

Level zero distinguishes only the empty word ε from nonempty words. Each step applies polynomial closure followed by Boolean closure.

<p align="center">
  DD<sub>0</sub>(<i>A</i>) = {∅, {ε}, <i>A</i><sup>+</sup>, <i>A</i><sup>∗</sup>}<br>
  DD<sub><i>k</i>+1</sub>(<i>A</i>) = Bool(Pol(DD<sub><i>k</i></sub>(<i>A</i>)))
</p>

**Pol** takes finite unions of marked products <i>L</i><sub>0</sub> <i>a</i><sub>1</sub> <i>L</i><sub>1</sub> ⋯ <i>a</i><sub><i>r</i></sub> <i>L</i><sub><i>r</i></sub>, where the letters come from <i>A</i> and the languages from the previous level. **Bool** closes the resulting class under union, intersection and complement. A product with no marked letters carries a language over to the next level.

For example, over {<i>a</i>, <i>b</i>}, the language of words ending in <i>a</i> belongs to level one by the marked product <i>A</i><sup>∗</sup> <i>a</i> {ε}. It cannot belong to level zero because it contains <i>a</i> and excludes <i>b</i>.

## Reproduce the results

From the repository root, compare the sources with the saved verification log and the paper.

```sh
python3 -B lean/check.py --paper
```

The [Lean guide](lean/README.md) explains how to rebuild from source and replay the proofs in a fresh kernel environment. The [chapter index](lean/README-zh.md) maps the paper to individual declarations.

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
