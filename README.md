# Decidability of the dot-depth hierarchy

> **AI disclosure**
>
> GPT-6.3 Astra carried out most of the research and the Lean formalization. It also generated most of the current draft of the paper. We are reviewing, revising, and reorganizing the manuscript.

**Authors**

- [Hao Wu](https://musan-haowu.github.io/) ([ORCID](https://orcid.org/0000-0001-9368-4744)) — Institute of Science and Technology Austria (ISTA)
- Liangran Zhao ([ORCID](https://orcid.org/0009-0006-4316-5528)) — School of Computer Science, Peking University (PKU)

[**TCS500 #178**](https://vaclavrozhon.github.io/TCS500/index.html#TCS-6561) · [Formal statement](lean/Endpoint.lean) · [Lean proof](lean/DotDepth.lean) · [Verification guide](lean/README.md) · [Paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

> **Theorem (uniform decidability).** Given a nonnegative integer *k* and a deterministic finite automaton *D* over a finite nonempty alphabet *A*, one can decide whether the language recognized by *D* belongs to DD<sub><i>k</i></sub>(<i>A</i>).

Problem TCS-6561 asks for a decision procedure for each fixed level. The [Lean 4 proof](lean/README.md#formal-statement) gives a single algorithm that takes the level as input and halts on every instance. It gives no running-time bound.

## The hierarchy

Level zero distinguishes only the empty word ε from nonempty words. Each step applies polynomial closure followed by Boolean closure.

<p align="center">
  DD<sub>0</sub>(<i>A</i>) = {∅, {ε}, <i>A</i><sup>+</sup>, <i>A</i><sup>∗</sup>}<br>
  DD<sub><i>k</i>+1</sub>(<i>A</i>) = Bool(Pol(DD<sub><i>k</i></sub>(<i>A</i>)))
</p>

**Pol** takes finite unions of marked products <i>L</i><sub>0</sub> <i>a</i><sub>1</sub> <i>L</i><sub>1</sub> ⋯ <i>a</i><sub><i>r</i></sub> <i>L</i><sub><i>r</i></sub>, where the letters come from <i>A</i> and the languages from the previous level. **Bool** closes the resulting class under union, intersection and complement. A product with no marked letters carries a language over to the next level.

For example, over {<i>a</i>, <i>b</i>}, the language of words ending in <i>a</i> belongs to level one by the marked product <i>A</i><sup>∗</sup> <i>a</i> {ε}. It cannot belong to level zero because it contains <i>a</i> and excludes <i>b</i>.

## Proof idea

To recognize a **yes** instance, enumerate level-*k* expressions and test each for equivalence with the input automaton. If no expression works, the search runs forever.

For a **no** answer, consider a fixed pair of states, one accepting and one rejecting. Call the pair *pointlike* if every finite family of level-*k* languages admits two words that reach the respective states and agree on membership in every language in the family. The words may depend on the family.

The [pair criterion](lean/DotDepth.lean#L7430-L7450) says that membership fails exactly when such a pair exists. If the language belongs to the level, the language itself distinguishes all accepted words from all rejected words. Conversely, if no pair is pointlike, collect a finite family of distinguishing tests for each pair. The automaton has only finitely many pairs, so a Boolean combination of those tests recovers its language.

The key step is to make these obstructions searchable. At levels two and above, the proof characterizes them by [finite certificates using regular tree languages](lean/DotDepth.lean#L35935-L35958). Separate arguments cover levels zero and one. Running the two searches in parallel gives a decision procedure because exactly one must succeed.

## Verify the proof

With Git, Bash and [Elan](https://github.com/leanprover/elan) installed, run these commands from the repository root.

```bash
cd lean
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get $(cat mathlib-imports.txt)
bash verify.sh
```

The proof uses Lean **4.33.1** and a [pinned Mathlib revision](lean/lakefile.toml). See the [kernel replay instructions](lean/README.md#reproduce-the-checks), [verification logs](lean/verification/) and [guide to the source](lean/README.md#reading-the-proof).

The only warning during verification comes from the deprecated import `Mathlib.Data.Nat.Lattice` in the [TCS500 definitions](lean/Definitions/hex_59/hex_d0/Def_TCS500_A_Foundations.lean#L19), which we use unchanged.

## License

We license the original Lean formalization, build and verification scripts, and accompanying documentation, including this README, under the [Apache License, Version 2.0](LICENSE) (`Apache-2.0`).

The [Formalpedia definitions](lean/Definitions/) retain their [upstream Apache 2.0 license](lean/LICENSE.formalpedia) and [attribution](lean/NOTICE.md).

The project license excludes the [manuscript](paper/), including its LaTeX source and PDF. No separate license for the manuscript is granted here.
