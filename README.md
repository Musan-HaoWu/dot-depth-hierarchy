# Decidability of the dot-depth hierarchy

**Every integer level of the dot-depth hierarchy has a decidable membership problem.** This Lean 4 proof gives an affirmative answer to [TCS500 #178 · TCS-6561](https://vaclavrozhon.github.io/TCS500/index.html#TCS-6561).

Given a nonnegative integer $k$ and a deterministic finite automaton (DFA) $D$ over a finite nonempty alphabet $A$, a single algorithm always halts and decides whether $L(D) \in DD_k(A)$.

Here $L(D)$ is the set of all words accepted by $D$. The question concerns the whole language. Two automata over the same alphabet that accept the same words get the same answer, even if their state diagrams look completely different.

[Lean proof](DotDepth.lean) · [Expanded statement](Endpoint.lean) · [Proof idea](#why-the-algorithm-can-answer-no) · [Reproduce the checks](#reproduce-the-checks) · [Verification logs](verification/) · [Definition sources](NOTICE.md)

## One automaton, two different answers

Take the alphabet $A=\{a,b\}$. A two-state DFA starts in a rejecting state. Reading $a$ sends it to the accepting state, and reading $b$ sends it to the rejecting state, regardless of its previous state. It accepts exactly the words ending in $a$.

| Level | Answer | Reason |
| --- | --- | --- |
| $0$ | No | Every level-zero language treats all nonempty words alike. The DFA accepts $a$ and rejects $b$. |
| $1$ | Yes | The language is the marked product $A^* a \{\varepsilon\}$. The final factor forces the marked $a$ to be the last letter. |

The [benchmark definition](Definitions/hex_ec/hex_7f/Def_TCS500_A_Automata.lean#L53-L66) starts with

$$
DD_0(A)=\{\varnothing,\{\varepsilon\},A^+,A^*\}.
$$

Here $\varepsilon$ is the empty word, $A^+$ consists of all nonempty words, and $A^*$ contains all words. Each successive level is defined by

$$
DD_{k+1}(A)=\operatorname{Bool}(\operatorname{Pol}(DD_k(A))).
$$

First, $\operatorname{Pol}$ forms finite unions of marked products $L_0 a_1 L_1 \cdots a_r L_r$, where each $a_i$ is a letter and each $L_i$ belongs to the current level. Then $\operatorname{Bool}$ closes the result under finite unions, intersections and complements relative to $A^*$. A product with $r=0$ simply gives $L_0$, so each level contains the preceding one. The example therefore gets **yes** at every level $k\geq 1$.

## What Lean checks

The [final declaration](DotDepth.lean#L38338-L38339) uses the benchmark's own definition of the problem.

```lean
theorem TCS500.Atlas.TCS6561 :
    AtlasA.TCS6561 := TreeCertificate.tcs6561
```

[Endpoint.lean](Endpoint.lean#L5-L8) checks the same proof against its expanded type.

```lean
example : ∀ k, AtlasA.Recursive fun x =>
    ∃ (a n : Nat) (D : AtlasA.DFA a n),
      0 < a ∧ x = D.code ∧ AtlasA.dotDepth k D.accepts :=
  TCS500.Atlas.TCS6561
```

The order of the quantifiers matters.

- **For each fixed level** $k$, [`AtlasA.Recursive`](Definitions/hex_59/hex_d0/Def_TCS500_A_Foundations.lean#L101-L126) requires a deterministic Turing machine that halts on every bit string $x$. It accepts exactly the valid encodings of DFAs over nonempty alphabets whose languages belong to level $k$. It rejects malformed inputs. The same machine handles every alphabet size $a$ and state count $n$.
- **For all levels together**, [`TreeCertificate.Target.all_codes_program`](DotDepth.lean#L38288-L38301) proves a stronger statement. There is one program that takes both $k$ and $x$ as input. On each input it eventually returns the correct Boolean answer. The program is chosen before either input is known.

## Why the algorithm can answer no

For a **yes** answer, [enumerate descriptions allowed at level $k$](DotDepth.lean#L7360-L7367) and check each for language equivalence with the input DFA. A matching description settles the question. If none exists, this search alone would run forever.

The key to a **no** answer is a pair of states, one accepting and one rejecting. Call a level-$k$ language a *test* on words. A pair of states is [*pointlike* at level $k$](DotDepth.lean#L2414-L2416) if, for every finite collection of tests, two words can be found that reach the respective states and give identical answers to every test in the collection. **The pair of states stays fixed. The two words may depend on the collection of tests.**

In the example above, the words $a$ and $b$ reach opposite states but agree on every level-zero test. At level one, the test “ends in $a$” distinguishes every word reaching the accepting state from every word reaching the rejecting state.

[The pair criterion](DotDepth.lean#L3881-L3896) says that the language lies outside level $k$ exactly when such a pair is pointlike. Both directions have a short explanation.

1. If $L(D)$ belongs to the level, the single test $L(D)$ distinguishes every accepted word from every rejected word.
2. If no such pair exists, choose a finite distinguishing collection for each accepting–rejecting pair. There are finitely many pairs. Combine their tests, then take the Boolean combination selecting precisely the answer patterns of accepted words. This describes $L(D)$ at level $k$.

The difficult step is turning the phrase “for every finite collection” into a search that can succeed in finite time. For levels $k\geq 2$, the proof uses [finite certificates involving regular languages of trees](DotDepth.lean#L35935-L35958). A valid certificate proves that the pair is pointlike, and every pointlike pair admits such a certificate. The proof also shows that [the search for certificates is effective](DotDepth.lean#L37954-L37970). [Separate rules handle levels 0 and 1](DotDepth.lean#L37883-L37934).

The [decision argument](DotDepth.lean#L7460-L7475) applies Mathlib's theorem that a predicate is decidable if both it and its complement are recursively enumerable. Imagine alternating steps of the two searches. Exactly one of them must succeed, so the combined procedure always halts.

The proof establishes termination and correctness. It gives no running-time bound or guarantee of practical efficiency.

## Reproduce the checks

Use Git, Bash, [Elan](https://github.com/leanprover/elan) and either `shasum` or `sha256sum`. Run these commands from the repository root. The first two commands fetch the dependencies and the compiled cache for the required Mathlib imports.

```bash
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get $(cat mathlib-imports.txt)
bash verify.sh
```

The [toolchain](lean-toolchain) selects Lean 4.33.1. The [Lake configuration](lakefile.toml) pins [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). For interactive use, run `lake build DotDepth` to populate the local build directory.

[verify.sh](verify.sh) checks [SHA256SUMS](SHA256SUMS), rebuilds the two external definition modules and the proof in a temporary directory, then runs [Endpoint.lean](Endpoint.lean) and [TraceSingle.lean](TraceSingle.lean). The latter checks declaration origins and traverses the proof dependencies. The script accepts two optional replay modes. Each includes the normal checks.

| Command | Additional check |
| --- | --- |
| `bash verify.sh --replay` | Replay the declarations in `DotDepth` with its imports loaded. |
| `bash verify.sh --fresh` | Replay the proof and its imports from an empty environment. Allow additional time and memory. |

To reuse an existing build of the pinned dependencies, set `MATHLIB_PACKAGES_DIR` to an absolute Lake packages directory containing Mathlib and its dependencies. Alternatively, set `DD_MATHLIB_PATH` to the colon-separated absolute paths of their compiled Lean libraries. The script defaults to two Lean threads. Set `LEAN_NUM_THREADS` to adjust this.

## Reading the proof

The single proof file retains section names for navigation. Start at the end for the theorem and work backwards, or search for the following labels.

| Question | Entry points in [DotDepth.lean](DotDepth.lean) |
| --- | --- |
| How are languages and marked products represented? | [Generation.Ordinary](DotDepth.lean#L2336), [Target.dotDepth_iff](DotDepth.lean#L2764) |
| How are simultaneous witnesses constructed? | [Generation.Full](DotDepth.lean#L5993), [Joint.Trim](DotDepth.lean#L14769), [ShapeTreeCompletion](DotDepth.lean#L17252) |
| How are the finite bounds chosen? | [Joint.Threshold](DotDepth.lean#L19744), [ShapeExact](DotDepth.lean#L20016), [Joint.Uniform](DotDepth.lean#L22331) |
| Why do the certificates work in both directions? | [Routing.Compile](DotDepth.lean#L32330), [Sound.Table](DotDepth.lean#L33433), [Queries.Equivalence](DotDepth.lean#L35914) |
| What makes the search effective? | [Automata.Verification](DotDepth.lean#L37826), [Verdict.End](DotDepth.lean#L37938) |
| How does this yield the exact benchmark theorem? | [Target.Parser](DotDepth.lean#L7788), [Target.Result](DotDepth.lean#L38277), [AtlasMachine.Compiler](DotDepth.lean#L917), [AtlasMachine.Official](DotDepth.lean#L38311) |

## Verification record and attribution

The [local compilation](verification/single-4.33.1.log) and [dependency inspection](verification/trace-single.log) report only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The theorem has no `sorry` dependency. The [kernel replay from an empty environment](verification/leanchecker-fresh.log) exited with status 0. These records document local checks of the proof source identified by [SHA256SUMS](SHA256SUMS). They do not imply external review or benchmark endorsement.

The two files under [Definitions/](Definitions/) are unchanged public definitions from Formalpedia. See [NOTICE.md](NOTICE.md) and [LICENSE.formalpedia](LICENSE.formalpedia) for provenance and license scope. The open problem template is excluded from the imports.
