# Decidability of the dot-depth hierarchy

Lean 4 formalization of [TCS500 #178 · TCS-6561](https://vaclavrozhon.github.io/TCS500/index.html#TCS-6561).

Given a nonnegative integer $k$ and a deterministic finite automaton $D$ over a finite nonempty alphabet $A$, one algorithm decides whether $L(D)$ belongs to $DD_k(A)$. The proof uses the four-language basis $DD_0(A)=\{\varnothing,\{\varepsilon\},A^+,A^*\}$ and the iteration $DD_{k+1}=\operatorname{Bool}(\operatorname{Pol}(DD_k))$. It gives no running-time bound.

[Proof](DotDepth.lean) · [Expanded statement](Endpoint.lean) · [Verification logs](verification/) · [Definition sources](NOTICE.md)

## The theorem

The [benchmark](Definitions/hex_ec/hex_7f/Def_TCS500_A_Automata.lean#L62-L66) asks for one decider per fixed integer level. The final declaration of [DotDepth.lean](DotDepth.lean#L38338-L38339) is

```lean
theorem TCS500.Atlas.TCS6561 :
    AtlasA.TCS6561 := TreeCertificate.tcs6561
```

[Endpoint.lean](Endpoint.lean) checks this declaration against the expanded statement. For each level, the same deterministic machine must halt on every bit string. It accepts exactly the valid encodings of DFAs satisfying the level predicate. The intermediate theorem [TreeCertificate.Target.all_codes_program](DotDepth.lean#L38296) also allows the level to be part of the input.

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

The [local compilation](verification/single-4.33.1.log) and [dependency inspection](verification/trace-single.log) report only `propext`, `Classical.choice` and `Quot.sound`. The [fresh replay](verification/leanchecker-fresh.log) exited with status 0. These logs document local checks of the proof source identified by [SHA256SUMS](SHA256SUMS). No external review or benchmark endorsement is implied.

The two files under [Definitions/](Definitions/) are unchanged public definitions from Formalpedia. See [NOTICE.md](NOTICE.md) and [LICENSE.formalpedia](LICENSE.formalpedia) for provenance and license scope. The open problem template is excluded from the imports.
