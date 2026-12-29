# Lean formalization of TCS500 #178

[Project overview](../README.md) · [Proof source](DotDepth.lean) · [Expanded statement](Endpoint.lean) · [Verification logs](verification/)

## Formal statement

The [final declaration](DotDepth.lean#L38338-L38339) proves the exact benchmark proposition [`AtlasA.TCS6561`](Definitions/hex_ec/hex_7f/Def_TCS500_A_Automata.lean#L62-L66).

```lean
theorem TCS500.Atlas.TCS6561 :
    AtlasA.TCS6561 := TreeCertificate.tcs6561
```

[Endpoint.lean](Endpoint.lean#L5-L8) checks the theorem against the expanded type.

```lean
example : ∀ k, AtlasA.Recursive fun x =>
    ∃ (a n : Nat) (D : AtlasA.DFA a n),
      0 < a ∧ x = D.code ∧ AtlasA.dotDepth k D.accepts :=
  TCS500.Atlas.TCS6561
```

For each level `k`, [`AtlasA.Recursive`](Definitions/hex_59/hex_d0/Def_TCS500_A_Foundations.lean#L101-L126) requires a deterministic Turing machine that halts on every bit string. It accepts exactly the valid encodings of DFAs over nonempty alphabets whose languages belong to that level. The same machine handles every alphabet size and state count. Malformed inputs are rejected.

The stronger [`TreeCertificate.Target.all_codes_program`](DotDepth.lean#L38296-L38301) selects a single program before quantifying over the level and the input string. [`AtlasMachine.compile`](DotDepth.lean#L933-L940) connects computability in Mathlib to the benchmark's machine model.

## Reproduce the checks

Open `lean/` as the project root. Run the following commands **from this directory** using Git, Bash, [Elan](https://github.com/leanprover/elan) and either `shasum` or `sha256sum`.

```bash
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get $(cat mathlib-imports.txt)
bash verify.sh
```

The [toolchain](lean-toolchain) selects Lean 4.33.1. The [Lake configuration](lakefile.toml) pins [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). For interactive use, run `lake build DotDepth`.

[verify.sh](verify.sh) checks [file hashes](SHA256SUMS), rebuilds the two benchmark definition modules and the proof in a temporary directory, then runs [Endpoint.lean](Endpoint.lean) and [TraceSingle.lean](TraceSingle.lean). The second file checks declaration origins and traverses the proof dependencies.

The only warning comes from the [unmodified TCS500 Foundations file](Definitions/hex_59/hex_d0/Def_TCS500_A_Foundations.lean#L19), which imports `Mathlib.Order.Lattice.Nat` through the deprecated module `Mathlib.Data.Nat.Lattice`. The script checks `DotDepth.lean` with warnings treated as errors.

| Command | Scope |
| --- | --- |
| `bash verify.sh` | Rebuild and check the statement and dependencies. |
| `bash verify.sh --replay` | Also replay the proof with its imports loaded. |
| `bash verify.sh --fresh` | Also replay the proof and its imports from an empty environment. This requires more time and memory. |

To reuse prebuilt dependencies, set `MATHLIB_PACKAGES_DIR` to an absolute Lake packages directory containing Mathlib and its dependencies. Alternatively, set `DD_MATHLIB_PATH` to their colon-separated absolute Lean library paths. The script defaults to two Lean threads. Set `LEAN_NUM_THREADS` to adjust this.

## Reading the proof

[DotDepth.lean](DotDepth.lean) preserves the original section names. If a browser truncates the file, open it locally and search for the names below.

| Step | Source |
| --- | --- |
| Match the inductive language syntax to the benchmark | [Generation.Ordinary](DotDepth.lean#L2336), [Target.dotDepth_iff](DotDepth.lean#L2764) |
| Reduce nonmembership to a pointlike pair of states | [pointlike](DotDepth.lean#L2414-L2416), [membership](DotDepth.lean#L3881-L3896), [nonmember_iff](DotDepth.lean#L7430-L7450) |
| Construct simultaneous witnesses | [Generation.Full](DotDepth.lean#L5993), [Joint.Trim](DotDepth.lean#L14769), [ShapeTreeCompletion](DotDepth.lean#L17252) |
| Choose finite bounds | [Joint.Threshold](DotDepth.lean#L19744), [ShapeExact](DotDepth.lean#L20016), [Joint.Uniform](DotDepth.lean#L22331) |
| Prove certificate completeness and soundness | [Routing.Compile](DotDepth.lean#L32330), [Sound.Table](DotDepth.lean#L33433), [Queries.Equivalence](DotDepth.lean#L35914) |
| Combine the two effective searches | [membership_computable_of_pairs](DotDepth.lean#L7471-L7475), [Automata.Verification](DotDepth.lean#L37826), [Verdict.End](DotDepth.lean#L37938) |
| Obtain the theorem for encoded automata | [Target.Parser](DotDepth.lean#L7788), [Target.Result](DotDepth.lean#L38277), [AtlasMachine.Official](DotDepth.lean#L38311) |

## Verification record and attribution

The [compiler output](verification/single-4.33.1.log) and [dependency inspection](verification/trace-single.log) report only `propext`, `Classical.choice` and `Quot.sound`. The theorem has no `sorry` dependency. The [fresh kernel replay](verification/leanchecker-fresh.log) exited with status 0. These logs record local verification.

The original Lean formalization, build and verification scripts, and accompanying documentation are licensed under the [Apache License, Version 2.0](../LICENSE).

The two modules in [Definitions/](Definitions/) are unchanged public definitions from Formalpedia. The proof does not import the open problem template. See [NOTICE.md](NOTICE.md) for attribution and [LICENSE.formalpedia](LICENSE.formalpedia) for the upstream license.
