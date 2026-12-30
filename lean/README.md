# Lean proofs for TCS500 #178 · v2

[Paper](../paper/paper.pdf) · [Statement](Definitions/hex_ec/hex_7f/Def_TCS500_A_Automata.lean#L66) · [Verification log](verification.log) · [中文证明索引](README-zh.md) · [Upstream definitions](NOTICE.md)

## Formal statement

The [common-root proof](Direct/DirectConclusion.lean) provides `TCS500.Atlas.TCS6561 : AtlasA.TCS6561` and `DirectTests.Finite.uniform_machine : AtlasA.Recursive DirectTests.Finite.fullLanguage`. The [chain proof](Direct/V6ChainMachine.lean) proves the same statements independently of the common-root argument.

The external reduction for half levels and the running time of the abstract inclusion test are outside the formalization. Both decision results concern integer levels. The supplementary arguments cover [stabilization without a stopping rule](Supplement/TreeStability.lean) and [the unary parity example](Supplement/ParityExample.lean).

## Reproduce the checks

Use Python 3 and [Elan](https://github.com/leanprover/elan). Run the following commands in this directory. The [toolchain](lean-toolchain) selects Lean 4.33.1 and [Lake](lakefile.toml) pins Mathlib to `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
python3 -B check.py --paper
lake update
lake exe cache get
python3 -B verify.py --jobs 3 > verification-new.log
python3 -B check.py --paper --log verification-new.log
```

The first command compares the archived sources, paper and logs with their SHA-256 manifests. When working with a standalone copy of this directory, omit `--paper`. The fresh build uses an empty directory for local modules and runs `leanchecker --fresh` on both import closures. With a matching dependency cache, pass `--packages /path/to/.lake/packages` to [verify.py](verify.py). Use `--lean /path/to/bin/lean` to select the executable.

[DirectAudit](Direct/DirectAudit.lean) checks 453 named theorems. [SupplementAudit](Supplement/SupplementAudit.lean) checks 35 more. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. [Route](Direct/Route.lean) inspects the actual proof terms of all four machine theorems. The unchanged [upstream definitions](NOTICE.md) produce a deprecation warning about `Mathlib.Data.Nat.Lattice`.

## Versioning

The public release tag is [v2](https://github.com/Musan-HaoWu/dot-depth-hierarchy/tree/v2). Some module names start with `V6`, the draft number used during development. We kept every Lean source file byte-for-byte identical to the one checked in the saved build. All local imports are included here. The [original release](https://github.com/Musan-HaoWu/dot-depth-hierarchy/tree/v1/lean) is available separately.
