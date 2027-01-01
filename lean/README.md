# Lean proofs for TCS500 #178 · v3

[Paper](../paper/paper.pdf) · [Statement](Definitions/hex_ec/hex_7f/Def_TCS500_A_Automata.lean#L66) · [Verification log](verification.log) · [Upstream definitions](NOTICE.md)

This directory contains a standalone formalization of the finite model argument and the decision procedures in **Every Level of the Dot-Depth Hierarchy Is Decidable**. It uses Lean 4.33.1 and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. There are no imports from earlier paper versions.

## What to check first

All names in this table except the last are relative to `DirectTests.Finite`.

| Statement | Where to read it | Meaning |
| --- | --- | --- |
| `Query.arbitrary_base` | [V7Application](Direct/V7Application.lean) | For every finite quotient-closed Boolean base and coloring morphism, choose tables, then compute a model for each height. The same model works for every valid mixed tree. |
| `finite_model`, `Query.finite_tests` | [V7Compute](Direct/V7Compute.lean), [V7Oracle](Direct/V7Oracle.lean) | Computable choice of precision and quotient representatives. Principal tests work simultaneously for all queries. |
| `Query.decide` | [V7Oracle](Direct/V7Oracle.lean) | A computable predicate on the input tables and a natural number encoding the query, with its specification on valid queries. |
| `membership`, `covering` | [DirectConclusion](Direct/DirectConclusion.lean) | Uniform procedures for positive and Boolean layers. The first table is a common automaton with acceptance subsets given separately. |
| `Answer.tuple`, `Answer.forced` | [V7Compute](Direct/V7Compute.lean) | Criteria for simultaneous agreement and forward neighborhoods. |
| `Rates.uniform` | [DirectRateResult](Direct/DirectRateResult.lean) | Computability of quantitative bounds used in the existence argument. The search can stop at the first successful certificate. |
| `uniform_machine` | [DirectConclusion](Direct/DirectConclusion.lean) | A single deterministic machine for the binary encoding of the integer level and DFA in Corollary 10.1. |
| `TCS500.Atlas.TCS6561` | [DirectConclusion](Direct/DirectConclusion.lean) | The exact fixed-level target `AtlasA.TCS6561` with the two upstream definition files. |

The machine statements include their coding and termination conditions. For the finite model, the effective input consists of two transition tables over a numbered alphabet and a height. The abstract-base theorem quantifies over algebras and morphisms and proves that appropriate tables exist. It does not interpret an arbitrary mathematical predicate as computable data. The tree specification allows free roots, arbitrary changes of grade and independent child choices. It imposes no conditions on malformed tree codes. The proofs give computability results without claiming a practical implementation.

## Mathematical correspondence

| Paper | Lean files and anchors |
| --- | --- |
| 1–2. Finite tests | [V7BaseAlgebra](Direct/V7BaseAlgebra.lean) and [V7Monoid](Direct/V7Monoid.lean) give the input presentations. [V7Positions](Direct/V7Positions.lean) proves that matching letter positions recovers boundary cuts and previous comparisons. The internal representation stores both. [V7Rect](Direct/V7Rect.lean) constructs principal upward sets. |
| 3. Universal trees | [GradedTest](Direct/GradedTest.lean) gives `Direct.Graded.Frame.universal`. [V7Mixed](Direct/V7Mixed.lean) proves normalization, a simultaneous choice of witnesses and the mixed-edge step. |
| 4. Common root | [V7RowSound](Direct/V7RowSound.lean) proves `Direct.Rows.Table.sound` from the row rules independently of the table construction. |
| 5–6. Joint supply | [TCS178](TCS178.lean) gives the semigroup calculus, including `allCuts` and `jointSplit`. [DirectSupply](Direct/DirectSupply.lean), [GradedGuard](Direct/GradedGuard.lean), [GradedDecorate](Direct/GradedDecorate.lean) and [GradedSingle](Direct/GradedSingle.lean) handle supply, guards and readings. |
| 7. Uniform splitting | [V7Lift](Direct/V7Lift.lean) and [V7Binary](Direct/V7Binary.lean) prove the height bound. [DirectCut](Direct/DirectCut.lean) handles all nested requests with one joint cut. [DirectProducts](Direct/DirectProducts.lean) proves `Direct.Limits.System.Cuts.splitCut` for a letter or the empty word. [V7Marked](Direct/V7Marked.lean) applies this same theorem to every generator. |
| 8. Extension | [V7Ideal](Direct/V7Ideal.lean), [V7Budget](Direct/V7Budget.lean), [V7Compression](Direct/V7Compression.lean) and [V7Product](Direct/V7Product.lean) give ideal descent, replay, ranked products and coverage. [DirectAdjoin](Direct/DirectAdjoin.lean) performs the extension. |
| 9. Selection | [DirectAF](Direct/DirectAF.lean) proves the tree-matching principle. [V7Selection](Direct/V7Selection.lean) proves `View.treeStability`, `Resolution.select` and `Resolution.maxima`, with finite tags for projections. [V7Stability](Direct/V7Stability.lean) and [DirectCertificate](Direct/DirectCertificate.lean) instantiate them for joint rows. |
| 10. Algorithms | [V7Families](Direct/V7Families.lean) relates the finite model to arbitrary finite tests. [DirectConclusion](Direct/DirectConclusion.lean) and [V7Application](Direct/V7Application.lean) give the final results above. |
| Appendix A | [V7Sharp](Direct/V7Sharp.lean) and [V7SharpMonoid](Direct/V7SharpMonoid.lean) give the two-slot examples and their laws, including the commutative monoid case. The lower bound concerns the abstract lifting theorem. |

These are pointers to formal statements. The code proves the mathematical claims it states. The manuscript, expository examples and bibliographical attributions remain subject to human review. For instance, the optimality examples and maximal-profile corollary are independent results. They are unnecessary for the decision algorithm.

## Uniform product coverage in Section 8

[Theorem 8.5](Direct/V7Product.lean) is `Direct.Products.Tower.uniformCoverage`. Its input monoid `X` can be infinite. The color monoid `C` and the ordered observation monoid `B` are finite. The structure takes a binary cut estimate and a positive bound `limit` on exponents. For every idempotent pair, it asks for one positive exponent within that bound whose power is idempotent and accepted by the relation.

* [V7Exponent](Direct/V7Exponent.lean) bounds the exponent by the cardinality of `B` and proves uniqueness of the idempotent power. `Direct.Products.powerTrigger` identifies the bounded condition at this default bound with acceptance of the idempotent power.
* [V7Balance](Direct/V7Balance.lean) doubles the number of pieces available per iteration of the binary cut bound. [V7Pieces](Direct/V7Pieces.lean) alternates single factors with nonempty intervals. An exponent `a` needs at most `2*a+1` pieces. Shorter lists keep their old color.
* [V7Height](Direct/V7Height.lean) builds the rank from the finite monoid using [V7Ideal](Direct/V7Ideal.lean). Absorption by the old idempotent gives strict ideal descent whenever the new idempotent differs. [V7Compression](Direct/V7Compression.lean) bounds the number of rounds.

[The application](Direct/V7ProductInstance.lean) works on words paired with old families. It uses `splitTwo` for the binary cut. [DirectTarget](Direct/DirectTarget.lean) proves `readyCorrection`, which allows `limit = 1`. The cost of a round is therefore two iterations of the binary cut bound. The executable bound in [DirectSchedule](Direct/DirectSchedule.lean) uses cardinalities to bound the number of colors and the height of the ideal order. [DirectAdjoin](Direct/DirectAdjoin.lean) gives Theorem 8.1. The proof chooses its precision before the final budget.

[Route](Direct/Route.lean) checks that the five main endpoints use the coverage theorem, its alternating and short cases, the binary cut argument, the ideal-rank argument and the one-step correction in the application. The general exponent bound is audited separately since the application uses exponent one.

The three-element example following Theorem 8.5 has a [separate Lean test](examples/PowerExample.lean). It checks that the first correction is unavailable, its square is accepted and the theorem applies with exponent two. This example is independent of the decision procedure. To check it after building the project, run `lake env lean -DwarningAsError=true examples/PowerExample.lean` from this directory.

## Reproducing the checks

Run the following commands in this directory with Python 3 and the specified Lean toolchain. The first two commands obtain the pinned packages and their precompiled libraries. If they are already installed, use the existing package directory.

```sh
lake update
lake exe cache get
python3 -B verify.py --jobs 1 > verification-new.log
python3 -B check.py --log verification-new.log
```

With a prepared environment the third command also accepts `--packages /path/to/.lake/packages` and `--lean /path/to/bin/lean`. The latter toolchain must include `leanchecker`. Supply `--work` to choose the parent of the fresh build directory. Use `--keep-build` to retain that directory. The standard library and pinned third-party packages are external dependencies. The source proofs of the factorization forest and tree-matching variants needed here are included.

[verify.py](verify.py) creates a separate directory and copies only the local Lean sources into it, placing the modules under `Direct/` at the Lean search root. It builds all modules in the import closure of [DirectAudit](Direct/DirectAudit.lean) with warnings treated as errors by Lean. The preserved upstream import may emit a module deprecation notice. The audit rejects local axioms and checks every imported project declaration, including generated ones, against the three permitted axioms `propext`, `Classical.choice` and `Quot.sound`. The script runs `leanchecker --fresh -v DirectAudit` and then [Route](Direct/Route.lean). The latter traverses proof bodies and definitions without following type-only edges. It checks dependencies for five endpoints, including uniform membership and the arbitrary-base theorem.

For an offline consistency check, use `python3 -B check.py` or `python3 -B check.py --paper` when the sibling paper and PDF are available. This compares the sources, hashes, log and module inventory. A full rebuild requires the preceding verification command. See [NOTICE.md](NOTICE.md) for the public definitions, hashes and licenses. No external verification service is needed.

## Dependencies in the archived run

The local build used precompiled dependencies without Git checkout metadata. The archive comment on the Mathlib source distribution and the `leantar -k` metadata on all 2,030 library cache entries recorded the pinned Mathlib revision. The following tables record the source archives checked locally. Files compared are the Lean sources and configuration entries selected for the comparison. The compiler used a fresh extraction of the precompiled library artifacts. For 2,030 modules, all 6,090 comparisons of the three object variants agreed with the existing library installation. This records the provenance of the inputs used here. Readers can repeat verification using a regular Lake checkout.

| Source archive | Recorded revision | Files compared | Differences |
| --- | --- | ---: | ---: |
| mathlib.tar.gz | `0df444a360eaa60ab8c11dca51a86af692955474` | 8855 | 0 |
| Cli.tgz | `6130a47896ce867c6a4a55373441e59e565bad0f` | 8 | 0 |
| LeanSearchClient.tgz | `5f4d51b81cbd3f6b32b156bfad9056621a040404` | 11 | 0 |
| Qq.tgz | `92c15be17b7caf78c2ad767ec40f89052d908d81` | 31 | 0 |
| aesop.tgz | `3448c0bcc5ce01b2d1546e483ec3620e32df3d0e` | 253 | 0 |
| batteries.tgz | `4488d40d070b9700d4d5a6aa342f0d40c31b2a2d` | 264 | 0 |
| importGraph.tgz | `16f02aa7642864af59f1ff0e384a015994db9118` | 40 | 0 |
| plausible.tgz | `b7eb3304aeae834b12dda98993a37f6a41f6f0bb` | 31 | 0 |
| proofwidgets.tgz | `4be2e3d5087eeb272cf5a8853b8f9dd025ef5957` | 48 | 0 |

The one import deprecation notice in the archived build comes from the unmodified upstream file `Def_TCS500_A_Foundations.lean`. The link to the public statement, the original revision of both files and their checksums appear in [NOTICE.md](NOTICE.md).

## Versioning

The public release tag is [v3](https://github.com/Musan-HaoWu/dot-depth-hierarchy/tree/v3). The prefix `V7` in some module names records the development draft number. Keeping these names preserves the exact Lean sources checked in the [archived build](verification.log). The [separate example](examples/PowerExample.lean) is included in the checksum manifest and has its own check described above. Earlier versions are available under [v2](https://github.com/Musan-HaoWu/dot-depth-hierarchy/tree/v2/lean) and [v1](https://github.com/Musan-HaoWu/dot-depth-hierarchy/tree/v1/lean).
