# Lean proof of TCS500 #178

[Theorem and proof idea](../README.md#what-lean-checks) · [Main proof](DotDepth.lean) · [Expanded statement](Endpoint.lean) · [Verification logs](verification/)

Open this directory as the Lean project root. With Git, Bash and Elan installed, run the following commands **from this directory**.

```bash
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get $(cat mathlib-imports.txt)
bash verify.sh
```

For kernel replay, use `bash verify.sh --replay` for the proof alone or `bash verify.sh --fresh` for the proof and its imports. See the [verification instructions](../README.md#reproduce-the-checks) for details.

The [toolchain](lean-toolchain) and [Mathlib revision](lakefile.toml) are pinned. The two benchmark modules in [Definitions/](Definitions/) retain their [original attribution and license](NOTICE.md).
