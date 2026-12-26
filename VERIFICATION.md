# Local verification record

Times are in UTC on 26 December 2026. The source checks apply to the files in this release. All proof dependencies are local to this project and its pinned Lean and Mathlib dependencies. The formal status is described in [THEOREMS.md](THEOREMS.md).

## Locked inputs

| Component | Value |
| --- | --- |
| Lean | 4.37.1, `6be762c4573d467cf3159beda61a8e74cc269a36`, arm64 macOS |
| Mathlib | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| SHA-256 of lean-toolchain | `8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205` |
| SHA-256 of lake-manifest.json | `97208ae6d80269dfc03b058adea513e9a3afc8ec950c4eda239608c2115c116b` |

## Fifteen physical statements

All proof inputs, including the independent specification, configuration and eight test files, were checked against a clean extraction. The sandboxed Comparator command on this macOS host stopped solely for lack of Linux namespaces. The trusted local replay omitted the sandbox. This local result makes no claim about a hosted verification.

| Command | Exit | Result |
| --- | ---: | --- |
| `lake --no-build build +Mathlib:olean` | 0 | All 18,443 cache jobs up to date in the clean copy |
| `python3 scripts/spec.py` | 0 | Challenge generated from the specification, declarations agree |
| `lake build` | 0 | 7,508 jobs, including the full Solution and Sqg targets |
| `lake env lean validation/NAME.lean` | 0 each | Check, Extended, Sheet, Fisher, Anisotropic, Odd, Directed, Shear |
| `python3 scripts/check.py` | 0 twice | Working tree and clean copy. Each produced 302 axiom reports for 301 distinct declarations |
| `lake comparator` | 2 | macOS lacks Linux namespaces |
| `lake comparator --inadvisably-no-sandbox` | 0 | Default kernel accepted the solution for all fifteen comparisons |
| `python3 scripts/paper.py` | 0 | 18 TeX files, 32 cited references, 146 labels. Independent build from the source ZIP produced the identical 46-page PDF |

The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The fifteen deliberate comparison placeholders in Challenge are outside the proof dependencies. The theorem map and the last section of the paper delimit the results checked in Lean.

## SHA-256 record

| Item | Digest |
| --- | --- |
| Working tree check log | `2e7adf8d3f2e560b3d93ef6b0d4643fb5b57159c003822fe7e118f4fea9607da` |
| Clean check log | `0c314cc026d3712aa34af557ec2e3316b42a93a47f08c2246166a25d1ba08803` |
| Local Comparator log | `b019196defb7f4f0b29bbe778b4ee26a3d4ed7a21330fbf650e538aa7aa3e6c6` |
| TeX source ZIP | `6e56a4ed202fffc936ce7a51376d9959bc311e34f22feb6112effb874e3948b8` |
| PDF | `311d0d13579a6f1e32f12fa555d2484f5f280495d33cf8ba7c7a8e1467931baa` |
