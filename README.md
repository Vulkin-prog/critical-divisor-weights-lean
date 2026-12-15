# Critical divisor weights and the localisation of parity defects

Lean 4 companion to [Brice Pouly’s paper](https://doi.org/10.5281/zenodo.24578863). **Partial formalisation.** The analytic localisation theorem is still open in this project. The [coverage and research log](docs/findings.md) distinguishes the new theorems, finite reductions and outstanding inputs. The [concordance](docs/concordance.md) locates all 24 source statements.

Read the [seven-page research note](docs/optimal-recovery.pdf) or its [LaTeX source](docs/optimal-recovery.tex) for the proposed minimax theorem, a comparison at two locations and the scope of the analytic argument.

* [Optimal tests](DivisorWeights/Optimal.lean) attain first nonzero odd derivative **4d + 1** with d positive real samples. The bound is sharp even for signed weights. The [equations](DivisorWeights/Rigidity.lean) characterise the optimal nodes. A [comparison principle](DivisorWeights/Certificate.lean) gives rigorous error bars.
* [Moment formulation](DivisorWeights/Laguerre.lean) proves the exact order, normalisation and noise bound of the original rule from finite quadrature equations. [Exact mixture](DivisorWeights/Scales.lean) gives the algebra needed to hide several exact readings simultaneously.
* [Dyadic identity](DivisorWeights/Dyads.lean) proves the Taylor identity for every real X > 1. [Sieve reduction](DivisorWeights/Sieve.lean) isolates the two outstanding arithmetic estimates. [Moving probes](DivisorWeights/Probes.lean) and [sharpness](DivisorWeights/Sharp.lean) give the exact weighted difference constant.

## Reproduce

Use [Lean 4.37.0-rc2](lean-toolchain) with the committed manifest.

```sh
lake exe cache get
lake build
python3 scripts/axioms.py
lake comparator --paranoid --json
python3 scripts/check_sources.py
python3 scripts/diagnostics.py /path/to/Critical_Divisor_Weights_sources.zip
```

The last command checks the archive hash before replaying its Python programs. It also certifies 12 sets of nodes and bounds on their noise gains. See the [diagnostics](docs/diagnostics.json). The comparator needs its Linux sandbox and checker binaries. [Challenge](Challenge.lean) is the independent statement file with expected placeholders. Only [Solution](Solution.lean) imports the proofs. [Validation](docs/validation.json), [axiom inventory](docs/axioms.json), [six local checks](docs/comparator-report.json) and [Verso rendering](docs/rendering.json) document the evaluated scope. This is one draft for Palomar. No submission has been made.

[Apache-2.0](LICENSE) for software. The manuscript and source headings retain [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). OpenAI Codex (GPT-6) prepared the proofs, checks and notes at the author’s request.
