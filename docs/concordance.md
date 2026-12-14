# Source concordance

Brice Pouly, [Critical divisor weights and the localisation of parity defects](https://doi.org/10.5281/zenodo.24578863). The statement headings and source locations refer to the [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) Zenodo release. This index pairs the printed headings with TeX environments in input order. It includes 24 entries. Labels, when shown, are taken from the statement. A heading may introduce an external input, a conditional statement or a result proved in the paper. The index records their locations without assigning proof status.

Page numbers count PDF pages starting at one. File paths are relative to the root of the source ZIP. [The machine-readable index](statements.json) includes full paths and SHA-256 digests of the inclusive line spans, with LF line endings and no final newline. The `refs` field lists explicit LaTeX cross-references in the statement only. It does not describe the proof dependencies.

## `Critical_Divisor_Weights.pdf`


### `critical-divisor-weights/main.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 1.1 | 2 | 68–80 | `Localisation and compensation` |

### `critical-divisor-weights/localisation.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 2.1 | 4 | 10–16 | `Two frequency bounds` |
| Lemma 2.2 | 5 | 37–43 | `Sieve estimate with a prescribed divisor` |
| Lemma 3.1 | 6 | 75–80 | `lem:models` |

### `critical-divisor-weights/dispersion.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 3.2 | 8 | 4–17 | `Two estimates for the same reciprocal sum` |
| Proposition 3.3 | 9 | 34–36 | `prop:cornercut` |

### `critical-divisor-weights/localisation.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Corollary 3.4 | 12 | 162–164 | `cor:grid` |
| Corollary 3.5 | 12 | 169–190 | `The three ranges of orders` |

### `critical-divisor-weights/observations.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 4.1 | 13 | 4–10 | `lem:reflection` |
| Theorem 4.2 | 13 | 17–23 | `One coefficient at the corner` |
| Corollary 4.3 | 14 | 40–42 | `Identification by opposite signs` |
| Lemma 5.1 | 14 | 51–54 | `Support from moments` |
| Corollary 5.2 | 15 | 66–72 | `cor:anchor` |
| Theorem 5.3 | 15 | 87–94 | `The decay rate in a thin strip` |
| Corollary 5.4 | 16 | 110–112 | `cor:strip` |
| Corollary 5.5 | 16 | 123–130 | `An opposite-sign diagonal criterion` |

### `critical-divisor-weights/anchored.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 5.6 | 17 | 11–18 | `Local test at the half level` |
| Theorem 5.7 | 19 | 63–72 | `The prime defect from even Fourier observations` |

### `critical-divisor-weights/columns.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Proposition 6.1 | 21 | 13–24 | `prop:physical` |

### `critical-divisor-weights/quartic.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 7.1 | 23 | 13–28 | `th:quartic` |
| Lemma 7.2 | 24 | 38–40 | `lem:may` |

### `critical-divisor-weights/realdata.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem A.1 | 26 | 10–19 | `th:real` |
| Proposition A.2 | 28 | 61–72 | `Errors in the additional real observations` |
| Corollary A.3 | 29 | 105–107 | `Sharpness for one exact combined observation` |

## Reproduce the source check

Run `python3 scripts/check_sources.py` from the project root, or supply a directory containing the original ZIP and PDF files as its argument. It checks every artifact against [the pinned release](source.json), reads the TeX in memory and verifies the span digests. This is a source-integrity check. Correct interpretation of every statement still requires reading the paper.
