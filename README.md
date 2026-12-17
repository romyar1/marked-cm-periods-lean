# Marked periods of CM abelian varieties and the Colmez conjecture

This checkout contains all 1,880 selected Lean modules for the December 8 publication draft. Only public dependencies are needed to build them. The [proof map](Colmez%20Lean/RESULTS.md) gives the draft’s 45 labels, line numbers and links to 194 declarations. The manuscript is separate. Its SHA-256 is `3266edfbff5ea5007979b550bdf7714f5145bb4ede8d0a20295d1cdac314bf40`.

## Statements and assumptions

- [The marked lower bound](Colmez%20Lean/ColmezArithmetic/IntrinsicSign.lean) holds at every embedding in the CM type. The proof of `Colmez.marked_height_lower_bound` uses neither an averaged height theorem nor a period functional.
- [The period theorem](Colmez%20Lean/ColmezArithmetic/RationalTheorem.lean) identifies the geometric functional with the Artin logarithmic derivative on balanced class functions, with inversion in the argument. [The stable height corollary](Colmez%20Lean/ColmezArithmetic/StableExtension.lean) treats the full ring of integers acting after a finite extension.
- **Both the period and height deductions assume the cited Galois CM average.** [`Colmez.YuanZhang`](Colmez%20Lean/ColmezArithmetic/YuanZhang.lean) is an explicit hypothesis on abelian schemes, their tangent signatures and the quadratic L-series. Its source is Yuan and Zhang, Theorem 1.1 and erratum, as cited by the draft. This repository does not prove that input.
- In [Lemma 7.3](Colmez%20Lean/ColmezArithmetic/BostLinear.lean), the uniform supremum estimate and the lower bound $M \geq -Cf$ on the mean hold without the direct-image formula. The two-sided estimate $|M| \leq Cf$ uses that formula as an explicit hypothesis (`P.Degree`) together with compatible induction. The determinant argument uses [the weaker bound](Colmez%20Lean/ColmezArithmetic/BostUniform.lean) $|M| \leq f x^{30}$ for sufficiently large $x$, without the direct-image hypothesis.

The formalization uses split de Rham coordinates, integral tensor lattices and comparison maps. The comparison with a separately constructed cohomological realization of Colmez's functional lies outside these proofs. The [paper map](Colmez%20Lean/RESULTS.md) records alternative proof methods and the distinctions between geometric assumptions and Lean axioms.

## Check the sources

Record the commit with `git rev-parse HEAD` and use that full SHA for subsequent runs. Start at the repository root. These checks need no network access.

```sh
python3 -B prepare_shared.py
shasum -a 256 -c SHA256SUMS
cd "Colmez Lean"
python3 -B check_selection.py
```

The [source list](SharedSources.json) records the original paths and Git blob IDs of the 64 [SharedLean modules](Shared%20Lean/SharedLean) from commit `9087808616f89cc7615c60d402122c80699f2e9d`. The repository URL is provenance only. The [local checker](prepare_shared.py) reads these files in place and rejects missing, extra, redirected or altered inputs. The [selection checker](Colmez%20Lean/check_selection.py) runs [readback](Colmez%20Lean/readback.py) and checks the proof map, source hashes and local import closures. If you have the manuscript separately, pass `--paper "$PAPER"` to `check_selection.py` with `PAPER` set to its filename to check its hash and all 45 TeX locations.

## Rebuild the arithmetic proof on Lean 4.36.0

Use a fresh checkout with `Colmez Lean` and `Shared Lean` side by side. Use Python 3.9 or newer, Git, curl, Elan and space for the public dependencies and their build products. The Lake files in the checkout target the historical core only. Run the following from `Colmez Lean`. Keep the new, empty build directory outside the checkout.

```sh
elan toolchain install leanprover/lean4:v4.36.0
BUILD="$(mktemp -d)"
LEAN_NUM_THREADS=2 python3 -B prepare_upstream.py "$BUILD/upstream"
python3 -B verify.py --upstream "$BUILD/upstream" --jobs 2 --receipt "$BUILD/rebuilt.json"
python3 -B readback.py --rebuilt "$BUILD/rebuilt.json"
python3 -B check_selection.py --upstream "$BUILD/upstream" --resolve
```

The new receipt `rebuilt.json` and its companion `rebuilt.paths.json` stay in `$BUILD`. Readback compares them with this checkout, including the 94 proof roots and all 194 mapped names. The last command asks Lean to resolve all 4,189 direct imports. It requires the same Lean release and compiler commit as the historical record and allows the host platform to differ.

[Preparation](Colmez%20Lean/prepare_upstream.py) checks the source archive for AxiomMath/erh-totally-real at `c578e9b1b80b7d649bde82eb8f0ff02d176ae301` and its dependency revisions. Mathlib is pinned to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and Tau Ceti to `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`. An isolated [compatibility overlay](Colmez%20Lean/compatibility.py) resolves overlapping declarations in the pinned libraries. See the upstream [license](Colmez%20Lean/third_party/erh-totally-real/LICENSE), [notice](Colmez%20Lean/third_party/erh-totally-real/NOTICE) and [attributions](Colmez%20Lean/third_party/erh-totally-real/ATTRIBUTION.md).

The [verifier](Colmez%20Lean/verify.py) recompiles the local import graph with warnings as errors, checks for dependencies outside `propext`, `Classical.choice` and `Quot.sound`, and runs the [proof dependency audit](Colmez%20Lean/proof_audit.py). The compiler and external build objects are trusted. Axiom checks alone do not detect assumptions supplied as theorem parameters.

## Historical evidence

The [selected evidence](Colmez%20Lean/audit/publication.json) comes from a larger Lean 4.36.0 run over 1,940 modules. The selection omits 60 modules and trims five support files to remove independent variants of the paper's argument. The [aggregate import](Colmez%20Lean/ColmezArithmetic.lean) and proof audit follow this selection. No retained proof body was rewritten.

The [source comparison](Colmez%20Lean/audit/selection.json) records 1,874 byte-identical files in the 1,880-module selection. These include the files containing all 194 distinct names in the manuscript map. Of those names, 169 have unchanged local import closures. The other 25 are in files that import one of the shortened support files directly or indirectly. A change in imports alone does not establish a change in the proof of a particular declaration.

For `Colmez.marked_height_lower_bound`, the entire local import closure of 1,760 modules has the same source hashes as before. Lean 4.36.0 resolved all 4,189 direct imports in the selected graph. This check determines where Lean finds the source files. It does not check proof terms.

A separate Lean 4.36.0 check recompiled the 167 modules whose only outside imports come from Mathlib. It checked 2,283 declarations and matched all 37 names listed for those modules. The subset touches 18 labels and covers none of them in full. The 94 saved proof traces describe the earlier environment. Neither that record nor the subset check certifies the full selection. The commands above produce new evidence for the exact checkout.

To repeat only the Mathlib subset check, use a new external directory and run `python3 -B check_selection.py --upstream "$BUILD/upstream" --prepare --resolve --focus --jobs 2` from `Colmez Lean`. This skips the external analytic results. With an already prepared upstream tree, omit `--prepare`.

### Optional historical core

The checked [126-module core](Colmez%20Lean/audit/core.json) retains its original Lean 4.33.1 Lake files. It is included in the arithmetic build on 4.36.0. A core-only rebuild from `Colmez Lean` uses the commands below. Skip this step for the full proof.

```sh
elan toolchain install leanprover/lean4:v4.33.1
lake exe cache get
python3 -B verify.py --jobs 2 --receipt "$(mktemp -d)/core.json"
```
