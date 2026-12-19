# The shape of revealed preference repair

The 12-page paper in [main.pdf](main.pdf) studies the least number of observation deletions needed to pass GARP at each uniform cost efficiency. [main.tex](main.tex) contains the figures and linked bibliography.

## Main result

For N observations, every repair curve is a sum of N−1 steps. Each step has a positive threshold at most one and a bit indicating whether to count the step at equality. Every sorted threshold list with any such bits is attainable on N goods with strictly positive prices. Theorems 4 and 5 give the construction and converse. The representation preserves the full curve and all budget suprema. It can change the identities of the optimal deletions. The construction allows the goods dimension to vary. Bibliographic priority is unconfirmed.

CCEI is the supremum of passing efficiencies. The loss 1−CCEI can be an unattained infimum. The HM statistic here counts observations retained under GARP at efficiency one. Its deletion distance is N−HM. The original Houtman–Maks formulation uses SARP. WARP and SARP in this package exclude two-way weak comparisons of distinct bundles along the relevant paths. GARP allows ties. Prices are strictly positive, quantities nonnegative and own expenditures positive.

## Proof map

All declarations use the RP namespace. The [assumption ledger](assumptions.tsv) gives the full signature and section of each of the 76 named theorems. [Statements.lean](Statements.lean) regenerates [statements.txt](statements.txt).

| Source | Entry points |
| --- | --- |
| [Core](Papers/Core.lean) | rank_drop, geometric_support, garp_afriat |
| [Utility](Papers/Utility.lean) | rational_garp, afriat_regular, afriat_theorem |
| [Frontier](Papers/Frontier.lean) | hm_maximum, sharp_frontier, ccei_lub, loss_minimum |
| [Certificates](Papers/Certificates.lean) | bottleneck_min, best_subsample, transversal_min |
| [Examples](Papers/Examples.lean) | warp_separation, garp_separation |
| [Staircase](Papers/Staircase.lean) | staircase, staircase_inverse |
| [Representation](Papers/Representation.lean) | representation, profile_preserved, endpoint_extreme |

The exact comparison rule excludes a strict edge with a surviving weak return path. The formal obstruction sets are all failing induced subpanels. The paper explains the equivalent simple-cycle formulation. The independent [Python verifier](verify.py) explicitly enumerates those cycles and checks raw expenditure closure. The nonnested example in Section 9 is a separate paper proof and Python check.

## Reproduction

Use Lean 4.33.1 and the compiled Mathlib v4.33.1 packages locked in the manifest, Python 3.10 or later with the standard library, Git, Bash, GNU coreutils, Poppler and Tectonic 0.17.0 with its cached TeX resources. Byte identity assumes the same toolchain, fonts and TeX bundle. The provided local package symlink is ignored by version control. The script recreates it from the adjacent pinned cache when absent. For another location, set MATHLIB_PACKAGES to the compiled packages directory before the first build.

```sh
./build.sh
sha256sum --check SHA256SUMS.txt
```

The build checks the nine dependency revisions and compiles every project module directly with Lean. This avoids writing build traces into the shared packages. It regenerates [Audit.lean](Audit.lean) and prints transitive dependencies in [axioms.txt](axioms.txt). The checker compares all entries against the allowed set and validates every ledger signature. The verifier writes [verification.txt](verification.txt). Tectonic runs offline in deterministic mode and the build rejects unresolved references or box warnings. The manifest covers the top-level package files and Lean modules, excluding itself and the local build cache.

Run `./reproduce.sh` to check the shipped manifest first, then compile in a fresh temporary directory from authored sources alone. The script compares each rebuilt file and the manifest byte for byte. It expects the package dependency link to exist after the first build.
