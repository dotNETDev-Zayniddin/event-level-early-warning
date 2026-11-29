# Event-Level Efficiency Limits of Time-Homogeneous Alert Rules Driven by Exact Posterior Risk in Cyberattack Early Warning

This archive accompanies the paper. It contains the Lean 4 proofs of the coverage bounds and their asymptotic order, and the Python scripts and reference outputs for the numerical illustration. The scripts generate finite synthetic scenarios using fixed seeds. They require no external dataset.

## Reproduce Table 1 and the English figure

From the root of the extracted archive, run the following commands with Python 3. The scripts use only the standard library.

```sh
python3 -I scripts/r004_numeric.py
python3 -I scripts/plot_bounds.py en
```

The first command writes `RESULTS.json` and `FIGURES/bounds.svg`. In `RESULTS.json`, the entries under `E1_E2` give the table columns `m`, `L`, `R_min_d` and `U`. The family minimum is a numerical grid estimate. The entries under `E2_crosscheck` and `E3` record the numerical checks. The second command writes the English figure to `FIGURES/bounds_en.svg`.

The original calculation plan is retained in `EXPERIMENT_PROTOCOL.md` with its script checksum in `PROTOCOL.sha256`. In the implemented generator, the minimum lead is drawn from 0 and 1, and histories are resampled until the total number of decision cells is at most 12. The figure shows the minimum over the short/long family. The output stores aggregate checks and any violations.

## Check the proof

Install Elan and Git, then run the following commands. The first setup requires network access to obtain the Lean toolchain and the pinned Mathlib dependencies.

```sh
cd lean
lake exe cache get
lake build CyberLean.R004K01Main
```

The file `lean/lean-toolchain` specifies Lean 4.37.0-rc1. The checked-in Lake manifest records the dependency revisions. The main file is `lean/CyberLean/R004K01Main.lean`. In namespace `CyberLean.R004K01`, the declarations `cstar_lower`, `cstar_upper`, `cstar_one` and `cstar_isTheta` state the lower bound, the upper bound, the value at one overlapping window and the asymptotic order, respectively.

## Verify the archived files

From the archive root, on systems with GNU coreutils, run `sha256sum -c SHA256SUMS`. Running either Python command again replaces its output with the recomputed version.
