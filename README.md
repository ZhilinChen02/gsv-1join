# Optimal verification of graph states is closed under split composition

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24553328.svg)](https://doi.org/10.5281/zenodo.24553328)

This repository contains the paper, a Lean 4 formalization of the main theorem, and the scripts behind the numerical checks.

## Result

Dangniam, Han and Zhu ([Phys. Rev. Research 2, 043323 (2020)](https://arxiv.org/abs/2007.09713)) conjectured that every graph state of a graph with at least one edge can be verified with the optimal spectral gap: 2/3 with Pauli measurements and 1/2 with X and Z measurements only. This work proves:

- **Theorem.** Both conjectures are closed under the 1-join (split composition) of graphs, with an explicit glued strategy.
- **Corollary.** Both conjectures hold for all distance-hereditary graphs, including trees, cographs and repeater graphs.
- **Corollary.** A minimal counterexample must be prime with respect to split decomposition.
- **Computations.** Floating-point linear programming finds no counterexample on at most 9 vertices (X/Z) or 8 qubits (Pauli).

The full conjectures remain open for prime graphs.

## Contents

| Path | Content |
| --- | --- |
| `paper/main.tex`, `paper/main.pdf` | The paper |
| `lean/GSV.lean` | Formalization of the main theorem (`GSV.join_attains`) |
| `lean/lakefile.toml`, `lean/lake-manifest.json`, `lean/lean-toolchain` | Lake project pinned to Lean 4 v4.36.0 and Mathlib `v4.36.0` (commit `fc4f59e5`) |
| `scripts/` | Python checks (see below) |
| `logs/` | Output of every script, as used in the paper |

## Checking the Lean proof

```bash
git clone https://github.com/ZhilinChen02/gsv-1join
cd gsv-1join/lean
lake exe cache get      # download compiled Mathlib
lake build              # checks GSV.lean
```

Expected result: `Build completed successfully`, with no errors, no warnings and no `sorry` (compiling `GSV.lean` itself takes about 5 seconds once Mathlib is in place). The last line of `GSV.lean`, `#print axioms GSV.join_attains`, should list only `propext`, `Classical.choice` and `Quot.sound`. The formalization takes the F₂ row-space model as its definition. The physical reduction (a Pauli test accepts |G_w⟩ iff w ∈ R_μ) and the corollaries are proved on paper only.

## Running the scripts

Requires Python 3 with `numpy`, `scipy`, `networkx` and `pynauty` (`pip install -r scripts/requirements.txt`).

| Command (in `scripts/`) | What it checks | Runtime |
| --- | --- | --- |
| `python base_protocols.py` | Base strategies for K2, P3, K3, exact | seconds |
| `python k4_lemma.py` | Inequality on K4 (Lemma 8 in the paper): vertex enumeration and LP certificates | seconds |
| `python join_check.py` | Glued strategy on random 1-joins and on distance-hereditary graphs, exact | ~1 min |
| `python exhaustive.py xz8` | X/Z, all 11,117 connected 8-vertex graphs | ~3 min |
| `python exhaustive.py pauli8` | Pauli, all 101 LC classes on 8 qubits | ~1 min |
| `python exhaustive.py xz9` | X/Z, all 261,080 connected 9-vertex graphs (6,702 pivot classes) | ~10 min |

Runtimes are for a 2-core machine.

## Use of AI

This work was produced in an extended session with the AI system Claude (Anthropic). Claude selected the problem, found the theorem and its proof, wrote the Lean formalization and the scripts, and drafted the paper. See the "Use of AI" section of the paper for the author's own role.

## Citation and license

Archived on Zenodo: [doi:10.5281/zenodo.24553328](https://doi.org/10.5281/zenodo.24553328). Citation metadata is in `CITATION.cff`. Code (Lean and Python) is under the MIT License (`LICENSE`); the paper (`paper/`) is under CC BY 4.0 (`paper/LICENSE`).
