<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers, Lean 4 and nanoda. Statements compared with Comparator.**

The two Lean statements for Theorems 1.1 and 1.2 use cited inputs. Theorem 1.1 covers the Osterwalder–Schrader formulation. Theorem 1.3 is not proved here.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | The kernel checked both conditional proofs. | Passed |
| nanoda | An independent kernel checked the exported proofs. | Passed |
| Comparator | Both proved theorems match the stated Lean declarations in `Challenge.lean`. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_3d-ising-ordered-phase-mass-gap/
<!-- LIVE-LINKS-END -->

# Ordered 3D Ising Magnets Become a Gapped Quantum Field Theory Made Only of Particles

Theorem numbers as in version 3 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_3d-ising-ordered-phase-mass-gap).

**Theorems 1.1 and 1.2 are conditional deductions. Theorem 1.3 is not proved in this package.** The proof treats the vacuum and mass gap in the Osterwalder–Schrader Hilbert space of the limiting field. It does not construct a Poincaré representation or prove asymptotic completeness.

| Result | Conclusion in Lean |
|---|---|
| Theorem 1.1, `ordered_limit` | As β decreases to the critical coupling βc, the rescaled field converges in law on real tempered distributions with the weak-* topology and in all joint moments of Schwartz smears. Its limit is Euclidean invariant and reflection positive, with positive mean. The limiting time semigroup has a unique vacuum, non-vacuum states and a positive finite gap. The minus phase gives the negative field in law. |
| Theorem 1.2, `pure_lattice` | For the same limit and mean M, b_R m(β) tends to M and (b_R²/R³) χ(β) tends to a positive finite constant. The axial correlation length is comparable to R. For β close to βc from above and distinct sites, both phases satisfy the exponential bound on truncated pairs. Magnetization and susceptibility are regularly varying with the stated indices. |
| Theorem 1.3 | Not proved here. This includes the rare-event and mixed-tile estimates, relativistic reconstruction, scattering, the spectral conclusions and locality. |

Here R is the largest positive integer r with (β − βc) W(r) ≤ 1, where W(r) is r³ times the critical bond prediction norm. The factor b_R is R³ divided by the critical standard deviation of the spin sum weighted by exp(−‖x/R‖²). The susceptibility χ is the sum of truncated pairs from the origin. The indices at zero of magnetization and susceptibility as functions of β − βc are Δ/(3 − E) and −(3 − 2Δ)/(3 − E), respectively.

## Assumptions of both theorems

Both [statements](IsingOrderedGap/Statements.lean) take three groups of hypotheses. There are no additional axiom declarations in the proofs. The earlier results below are inputs to the deductions.

(a) `Stage1InfraredInputs` supplies the ranges 1/2 < Δ < 3/4 and 1 < E < 2.71 and the critical normalizations, infinite-volume states and near-critical estimates, the magnetization exponent lower bound and the upper bound m² ≤ C A_N, the axial infrared and Laplace bounds, the scaling and field comparisons from Part Eight, the finite random-current identities, lattice screening and the far-ray estimate.

(b) `AppAFull.LatticeInputs` supplies local folding at a common positive coupling (LowTemp v4, lines 2008–2037, and Ordered v5, source §A.3, l. 1014), visit and prediction bounds, a quadratic exponential moment bound, the heated prediction estimate with heated bond norms, a smooth bond-spin covariance lower bound and the zero-field Wick pairing bound. Lean converts the prediction scales and proves the second-norm estimate for those averages.

(c) `AppB2PriorInputs` supplies the overlap, excursion, potential, restoration and clock estimates. For the fixed small tolerance δ > 0 in Section 2.1, N is the first positive radius r at which a pair exceeds its critical value by at least δ times the critical cube average A_r. The comparison with Ordered uses δ/8.

The screening hypothesis is Therm Lemma 2.3 (2.2) in the heated range of Ordered Proposition 2.7. The box has one coupling β′ with βc < β′ ≤ β. For the fixed enlargement factor L and inner radius b ≥ b₀, twice the enlarged radius satisfies 2Lb ≤ c⋆ N. The increasing linear test and the field are supported outside the enlarged cube. Lean derives the estimate for the auxiliary spin by interpolating the field. Neither theorem assumes a transfer semigroup for the lattice rows. Corollary 3.2 is outside this package.

See the [proof guide](WHAT_TO_READ.md) for the precise inputs, their sources and the changes of scale, and [IsingOrderedGap.lean](IsingOrderedGap.lean) for the two proofs.

## How to verify

With Elan installed, run the following from this directory. The toolchain file selects Lean 4.35.0 and the manifest pins Mathlib. Comparator needs Bubblewrap and the bundled nanoda executable on the command search path.

```sh
lake build
lake env lean PrintAxioms.lean
PATH="$(lean --print-prefix)/bin:$PATH" lake comparator
```

The build should finish successfully. The two axiom listings should contain only Lean's standard axioms. Comparator checks both results against [Challenge.lean](Challenge.lean), where the proof bodies are intentionally left open for comparison. The solution does not import that file. The checks concern the Lean deductions. Readers must compare the hypotheses and conclusions with the sources.

Copyright (C) Dave Goel 2026–now. All rights reserved for new Lean work and documentation.

Earlier Apache-2.0 grants are preserved. See [LICENSE](../LICENSE) and [NOTICE](../NOTICE) for the affected files.
