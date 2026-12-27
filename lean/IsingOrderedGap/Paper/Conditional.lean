-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Defs.Core
public import IsingOrderedGap.Defs.Inputs
public import IsingOrderedGap.Proofs.AppA_ComponentUniqueness
public import IsingOrderedGap.Proofs.AppA2_Cut
public import IsingOrderedGap.Proofs.AppA2_PropA12
public import IsingOrderedGap.Proofs.Sec3_PureLimit
public import IsingOrderedGap.Proofs.AppB_TiltFinish
public import IsingOrderedGap.Proofs.AppB_B10Estimates
public import IsingOrderedGap.Proofs.LowTempInfrared

/-!
# Stage 1 Main Theorem Statements for version 3

Theorem numbers match public version 3 (`3d_ising_ordered_phase_mass_gap_v3.pdf`,
Zenodo `10.5281/zenodo.25626609`):
- **Theorem 1.1 (`thm:limit`)**: `theorem_1_1_ordered_scaling_limit_conditional`
- **Theorem 1.2 (`thm:lattice`)**: `theorem_1_2_pure_phase_lattice_conditional`
- **Theorem 3.1 (`pure:limit`)**: `theorem_3_1_pure_phase_limit_conditional`
- **Corollary 3.3 (`pure:numbers`)**: `corollary_3_3_susceptibility_and_corr_length_conditional`
- **Corollary 3.4 (`pure:good-all`)**: `corollary_3_4_all_temps_good_conditional`
- **Theorem A.8 (`order:main`)**: `theorem_A_8_order_at_corr_scale_conditional`
- **Theorem B.8 (`tilt:gap`)**: `theorem_B_8_gap_at_good_temps_conditional`
- **Theorem B.9 (`tilt:many`)**: `theorem_B_9_many_patches_conditional`
- **Corollary B.13 (`tilt:dense`)**: `corollary_B_13_dense_good_temps_conditional`

**Discharged steps (proved locally in the library, no longer assumed):**
- The four-tube joining estimate for A.1 and A.2 under the two mass floors.
  `Proofs/AppA_B4Solution.lean` uses a common regular band, two endpoint changes,
  and a bound on repeated tube hits with both source factors retained.
- Proposition A.12 (`OrderBlockEstimate`), discharged in `Proofs/AppA2_PropA12.lean`;
- Critical spin normalization comparison `b_r ≍ A_r^{-1/2}`, discharged in `Proofs/SpinNormAsymp.lean`;
- Full-range inverse-distance decay `T_β(0, y) ≤ C r A_r / |y|` from a single-scale bound,
  derived in `Proofs/LowTempInvDist.lean`. The single-scale bound itself is proved in
  `Proofs/LowTempInfrared.lean` using LowTemp Lemma 3.1 and the local pair bound.
- Lemma A.4 arbitrary-exterior reflection Harnack comparison (`Therm` Lemma 8.4 / Lemmas A.3–A.4)
  from the folding estimate in `LowTemp` v4, lines 2008–2037 (`HuangFoldAverage`) and `Huang` eq. `(2.8)`
  (`HuangTwoVisit`), discharged in `Proofs/AppA_A4Harnack.lean`;
- Lemma A.5 quadratic band-loss trace & operator-norm transfer (`(J1)` + `Tr((B G_F)²) ≤ C |I|` +
  block Cauchy–Schwarz / Schur bound) from `Ordered` Appendix C / `Huang` Lemma 12.1
  (`OrderedExpQuadMoment`), discharged in `Proofs/AppA_A5LossMoment.lean`;
- Lemma A.6 ghost-weighted two-copy bounds, discharged in `Proofs/AppA_A6GhostBounds.lean`;
- Lemma A.7 `Q_{3r}(z)` marginal density `D`, discharged in `Proofs/AppA_A7Density.lean`;
- Proposition A.14 boundary-cluster separator at the scales used in the proof, derived in
  `Proofs/AppA_B6Separator.lean` from the two-current cluster law and local band estimates.
- Collapsed-boundary estimates for Appendix B, derived in `Proofs/AppB_B3Collapsed.lean`.
- Lemma B.4 simultaneous cube visits in a common admissible box. The
  derivation in `AppB_B10Estimates` applies the one-band clock, the joint
  moment bounds and the viewer estimates to the actual two-current law.
- Proposition B.6 component-dependent Cauchy–Schwarz + spin-flip step (`paper.tex:1114–1115`),
  discharged in `Proofs/AppB_HuangCS.lean`;
- Appendix B.3 uses Therm (2.2) and Ordered Proposition 2.7 on homogeneous
  lattice boxes, plus the far-ray estimate in LowTemp Lemma 3.5. The proof
  interpolates the exterior field to handle the patch terminal.

**Conditional hypotheses.**
The intermediate magnetization subpower estimate is derived in first-excess units
from the Ordered exponent in the infrared versions below. LowTemp uses equal couplings in each fold, as in Ordered v5, source l. 1014. See `Stage1InfraredInputs` for
the version with the original axial susceptibility bound.
`AppAPriorPaperCitations` supplies folding and two-visit bounds
(`HuangFoldAverage`, `HuangTwoVisit`), positive prediction and visit moments, the generic finite-graph
two-copy quadratic exponential bound (`OrderedExpQuadMoment`, `Ordered` Appendix C / `Huang` Lemma 12.1),
and the heated spin-average and operator product estimates.
`AppB2PriorInputs` supplies Huang's Bhattacharyya overlap inequality `(9.2)`, the
excursion, potential and one-band clock bounds from Ordered, and the
conditional restoration estimate in the proof of LowTemp Lemma 3.20.
As in Section 2.1, the tolerance must be sufficiently small for the cited
bounds. Ordered uses δ / 8 in its own normalization.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ComplexConjugate InnerProductSpace BigOperators

namespace IsingOrderedGap

/-! ### Main Stage-1 Headlines (Sections 1 & 3) -/

/-- **Theorem 1.1 (`thm:limit`, public v3).** As `β ↓ β_c`, the rescaled spin fields `X_R` in the
plus states `⟨·⟩^+_β` converge in law on `TemperedField` (`𝓢'(ℝ³)` with the pointwise/weak*
topology) and in all joint moments of Schwartz test functions to a Euclidean-invariant,
reflection-positive random field `X` whose Osterwalder–Schrader Hilbert space and Euclidean
time-evolution semigroup (`HasNontrivialMassGap`, in the limiting Hilbert space) have a unique
vacuum, non-vacuum states, a mass gap in `(0, ∞)`, and a strictly positive mean `M > 0`.
The Poincaré representation and asymptotic completeness in Theorem 1.3
are outside the scope of these statements.

This deduction uses the explicit hypotheses above and the block estimate for the critical spin/energy dimensions `Δ ∈ (1/2, 3/4)`,
`E ∈ (1, 2.71)`, and small tolerance `δ > 0`. -/
theorem theorem_1_1_ordered_scaling_limit_conditional {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hA : AppAFull.AppAPriorPaperCitations Δ E δ)
    (hB : AppBFull.AppB2PriorInputs δ) :
    ∃ (X : ProbabilityMeasure TemperedField) (M : ℝ),
      IsOrderedScalingLimit X M := by
  have hA1 := theorem_A_1_join_one h hA
  have hA2 := theorem_A_2_join_two h hA
  have hOrder := AppA2OrderPropA14.theorem_A_8_of_block h hA
    (AppA2OrderPropA14.prop_A_12_order_block h hA1 hA2)
  have hGap := theorem_B_8_of_A8_A2 h hOrder hA2 hA.huang_thm_4_6_pos_pred hA.huang_eq_2_4_2_7_visits
    (AppBFull.capacityInputs_of_band_estimates h hA.ordered_lem_5_2_iv_exp_quad hB)
  exact Sec3PureLimit.theorem_1_1_of_A8_B8 h hOrder hGap

/-- **Theorem 1.2 (`thm:lattice`, public v3).** For `β ↓ β_c` with `R = R(β)`,
`b_R m(β) → M`, `(b_R² / R³) χ(β) → χ̂ > 0`, `c R ≤ ξ(β) ≤ C R`, and for all `β > β_c` close to
`β_c` and all `x ≠ y`, `0 ≤ T_β(x, y) ≤ C A_{min(|x - y|, R)} exp (-c |x - y| / R)`.
In particular, `t ↦ m(β_c + t)` and `t ↦ χ(β_c + t)` are regularly varying at `t = 0⁺` with
indices `Δ / (3 - E)` and `-(3 - 2 Δ) / (3 - E)`.

This deduction uses the explicit hypotheses above and the block estimate for `Δ ∈ (1/2, 3/4)`, `E ∈ (1, 2.71)`, and small `δ > 0`,
with `M` equal to the positive mean of the scaling-limit field `X` of Theorem 1.1. -/
theorem theorem_1_2_pure_phase_lattice_conditional {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hA : AppAFull.AppAPriorPaperCitations Δ E δ)
    (hB : AppBFull.AppB2PriorInputs δ) :
    ∃ (X : ProbabilityMeasure TemperedField) (M : ℝ),
      IsOrderedScalingLimit X M ∧ PurePhaseLatticeBounds Δ E M := by
  have hA1 := theorem_A_1_join_one h hA
  have hA2 := theorem_A_2_join_two h hA
  have hOrder := AppA2OrderPropA14.theorem_A_8_of_block h hA
    (AppA2OrderPropA14.prop_A_12_order_block h hA1 hA2)
  have hGap := theorem_B_8_of_A8_A2 h hOrder hA2 hA.huang_thm_4_6_pos_pred hA.huang_eq_2_4_2_7_visits
    (AppBFull.capacityInputs_of_band_estimates h hA.ordered_lem_5_2_iv_exp_quad hB)
  exact Sec3PureLimit.theorem_1_2_of_A8_B8 h hOrder hGap

/-- **Theorem 3.1 (`pure:limit`, public v3).** Pure-phase scaling limit, positive mean limit
`m(β) b_{R(β)} → M > 0`, regular variation of `m(β_c + t)` with index `Δ / (3 - E)`, and uniform
piecewise pair-covariance decay eq. `(3.1)`.

This deduction uses the explicit hypotheses above and the block estimate for `Δ ∈ (1/2, 3/4)`, `E ∈ (1, 2.71)`, and small `δ > 0`. -/
theorem theorem_3_1_pure_phase_limit_conditional {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hA : AppAFull.AppAPriorPaperCitations Δ E δ)
    (hB : AppBFull.AppB2PriorInputs δ) :
    ∃ (X : ProbabilityMeasure TemperedField) (M c C : ℝ),
      0 < c ∧ 0 < C ∧
      IsOrderedScalingLimit X M ∧
      Tendsto (fun β : ℝ => spontMag β * spinNorm (lengthScale β : ℝ))
        (𝓝[>] criticalCoupling) (𝓝 M) ∧
      IsRegularlyVaryingAtZero (fun t : ℝ => spontMag (criticalCoupling + t)) (Δ / (3 - E)) ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, ∀ x y : Site,
        0 ≤ truncPair β x y ∧
        (supDist x y ≤ lengthScale β →
          truncPair β x y ≤ C * criticalA (max (supDist x y) 1)) ∧
        (lengthScale β ≤ supDist x y →
          truncPair β x y ≤
            C * criticalA (lengthScale β) *
              Real.exp (-(c * (supDist x y : ℝ) / (lengthScale β : ℝ)))) := by
  have hA1 := theorem_A_1_join_one h hA
  have hA2 := theorem_A_2_join_two h hA
  have hOrder := AppA2OrderPropA14.theorem_A_8_of_block h hA
    (AppA2OrderPropA14.prop_A_12_order_block h hA1 hA2)
  have hGap := theorem_B_8_of_A8_A2 h hOrder hA2 hA.huang_thm_4_6_pos_pred hA.huang_eq_2_4_2_7_visits
    (AppBFull.capacityInputs_of_band_estimates h hA.ordered_lem_5_2_iv_exp_quad hB)
  exact Sec3PureLimit.theorem_3_1_of_A8_B8 h hOrder hGap

/-- **Corollary 3.3 (`pure:numbers`, public v3).** Pure-phase susceptibility convergence
`(b_R² / R³) χ(β) → χ̂ ∈ (0, ∞)`, correlation length convergence & comparability
`c R(β) ≤ ξ(β) ≤ C R(β)`, and regular variation of `χ(β_c + t)` at `t = 0⁺` with index
`-(3 - 2 Δ) / (3 - E)`.

This deduction uses the explicit hypotheses above and the block estimate. -/
theorem corollary_3_3_susceptibility_and_corr_length_conditional {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hA : AppAFull.AppAPriorPaperCitations Δ E δ)
    (hB : AppBFull.AppB2PriorInputs δ) :
    ∃ chiHat c C : ℝ, 0 < chiHat ∧ 0 < c ∧ 0 < C ∧
      (∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, Summable fun x : Site => truncPair β 0 x) ∧
      Tendsto (fun β : ℝ =>
          spinNorm (lengthScale β : ℝ) ^ 2 / (lengthScale β : ℝ) ^ 3 * pureChi β)
        (𝓝[>] criticalCoupling) (𝓝 chiHat) ∧
      (∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        Tendsto (fun k : ℕ => -Real.log (truncPair β 0 (axisPoint k)) / (k : ℝ))
          atTop (𝓝 (pureCorrLengthInv β)) ∧
        0 < pureCorrLengthInv β ∧
        c * (lengthScale β : ℝ) ≤ 1 / pureCorrLengthInv β ∧
        1 / pureCorrLengthInv β ≤ C * (lengthScale β : ℝ)) ∧
      IsRegularlyVaryingAtZero (fun t : ℝ => pureChi (criticalCoupling + t))
        (-(3 - 2 * Δ) / (3 - E)) := by
  have hA1 := theorem_A_1_join_one h hA
  have hA2 := theorem_A_2_join_two h hA
  have hOrder := AppA2OrderPropA14.theorem_A_8_of_block h hA
    (AppA2OrderPropA14.prop_A_12_order_block h hA1 hA2)
  have hGap := theorem_B_8_of_A8_A2 h hOrder hA2 hA.huang_thm_4_6_pos_pred hA.huang_eq_2_4_2_7_visits
    (AppBFull.capacityInputs_of_band_estimates h hA.ordered_lem_5_2_iv_exp_quad hB)
  exact Sec3PureLimit.corollary_3_3_of_A8_B8 h hOrder hGap

/-- **Corollary 3.4 (`pure:good-all`, public v3).** For every `η > 0` there exists `δ' ∈ (0, 1)`
such that `m(β_c + t) ≤ (1 + η) m(β_c + (1 - δ') t)` for all sufficiently small `t > 0`. In
particular, all near-critical temperatures `β > β_c` are good (`IsGoodTemp δ' β`), and the
many-patch exponential tilt and deviation bounds of Theorem B.9 (`tilt:many`) hold without the good-temperature restriction
for all `β > β_c` close to `β_c`.

This deduction uses the explicit hypotheses above and the block estimate. -/
theorem corollary_3_4_all_temps_good_conditional {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hA : AppAFull.AppAPriorPaperCitations Δ E δ)
    (hB : AppBFull.AppB2PriorInputs δ) :
    (∀ η : ℝ, 0 < η → ∃ δ' : ℝ, 0 < δ' ∧ δ' < 1 ∧
      ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ),
        spontMag (criticalCoupling + t) ≤
          (1 + η) * spontMag (criticalCoupling + (1 - δ') * t)) ∧
    (∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ 1 / 2 ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, IsGoodTemp δ' β) ∧
    (∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧
      ∀ (a C₃ C₄ : ℝ), 1 ≤ a → a < 2 → 1 ≤ C₃ → 1 ≤ C₄ →
        ∃ c u₀ : ℝ, 0 < c ∧ 0 < u₀ ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            let r := ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊
            let u := u₀ * (criticalA r) ^ (-(1 / 2 : ℝ))
            ∀ (n : ℕ) (z : Fin n → Site) (π : Fin n → Site → ℝ),
              IsGrowthPatchFamily β r a C₃ C₄ z π →
              (plusState β : Measure (Site → Bool)).real
                {σ : Site → Bool | patchSpinSum r z π σ ≤ (1 / 2 : ℝ) * (n : ℝ) * spontMag β} ≤
                Real.exp (-(c * (n : ℝ))) ∧
              (∫ σ : Site → Bool, Real.exp (-(u * patchSpinSum r z π σ))
                ∂(plusState β : Measure (Site → Bool))) ≤ Real.exp (-(c * (n : ℝ)))) := by
  have hA1 := theorem_A_1_join_one h hA
  have hA2 := theorem_A_2_join_two h hA
  have hOrder := AppA2OrderPropA14.theorem_A_8_of_block h hA
    (AppA2OrderPropA14.prop_A_12_order_block h hA1 hA2)
  have hGap := theorem_B_8_of_A8_A2 h hOrder hA2 hA.huang_thm_4_6_pos_pred hA.huang_eq_2_4_2_7_visits
    (AppBFull.capacityInputs_of_band_estimates h hA.ordered_lem_5_2_iv_exp_quad hB)
  exact Sec3PureLimit.corollary_3_4_of_A8_B8_B9 h hOrder hGap
    (theorem_B_9_of_A8_A2 h hOrder hA2 hA.huang_thm_4_6_pos_pred hA.huang_eq_2_4_2_7_visits
      (AppBFull.capacityInputs_of_band_estimates h hA.ordered_lem_5_2_iv_exp_quad hB))

/-! ### Key Stage-1 Structural Milestones (Appendices A & B) -/

/-- **Theorem A.8 (`order:main`, public v3).** Magnetization at the correlation scale:
`c A_{N(β, δ)} ≤ m(β)² ≤ C A_{N(β, δ)}` for all `β > β_c` close to `β_c`.

This deduction uses the explicit hypotheses above and the block estimate. -/
theorem theorem_A_8_order_at_corr_scale_conditional {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hA : AppAFull.AppAPriorPaperCitations Δ E δ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        c * criticalA (firstExcessScale β δ) ≤ spontMag β ^ 2 ∧
        spontMag β ^ 2 ≤ C * criticalA (firstExcessScale β δ) := by
  exact AppA2OrderPropA14.theorem_A_8_of_block h hA
    (AppA2OrderPropA14.prop_A_12_order_block h (theorem_A_1_join_one h hA) (theorem_A_2_join_two h hA))

/-- **Theorem B.8 (`tilt:gap`, public v3).** Exponential decay of `T_β(0, x)` at every good
temperature `β` close to `β_c` (`m(β) ≤ (3/2) m(β - δ' (β - β_c))`), with fixed capacity cutoff
constant `c₁ ∈ (0, 1]` independent of `δ'`.

This deduction uses the explicit hypotheses above and the block estimate. -/
theorem theorem_B_8_gap_at_good_temps_conditional {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hA : AppAFull.AppAPriorPaperCitations Δ E δ)
    (hB : AppBFull.AppB2PriorInputs δ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧
      ∀ (δ' : ℝ), 0 < δ' → δ' ≤ 1 / 2 →
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            IsGoodTemp δ' β →
            ∀ x : Site, ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊ ≤ supNorm x →
              0 ≤ truncPair β 0 x ∧
              truncPair β 0 x ≤
                C * criticalA (firstExcessScale β δ) *
                  Real.exp (-(c * (supNorm x : ℝ) / (firstExcessScale β δ : ℝ))) := by
  have hA1 := theorem_A_1_join_one h hA
  have hA2 := theorem_A_2_join_two h hA
  have hOrder := AppA2OrderPropA14.theorem_A_8_of_block h hA
    (AppA2OrderPropA14.prop_A_12_order_block h hA1 hA2)
  exact theorem_B_8_of_A8_A2 h hOrder hA2 hA.huang_thm_4_6_pos_pred hA.huang_eq_2_4_2_7_visits
    (AppBFull.capacityInputs_of_band_estimates h hA.ordered_lem_5_2_iv_exp_quad hB)

/-- **Theorem B.9 (`tilt:many`, public v3).** Many-patch exponential deviation and tilt bounds:
for the fixed capacity scale `r = ⌊c₁ N(β, δ)⌋₊`, every `δ' ∈ (0, 1/2]`, `a ∈ [1, 2)`,
`C₃, C₄ ≥ 1`, and all near-critical `β > β_c` with `m(β) ≤ (11/10) m(β - δ' (β - β_c))`,
every growth-bounded family of `n` patches `(z_i, π_i)` satisfies
`ℙ^+_β(∑_i σ(π_i) ≤ (1/2) n m(β)) ≤ exp(-c n)` and `⟨exp(-u X)⟩^+_β ≤ exp(-c n)`
with `u = u₀ A_r^{-1/2}`.

This deduction uses the explicit hypotheses above and the block estimate. -/
theorem theorem_B_9_many_patches_conditional {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hA : AppAFull.AppAPriorPaperCitations Δ E δ)
    (hB : AppBFull.AppB2PriorInputs δ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧
      ∀ (δ' a C₃ C₄ : ℝ), 0 < δ' → δ' ≤ 1 / 2 → 1 ≤ a → a < 2 → 1 ≤ C₃ → 1 ≤ C₄ →
        ∃ c u₀ : ℝ, 0 < c ∧ 0 < u₀ ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            spontMag β ≤ (11 / 10 : ℝ) * spontMag (β - δ' * (β - criticalCoupling)) →
            let r := ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊
            let u := u₀ * (criticalA r) ^ (-(1 / 2 : ℝ))
            ∀ (n : ℕ) (z : Fin n → Site) (π : Fin n → Site → ℝ),
              IsGrowthPatchFamily β r a C₃ C₄ z π →
              (plusState β : Measure (Site → Bool)).real
                {σ : Site → Bool | patchSpinSum r z π σ ≤ (1 / 2 : ℝ) * (n : ℝ) * spontMag β} ≤
                Real.exp (-(c * (n : ℝ))) ∧
              (∫ σ : Site → Bool, Real.exp (-(u * patchSpinSum r z π σ))
                ∂(plusState β : Measure (Site → Bool))) ≤ Real.exp (-(c * (n : ℝ))) := by
  have hA1 := theorem_A_1_join_one h hA
  have hA2 := theorem_A_2_join_two h hA
  have hOrder := AppA2OrderPropA14.theorem_A_8_of_block h hA
    (AppA2OrderPropA14.prop_A_12_order_block h hA1 hA2)
  exact theorem_B_9_of_A8_A2 h hOrder hA2 hA.huang_thm_4_6_pos_pred hA.huang_eq_2_4_2_7_visits
    (AppBFull.capacityInputs_of_band_estimates h hA.ordered_lem_5_2_iv_exp_quad hB)

/-- **Corollary B.13 (`tilt:dense`, public v3).** Density of good temperatures on logarithmic
scales: for every `ε ∈ (0, 1]` there is `δ' ∈ (0, 1/2]` such that every interval
`[t₀, (1 + ε) t₀]` with `t₀ > 0` small contains `t` with `β_c + t` good (`IsGoodTemp δ'`).

This deduction uses the explicit hypotheses above and the block estimate, `0 < ε ≤ 1`. -/
theorem corollary_B_13_dense_good_temps_conditional {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hA : AppAFull.AppAPriorPaperCitations Δ E δ)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ 1 / 2 ∧
      ∀ᶠ (t₀ : ℝ) in 𝓝[>] (0 : ℝ),
        ∃ t ∈ Icc t₀ ((1 + ε) * t₀), IsGoodTemp δ' (criticalCoupling + t) := by
  have hOrder := AppA2OrderPropA14.theorem_A_8_of_block h hA
    (AppA2OrderPropA14.prop_A_12_order_block h (theorem_A_1_join_one h hA) (theorem_A_2_join_two h hA))
  exact Sec3Assembly.cor_B_13_of_thm_A_8 h hOrder ε hε0 hε1

/-- Version 3, Theorem 1.1 with the axial term of the two-scale infrared estimate. -/
theorem ordered_limit_of_infrared {Δ E δ : ℝ}
    (h : Stage1InfraredInputs Δ E δ)
    (hA : AppAFull.AppAPriorPaperCitations Δ E δ)
    (hB : AppBFull.AppB2PriorInputs δ) :
    ∃ (X : ProbabilityMeasure TemperedField) (M : ℝ), IsOrderedScalingLimit X M :=
  theorem_1_1_ordered_scaling_limit_conditional h.toStage1 hA hB

/-- Version 3, Theorem 1.2 for the same limit, under the same hypotheses. -/
theorem pure_lattice_of_infrared {Δ E δ : ℝ}
    (h : Stage1InfraredInputs Δ E δ)
    (hA : AppAFull.AppAPriorPaperCitations Δ E δ)
    (hB : AppBFull.AppB2PriorInputs δ) :
    ∃ (X : ProbabilityMeasure TemperedField) (M : ℝ),
      IsOrderedScalingLimit X M ∧ PurePhaseLatticeBounds Δ E M :=
  theorem_1_2_pure_phase_lattice_conditional h.toStage1 hA hB

end IsingOrderedGap
