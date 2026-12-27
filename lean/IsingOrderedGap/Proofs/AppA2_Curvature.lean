-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.AppA2_OrderPropA14

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators ENNReal

namespace IsingOrderedGap

namespace AppA2OrderPropA14


/-- A symmetric upper bound on a function implies a nonpositive second
derivative at the center. Only differentiability of its slope at zero is used. -/
private lemma curvature_of_symmetric_bound (f g : ℝ → ℝ) {d : ℝ}
    (hfg : ∀ s, HasDerivAt f (g s) s) (hg : HasDerivAt g d 0)
    (hm : ∀ s, f s + f (-s) ≤ f 0 + f 0) : d ≤ 0 := by
  by_contra! hd
  have hboth : HasDerivAt (fun s => g s - g (-s)) (d - d * -1) 0 := by
    have hgn : HasDerivAt g d (-(0 : ℝ)) := by simpa using hg
    exact hg.sub (hgn.comp 0 (hasDerivAt_id' (0 : ℝ)).neg)
  have he := (hasDerivAt_iff_tendsto_slope_zero.mp hboth).eventually
    (lt_mem_nhds (show 0 < d - d * -1 by linarith))
  rw [eventually_nhdsWithin_iff] at he
  obtain ⟨ε, hε, hloc⟩ := Metric.eventually_nhds_iff.mp he
  have hder (s : ℝ) : HasDerivAt (fun t => f t + f (-t)) (g s - g (-s)) s := by
    simpa only [Function.comp_def, mul_neg, mul_one, sub_eq_add_neg] using!
      (hfg s).add ((hfg (-s)).comp s (hasDerivAt_id' s).neg)
  obtain ⟨s, hs, heq⟩ := exists_hasDerivAt_eq_slope (fun t => f t + f (-t))
    (fun t => g t - g (-t)) hε (fun t _ => (hder t).continuousAt.continuousWithinAt)
    (fun t _ => hder t)
  have hh := hloc (y := s) (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2)
    (show s ∈ ({0} : Set ℝ)ᶜ from hs.1.ne')
  change (0 : ℝ) < s⁻¹ • ((g (0 + s) - g (-(0 + s))) - (g 0 - g (-0))) at hh
  rw [zero_add, neg_zero, sub_self, sub_zero, smul_eq_mul, heq, neg_zero, sub_zero] at hh
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hs.1.le)
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm ε)) hε.le))) hh

/-- Apply Ding–Song–Sun to opposite boundaries in a common signed field sφ.
Differentiating the resulting symmetric bound controls the third cumulant. -/
lemma spin_square_cumulant_nonpos {V : Type} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (hsym : ∀ u v, J u v = J v u) (hdiag : ∀ u, J u u = 0)
    (hnn : ∀ u v, 0 ≤ J u v) (b : V → ℝ) (hb : ∀ u, 0 ≤ b u) (a : V) (φ : V → ℝ) :
    let X : (V → Bool) → ℝ := fun σ => spin (σ a)
    let L := linearSpin φ
    gibbsCov J b X (fun σ => L σ * L σ) ≤
      2 * gibbsCov J b X L * gibbsMean J b L := by
  intro X L
  let B (s : ℝ) (v : V) := b v + s * φ v
  let f (s : ℝ) := gibbsMean J (B s) X
  let g (s : ℝ) := gibbsCov J (B s) X L
  have hB : B 0 = b := by funext v; simp [B]
  have hfg (s : ℝ) : HasDerivAt f (g s) s :=
    hasDerivAt_gibbsMean_add_field J b φ X s
  have hm (s : ℝ) : f s + f (-s) ≤ f 0 + f 0 := by
    have h := dingSongSunComparison V J hsym hdiag hnn (fun v => s * φ v) b hb a
    have he : (fun v => s * φ v - b v) = fun v => -B (-s) v := by
      funext v; dsimp [B]; ring
    have he' : (fun v => s * φ v + b v) = B s := funext fun v => add_comm _ _
    rw [he, he', spinMean_neg, spinMean_neg, sub_neg_eq_add, sub_neg_eq_add] at h
    unfold f
    rw [hB]
    exact h
  have hcov := (hasDerivAt_gibbsMean_add_field J b φ (fun σ => X σ * L σ) 0).sub
    ((hfg 0).mul (hasDerivAt_gibbsMean_add_field J b φ L 0))
  have hle := curvature_of_symmetric_bound f g hfg hcov hm
  change gibbsCov J (B 0) (fun σ => X σ * L σ) L -
    (g 0 * gibbsMean J (B 0) L + f 0 * gibbsCov J (B 0) L L) ≤ 0 at hle
  unfold g f at hle
  rw [hB] at hle
  unfold gibbsCov at hle ⊢
  simp only [mul_assoc] at hle ⊢
  linarith only [hle]

end AppA2OrderPropA14

end IsingOrderedGap
