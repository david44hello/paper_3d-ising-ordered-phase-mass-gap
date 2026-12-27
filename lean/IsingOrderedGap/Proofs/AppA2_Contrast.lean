-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.AppA2_Curvature
public import IsingOrderedGap.Proofs.AppA2_ChiTools

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators ENNReal

namespace IsingOrderedGap

namespace AppA2OrderPropA14


private lemma plusBox_tendsto_cont {β : ℝ}
    (hplus : Tendsto (fun n : ℕ => plusBoxLaw β (cube n) 0) atTop (𝓝 (plusState β)))
    {F : (Site → Bool) → ℝ} (hF : Continuous F) :
    Tendsto (fun n => plusBoxExpect β (cube n) F) atTop (𝓝 (plusExpect β F)) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  have ht := tendsto_integral_of_bounded (F := F) hplus hF
    (fun σ => (Real.norm_eq_abs (F σ)).symm.trans_le (hC σ (Set.mem_univ σ)))
  simp_rw [integral_plusBoxLaw_eq] at ht
  exact ht

/-- A three-site contrast has zero mean in the limiting plus state. The
third-cumulant inequality then becomes a sign for a single covariance. -/
lemma plus_contrast_nonpos {β : ℝ} (hβ : 0 ≤ β)
    (hplus : Tendsto (fun n : ℕ => plusBoxLaw β (cube n) 0) atTop (𝓝 (plusState β)))
    (htrans : ∀ z : Site,
      (plusState β : Measure (Site → Bool)).map (fun σ y => σ (y + z)) =
        (plusState β : Measure (Site → Bool)))
    (a x y z : Site) (t : ℝ) :
    let X := fun σ : Site → Bool => spin (σ a)
    let L := fun σ : Site → Bool => t * spin (σ x) - (t + 1) * spin (σ y) + spin (σ z)
    plusExpect β (fun σ => X σ * (L σ * L σ)) - spontMag β * plusExpect β (fun σ => L σ * L σ) ≤ 0 := by
  intro X L
  have hcX : Continuous X := continuous_spin_at a
  have hcL : Continuous L :=
    ((continuous_const.mul (continuous_spin_at x)).sub
      (continuous_const.mul (continuous_spin_at y))).add (continuous_spin_at z)
  have hL : plusExpect β L = 0 := by
    let μ := (plusState β : Measure (Site → Bool))
    have hspin (w : Site) : Integrable (fun σ => spin (σ w)) μ :=
      Integrable.of_bound (continuous_spin_at w).aestronglyMeasurable 1
        (Eventually.of_forall fun σ => by rw [Real.norm_eq_abs, abs_spin_eq_one])
    have hm (w : Site) : (∫ σ, spin (σ w) ∂μ) = spontMag β :=
      plusExpect_spin_eq_spontMag htrans w
    have h1 := (hspin x).const_mul t
    have h2 := (hspin y).const_mul (t + 1)
    unfold plusExpect L
    have hadd := integral_add (h1.sub h2) (hspin z)
    simp only [Pi.sub_apply] at hadd
    refine hadd.trans ?_
    rw [integral_sub h1 h2, integral_const_mul, integral_const_mul, hm x, hm y, hm z]
    ring
  have hX := plusBox_tendsto_cont hplus hcX
  rw [show plusExpect β X = spontMag β from plusExpect_spin_eq_spontMag htrans a] at hX
  have htL := plusBox_tendsto_cont hplus hcL
  rw [hL] at htL
  have ht1 := (plusBox_tendsto_cont hplus (hcX.mul (hcL.mul hcL))).sub
    (hX.mul (plusBox_tendsto_cont hplus (hcL.mul hcL)))
  have ht2 := (((plusBox_tendsto_cont hplus (hcX.mul hcL)).sub
    (hX.mul htL)).const_mul 2).mul htL
  rw [mul_zero] at ht2
  refine le_of_tendsto_of_tendsto ht1 ht2 ?_
  filter_upwards [eventually_ge_atTop (supNorm a), eventually_ge_atTop (supNorm x),
    eventually_ge_atTop (supNorm y), eventually_ge_atTop (supNorm z)] with n ha hx hy hz
  let Λ := cube n
  have hm (q : Site) (hq : supNorm q ≤ n) : q ∈ Λ := by
    rw [show Λ = closedCube 0 n from by unfold Λ cube closedCube; simp]
    exact (mem_closedCube_iff_supDist 0 q n).mpr (by simpa [supDist] using hq)
  let va : Λ := ⟨a, hm a ha⟩
  let vx : Λ := ⟨x, hm x hx⟩
  let vy : Λ := ⟨y, hm y hy⟩
  let vz : Λ := ⟨z, hm z hz⟩
  let J (u v : Λ) := coupling β u.1 v.1
  let b (v : Λ) := boundaryField β Λ (fun _ => 1) v.1
  let φ (v : Λ) : ℝ := (if v = vx then t else 0) -
      (if v = vy then t + 1 else 0) + (if v = vz then 1 else 0)
  have hlin : linearSpin φ = fun σ => L (extend Λ σ) := by
    funext σ
    simp only [linearSpin, φ, add_mul, sub_mul, ite_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, one_mul]
    simp [L, extend, hm x hx, hm y hy, hm z hz, vx, vy, vz, add_mul]
  have hxa : (fun σ : Λ → Bool => spin (σ va)) = fun σ => X (extend Λ σ) := by
    funext σ; simp [X, extend, hm a ha, va]
  have hsym : ∀ u v : Λ, J u v = J v u := fun u v => by
    unfold J coupling
    apply if_congr _ rfl rfl
    unfold Adjacent
    rw [show (∑ i : Fin 3, |u.1 i - v.1 i|) = ∑ i : Fin 3, |v.1 i - u.1 i| from
      Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _]
  have hd : ∀ u : Λ, J u u = 0 := fun u => by simp [J, coupling, Adjacent]
  have hj : ∀ u v : Λ, 0 ≤ J u v := fun u v => by unfold J coupling; split <;> simp [hβ]
  have hb : ∀ u, 0 ≤ b u := fun u =>
    mul_nonneg hβ (Finset.sum_nonneg fun _ _ => zero_le_one)
  have H := spin_square_cumulant_nonpos J hsym hd hj b hb va φ
  dsimp only at H
  rw [hlin, hxa] at H
  exact H

end AppA2OrderPropA14

end IsingOrderedGap
