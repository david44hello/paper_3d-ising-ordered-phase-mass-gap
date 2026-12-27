-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.AppA2_CutGrid

/-! # Removing the finite box in the cut estimate

The separating grid depends on the box. For each fixed pair of scales only finitely
many grids are possible. Pass to the upper bound simultaneously on this finite set.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped BigOperators

namespace IsingOrderedGap.AppA2OrderPropA14

noncomputable def cutBoxCov (β : ℝ) (n : ℕ) (a x y : Site) : ℝ :=
  plusBoxExpect β (cube n) (fun σ => spin (σ a) * (spin (σ x) * spin (σ y))) -
    plusBoxExpect β (cube n) (fun σ => spin (σ a)) *
      plusBoxExpect β (cube n) (fun σ => spin (σ x) * spin (σ y))

noncomputable def cutGridSum (s : ℕ) (G : Finset Site) (H : Site → Site → Site → ℝ) : ℝ :=
  ∑ w ∈ G, ∑ z ∈ G.filter (fun z => supDist w z ≤ 24 * s),
    ∑ u ∈ closedCube 0 s, ∑ v ∈ bandSet w s, ∑ t ∈ bandSet z s,
      uniformWeight (closedCube 0 s) u * uniformWeight (bandSet w s) v *
        uniformWeight (bandSet z s) t * H u v t

noncomputable def cutCubeSum (β : ℝ) (s L : ℕ) : ℝ :=
  ∑ a ∈ closedCube 0 (4 * L), ∑ x ∈ closedCube 0 (30 * s), ∑ y ∈ closedCube 0 (30 * s),
    uniformWeight (closedCube 0 (30 * s)) x * uniformWeight (closedCube 0 (30 * s)) y *
      H_cov β a x y

/-- Eliminate a box-dependent separated grid from a bound on a converging scalar sequence. -/
theorem cut_limit_of_finite_grids {β : ℝ} {s L : ℕ}
    (hβ : 0 ≤ β) (hs : 1 ≤ s) (hsL : s ≤ L)
    (hplus : Tendsto (fun n : ℕ => plusBoxLaw β (cube n) 0) atTop (𝓝 (plusState β)))
    (htrans : ∀ z : Site, (plusState β : Measure (Site → Bool)).map (fun σ y => σ (y + z)) =
        (plusState β : Measure (Site → Bool)))
    (hH : ∀ a x y, 0 ≤ H_cov β a x y)
    {M : ℕ → ℝ} {m C₁ C₂ C₃ C₄ C₅ : ℝ}
    (htM : Tendsto M atTop (𝓝 m)) (hC₃ : 0 ≤ C₃) (hC₅ : 0 ≤ C₅)
    (hfinite : ∀ᶠ n in atTop, ∃ G : Finset Site,
        G ⊆ closedCube 0 (3 * L) ∧
        (∀ w₁ ∈ G, ∀ w₂ ∈ G, w₁ ≠ w₂ → s ≤ supDist w₁ w₂) ∧
        M n ≤ C₁ * M n + C₂ + C₃ * (C₄ + C₅ * cutGridSum s G (cutBoxCov β n))) :
    m ≤ C₁ * m + C₂ + C₃ * (C₄ + C₅ *
      (((51 : ℝ) ^ 3 * 5 ^ 3 * 61 ^ 6) * ((s : ℝ) ^ 3)⁻¹ * cutCubeSum β s L)) := by
  obtain ⟨_, ht_cov, hshift, _⟩ := H_cov_properties hβ hplus htrans
  have ht (G : Finset Site) :
      Tendsto (fun n => cutGridSum s G (cutBoxCov β n)) atTop
        (𝓝 (cutGridSum s G (H_cov β))) :=
    tendsto_finset_sum G fun w _ => tendsto_finset_sum _ fun z _ =>
      tendsto_finset_sum _ fun u _ => tendsto_finset_sum _ fun v _ =>
        tendsto_finset_sum _ fun t _ => (ht_cov u v t).const_mul _
  by_contra! hbad
  let Γ := (closedCube 0 (3 * L)).powerset
  have hfail : ∀ G ∈ Γ, ∀ᶠ n in atTop,
      (∀ w₁ ∈ G, ∀ w₂ ∈ G, w₁ ≠ w₂ → s ≤ supDist w₁ w₂) →
      C₁ * M n + C₂ + C₃ * (C₄ + C₅ * cutGridSum s G (cutBoxCov β n)) < M n := by
    intro G hG
    by_cases hsep : ∀ w₁ ∈ G, ∀ w₂ ∈ G, w₁ ≠ w₂ → s ≤ supDist w₁ w₂
    · have hub := sum_grid_band_pairs_le_cube hs hsL (Finset.mem_powerset.mp hG) hsep hH hshift
      have hlt : C₁ * m + C₂ + C₃ * (C₄ + C₅ * cutGridSum s G (H_cov β)) < m :=
        lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hub hC₅)) hC₃)) hbad
      have htR := ((htM.const_mul C₁).add_const C₂).add
        ((((ht G).const_mul C₅).const_add C₄).const_mul C₃)
      exact (htR.eventually_lt htM hlt).mono fun _ hlt' _ => hlt'
    · exact Eventually.of_forall fun _ h => (hsep h).elim
  rw [← Filter.eventually_all_finset Γ] at hfail
  obtain ⟨n, ⟨G, hG, hsep, hle⟩, hlt⟩ := (hfinite.and hfail).exists
  exact (not_lt_of_ge hle) (hlt G (Finset.mem_powerset.mpr hG) hsep)

end IsingOrderedGap.AppA2OrderPropA14
