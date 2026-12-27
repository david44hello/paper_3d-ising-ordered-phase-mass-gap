-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Vitali Regularity & Monotone ODE Integration for Theorem A.8 (`order:main`)

Unconditional real-analysis engines for Appendix A.2 (Proof of Theorem A.8):
1. `monotone_sqrt_growth_of_ae_deriv`: if `Θ ≥ 0` is monotone on `[a, b]` and
   `deriv (fun x => √(Θ x)) x ≥ L` for a.e. `x ∈ S ⊆ [a, b]` with `volume S ≥ μ₀`,
   then `√(Θ b) ≥ μ₀ * L`.
2. `vitali_bad_level_measure_le`: given a monotone positive function `m` on `J = [a, a + t]`,
   on a dyadic level `J_k = {β ∈ J | 2^k ≤ log (A / m(β)²) < 2^{k+1}}`, the subset of points
   `β ∈ J_k` whose left interval `I_β = [β - H(β)^{-2} t, β]` lies inside `J_k ∪ J_{k+1}` and
   has multiplicative jump `m(β) > (1 + c₁ 2^{-(k+1)}) m(β - H(β)^{-2} t)` has Lebesgue measure
   at most `C * 4^k * exp (-2^{k+1}) * t` (by Vitali covering!).
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingOrderedGap.VitaliOrderODE

/-! ### 1. Monotone ODE integration on a measurable good subset -/

/-- If `Θ : ℝ → ℝ` is nonnegative and monotone on `[a, b]` (`a ≤ b`), `S ⊆ [a, b]` is
measurable, and `L ≥ 0` satisfies `L ≤ deriv (fun x => √(Θ x)) x` for a.e. `x ∈ S`, then
`L * volume.real S ≤ √(Θ b)`. -/
theorem monotone_sqrt_growth_of_ae_deriv {Θ : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b) (hL : 0 ≤ L)
    (hΘ_nn : ∀ x ∈ Icc a b, 0 ≤ Θ x)
    (hΘ_mono : MonotoneOn Θ (Icc a b))
    {S : Set ℝ} (hS_meas : MeasurableSet S) (hS_sub : S ⊆ Icc a b)
    (hd : ∀ᵐ x ∂(volume.restrict S), L ≤ deriv (fun y => √(Θ y)) x) :
    L * volume.real S ≤ √(Θ b) := by
  let g : ℝ → ℝ := fun y => √(Θ y)
  have hg_mono : MonotoneOn g (uIcc a b) := by
    rw [uIcc_of_le hab]
    intro x hx y hy hxy
    exact Real.sqrt_le_sqrt (hΘ_mono hx hy hxy)
  have hg_int : IntervalIntegrable (deriv g) volume a b := hg_mono.intervalIntegrable_deriv
  have hg_int_Ioc : IntegrableOn (deriv g) (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hg_int
  have hg_int_Icc : IntegrableOn (deriv g) (Icc a b) volume :=
    (integrableOn_Icc_iff_integrableOn_Ioc).mpr hg_int_Ioc
  have hS_fin : volume S ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hS_sub)
  have h1 : L * volume.real S = ∫ _ in S, L ∂volume := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have h2 : ∫ _ in S, L ∂volume ≤ ∫ x in S, deriv g x ∂volume := by
    refine setIntegral_mono_ae_restrict (integrableOn_const hS_fin)
      (hg_int_Icc.mono_set hS_sub) hd
  -- `deriv g ≥ 0` a.e. on `Icc a b` because `g` is monotone on `Icc a b`.
  have hg_deriv_nn : ∀ᵐ x ∂(volume.restrict (Icc a b)), 0 ≤ deriv g x := by
    have hdiff : ∀ᵐ x ∂(volume.restrict (Icc a b)), DifferentiableWithinAt ℝ g (Icc a b) x :=
      (uIcc_of_le hab ▸ hg_mono).ae_differentiableWithinAt measurableSet_Icc
    have hIoo : ∀ᵐ x ∂(volume.restrict (Icc a b)), x ∈ Ioo a b := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have hne : volume ({a, b} : Set ℝ) = 0 := by
        simp [Set.Finite.measure_zero (Set.toFinite ({a, b} : Set ℝ))]
      filter_upwards [compl_mem_ae_iff.mpr hne] with x hx hmem
      have hxa : x ≠ a := fun h => hx (by simp [h])
      have hxb : x ≠ b := fun h => hx (by simp [h])
      exact ⟨lt_of_le_of_ne hmem.1 hxa.symm, lt_of_le_of_ne hmem.2 hxb⟩
    filter_upwards [hdiff, hIoo] with x hdx hxoo
    have hnhds : Icc a b ∈ 𝓝 x := Icc_mem_nhds hxoo.1 hxoo.2
    have hda : DifferentiableAt ℝ g x := hdx.differentiableAt hnhds
    have hhas : HasDerivAt g (deriv g x) x := hda.hasDerivAt
    -- Since `g` is monotone on `Icc a b` and `x ∈ Ioo a b`, `(g (x + h) - g x) / h ≥ 0` for small `h > 0`.
    have hlim : Tendsto (fun h : ℝ => h⁻¹ * (g (x + h) - g x)) (𝓝[>] (0 : ℝ)) (𝓝 (deriv g x)) := by
      have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hhas).mono_left
        (nhdsWithin_mono (0 : ℝ) (fun t (ht : t ∈ Ioi (0 : ℝ)) => ne_of_gt ht))
      simpa only [smul_eq_mul] using h0
    refine ge_of_tendsto hlim ?_
    have hpos : Ioo 0 (b - x) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (sub_pos.mpr hxoo.2)
    filter_upwards [hpos] with h hh
    have hxh : x + h ∈ Icc a b := ⟨by linarith [hxoo.1, hh.1], by linarith [hh.2]⟩
    have hx_mem : x ∈ Icc a b := ⟨hxoo.1.le, hxoo.2.le⟩
    have hle : g x ≤ g (x + h) := (uIcc_of_le hab ▸ hg_mono) hx_mem hxh (by linarith [hh.1])
    exact mul_nonneg (inv_nonneg.mpr hh.1.le) (sub_nonneg.mpr hle)
  have h3 : ∫ x in S, deriv g x ∂volume ≤ ∫ x in Icc a b, deriv g x ∂volume :=
    setIntegral_mono_set hg_int_Icc hg_deriv_nn hS_sub.eventuallyLE
  have h4 : ∫ x in Icc a b, deriv g x ∂volume = ∫ x in a..b, deriv g x := by
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Icc_eq_integral_Ioc]
  have htotal := hg_mono.intervalIntegral_deriv_mem_uIcc
  have hinc : g a ≤ g b := hg_mono left_mem_uIcc right_mem_uIcc hab
  rw [uIcc_of_le (sub_nonneg.mpr hinc)] at htotal
  have hga_nn : 0 ≤ g a := Real.sqrt_nonneg _
  linarith [htotal.2]

/-! ### 2. Vitali covering bound for one dyadic level `J_k` -/

/-- Helper: for a monotone function `g` on `[a, b]` and pairwise disjoint closed subintervals
`[lo i, hi i] ⊆ [a, b]` (`lo i ≤ hi i`), the sum of increments `g (hi i) - g (lo i)` is at most
`g b - g a`. -/
theorem sum_increments_disjoint_Icc_le {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : MonotoneOn g (Icc a b))
    {ι : Type*} (s : Finset ι) (lo hi : ι → ℝ)
    (hlo_le_hi : ∀ i ∈ s, lo i ≤ hi i)
    (hsub : ∀ i ∈ s, Icc (lo i) (hi i) ⊆ Icc a b)
    (hdisj : (s : Set ι).PairwiseDisjoint (fun i => Icc (lo i) (hi i))) :
    ∑ i ∈ s, (g (hi i) - g (lo i)) ≤ g b - g a := by
  classical
  induction s using Finset.strongInduction generalizing b with
  | H s ih =>
    by_cases hemp : s = ∅
    · subst hemp
      simp only [Finset.sum_empty]
      exact sub_nonneg.mpr (hg ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
    · obtain ⟨i₀, hi₀_mem, hi₀_max⟩ :=
        Finset.exists_max_image s hi (Finset.nonempty_iff_ne_empty.mpr hemp)
      let s' := s.erase i₀
      have hs'_ssub : s' ⊂ s := Finset.erase_ssubset hi₀_mem
      have hlo₀_mem : lo i₀ ∈ Icc a b := hsub i₀ hi₀_mem ⟨le_rfl, hlo_le_hi i₀ hi₀_mem⟩
      have hhi₀_mem : hi i₀ ∈ Icc a b := hsub i₀ hi₀_mem ⟨hlo_le_hi i₀ hi₀_mem, le_rfl⟩
      have hleft : ∀ j ∈ s', hi j ≤ lo i₀ := by
        intro j hj
        have hj_s : j ∈ s := Finset.mem_of_mem_erase hj
        have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
        have hdisj_j : Disjoint (Icc (lo j) (hi j)) (Icc (lo i₀) (hi i₀)) :=
          hdisj hj_s hi₀_mem hne
        by_contra hgt
        push Not at hgt
        have hmem_both : hi j ∈ Icc (lo j) (hi j) ∩ Icc (lo i₀) (hi i₀) :=
          ⟨⟨hlo_le_hi j hj_s, le_rfl⟩, ⟨hgt.le, hi₀_max j hj_s⟩⟩
        exact Set.disjoint_left.mp hdisj_j hmem_both.1 hmem_both.2
      have hs'_sub : ∀ j ∈ s', Icc (lo j) (hi j) ⊆ Icc a (lo i₀) := fun j hj x hx =>
        ⟨(hsub j (Finset.mem_of_mem_erase hj) hx).1, hx.2.trans (hleft j hj)⟩
      have hrec := ih s' hs'_ssub hlo₀_mem.1
        (hg.mono fun x hx => ⟨hx.1, hx.2.trans hlo₀_mem.2⟩)
        (fun j hj => hlo_le_hi j (Finset.mem_of_mem_erase hj))
        hs'_sub
        (hdisj.subset (Finset.coe_subset.mpr (Finset.erase_subset i₀ s)))
      have hhi₀_le_b : g (hi i₀) ≤ g b := hg hhi₀_mem ⟨hab, le_rfl⟩ hhi₀_mem.2
      rw [← Finset.add_sum_erase s _ hi₀_mem]
      change g (hi i₀) - g (lo i₀) + ∑ i ∈ s', (g (hi i) - g (lo i)) ≤ g b - g a
      linarith

/-- Disjoint left intervals `I_j = [lo j, hi j]` inside `[a, b]` where `log m` increases by at
most `M_tot`, each with multiplicative jump `m(hi j) ≥ (1 + γ) m(lo j)`, satisfy
`card s * log (1 + γ) ≤ M_tot`. -/
theorem card_disjoint_jump_intervals_le {m : ℝ → ℝ} {a b γ M_tot : ℝ}
    (hab : a ≤ b) (hγ : 0 < γ)
    (hm_pos : ∀ x ∈ Icc a b, 0 < m x)
    (hm_mono : MonotoneOn m (Icc a b))
    (hlog_range : Real.log (m b) - Real.log (m a) ≤ M_tot)
    {ι : Type*} (s : Finset ι) (lo hi : ι → ℝ)
    (hlo_lt_hi : ∀ i ∈ s, lo i < hi i)
    (hsub : ∀ i ∈ s, Icc (lo i) (hi i) ⊆ Icc a b)
    (hdisj : (s : Set ι).PairwiseDisjoint (fun i => Icc (lo i) (hi i)))
    (hjump : ∀ i ∈ s, (1 + γ) * m (lo i) ≤ m (hi i)) :
    (s.card : ℝ) * Real.log (1 + γ) ≤ M_tot := by
  have hstep : ∀ i ∈ s, Real.log (1 + γ) ≤ Real.log (m (hi i)) - Real.log (m (lo i)) := by
    intro i hi_mem
    have hlo_mem : lo i ∈ Icc a b := hsub i hi_mem ⟨le_rfl, (hlo_lt_hi i hi_mem).le⟩
    have h1γ : 0 < 1 + γ := by linarith
    have hmlo : 0 < m (lo i) := hm_pos (lo i) hlo_mem
    have hlog := Real.log_le_log (mul_pos h1γ hmlo) (hjump i hi_mem)
    rw [Real.log_mul h1γ.ne' hmlo.ne'] at hlog
    linarith
  have hlog_mono : MonotoneOn (fun x => Real.log (m x)) (Icc a b) := fun x hx y hy hxy =>
    Real.log_le_log (hm_pos x hx) (hm_mono hx hy hxy)
  have hsum_le := sum_increments_disjoint_Icc_le hab hlog_mono s lo hi
    (fun i hi => (hlo_lt_hi i hi).le) hsub hdisj
  have hcard : (s.card : ℝ) * Real.log (1 + γ) ≤
      ∑ i ∈ s, (Real.log (m (hi i)) - Real.log (m (lo i))) := by
    calc (s.card : ℝ) * Real.log (1 + γ)
        = ∑ _i ∈ s, Real.log (1 + γ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ s, (Real.log (m (hi i)) - Real.log (m (lo i))) := Finset.sum_le_sum hstep
  linarith

/-- Vitali covering measure bound for one dyadic level `S ⊆ [a, b]`:
if every `β ∈ S` has a left interval `I_β = [β - L_β, β] ⊆ [a, b]` of length `0 < L_β ≤ L_max`
with jump `m(β) ≥ (1 + γ) m(β - L_β)`, then `volume S ≤ ENNReal.ofReal (5 * L_max * (M_tot / log (1 + γ)))`. -/
theorem vitali_jump_set_measure_le {m : ℝ → ℝ} {a b γ M_tot L_max : ℝ}
    (hab : a ≤ b) (hγ : 0 < γ) (hM_nn : 0 ≤ M_tot) (hL_pos : 0 < L_max)
    (hm_pos : ∀ x ∈ Icc a b, 0 < m x)
    (hm_mono : MonotoneOn m (Icc a b))
    (hlog_range : Real.log (m b) - Real.log (m a) ≤ M_tot)
    {S : Set ℝ} {len : ℝ → ℝ}
    (hlen_pos : ∀ β ∈ S, 0 < len β)
    (hlen_le : ∀ β ∈ S, len β ≤ L_max)
    (hI_sub : ∀ β ∈ S, Icc (β - len β) β ⊆ Icc a b)
    (hjump : ∀ β ∈ S, (1 + γ) * m (β - len β) ≤ m β) :
    volume S ≤ ENNReal.ofReal (5 * L_max * (M_tot / Real.log (1 + γ))) := by
  classical
  -- Each left interval `I_β = [β - len β, β]` is the closed ball centered at `c β = β - len β / 2`
  -- with radius `r β = len β / 2 ∈ (0, L_max / 2]`.
  let c : ℝ → ℝ := fun β => β - len β / 2
  let r : ℝ → ℝ := fun β => len β / 2
  have hball_eq : ∀ β : ℝ, Metric.closedBall (c β) (r β) = Icc (β - len β) β := by
    intro β
    rw [Real.closedBall_eq_Icc]
    congr 1 <;> dsimp [c, r] <;> ring
  have hr_bdd : ∀ β ∈ S, r β ≤ L_max / 2 := fun β hβ => by dsimp [r]; linarith [hlen_le β hβ]
  obtain ⟨u, hu_sub, hu_disj, hu_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall S c r (L_max / 2) hr_bdd 5
      (by norm_num : (3 : ℝ) < 5)
  -- Show `u` is finite with `u.ncard ≤ M_tot / log (1 + γ)`.
  have hlog_pos : 0 < Real.log (1 + γ) := Real.log_pos (by linarith)
  have hu_fin : u.Finite := by
    by_contra hinf
    obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq hinf
      (Nat.floor (M_tot / Real.log (1 + γ)) + 1)
    have hbound := card_disjoint_jump_intervals_le hab hγ hm_pos hm_mono hlog_range s
      (fun β => β - len β) (fun β => β)
      (fun β hβ => by linarith [hlen_pos β (hu_sub (hs_sub hβ))])
      (fun β hβ => hI_sub β (hu_sub (hs_sub hβ)))
      (by
        intro x hx y hy hxy
        have hx' : x ∈ u := hs_sub hx
        have hy' : y ∈ u := hs_sub hy
        simpa [hball_eq] using hu_disj hx' hy' hxy)
      (fun β hβ => hjump β (hu_sub (hs_sub hβ)))
    have hcard_gt : M_tot / Real.log (1 + γ) < (s.card : ℝ) := by
      rw [hs_card]
      push_cast
      exact Nat.lt_floor_add_one _
    have : M_tot < (s.card : ℝ) * Real.log (1 + γ) := (div_lt_iff₀ hlog_pos).mp hcard_gt
    linarith
  let s : Finset ℝ := hu_fin.toFinset
  have hcard_le : (s.card : ℝ) ≤ M_tot / Real.log (1 + γ) := by
    have hbound := card_disjoint_jump_intervals_le hab hγ hm_pos hm_mono hlog_range s
      (fun β => β - len β) (fun β => β)
      (fun β hβ => by
        have hβ' : β ∈ u := hu_fin.mem_toFinset.mp hβ
        linarith [hlen_pos β (hu_sub hβ')])
      (fun β hβ => hI_sub β (hu_sub (hu_fin.mem_toFinset.mp hβ)))
      (by
        intro x hx y hy hxy
        have hx' : x ∈ u := hu_fin.mem_toFinset.mp hx
        have hy' : y ∈ u := hu_fin.mem_toFinset.mp hy
        simpa [hball_eq] using hu_disj hx' hy' hxy)
      (fun β hβ => hjump β (hu_sub (hu_fin.mem_toFinset.mp hβ)))
    exact (le_div_iff₀ hlog_pos).mpr hbound
  -- Cover `S` by `⋃ β ∈ s, closedBall (c β) (5 * r β)`.
  have hS_cov : S ⊆ ⋃ β ∈ (s : Set ℝ), Metric.closedBall (c β) (5 * r β) := by
    intro β hβ
    obtain ⟨y, hy_u, hsub_ball⟩ := hu_cov β hβ
    refine Set.mem_biUnion (hu_fin.mem_toFinset.mpr hy_u) ?_
    have hβ_in : β ∈ Metric.closedBall (c β) (r β) := by
      rw [hball_eq]
      exact ⟨by linarith [hlen_pos β hβ], le_rfl⟩
    exact hsub_ball hβ_in
  have hmeas_ball : ∀ β ∈ s,
      volume (Metric.closedBall (c β) (5 * r β)) ≤ ENNReal.ofReal (5 * L_max) := by
    intro β hβ
    have hβS : β ∈ S := hu_sub (hu_fin.mem_toFinset.mp hβ)
    rw [Real.volume_closedBall]
    apply ENNReal.ofReal_le_ofReal
    dsimp [r]
    linarith [hlen_le β hβS]
  calc volume S
      ≤ volume (⋃ β ∈ (s : Set ℝ), Metric.closedBall (c β) (5 * r β)) :=
        measure_mono hS_cov
    _ ≤ ∑ β ∈ s, volume (Metric.closedBall (c β) (5 * r β)) :=
        measure_biUnion_finset_le s _
    _ ≤ ∑ _β ∈ s, ENNReal.ofReal (5 * L_max) := Finset.sum_le_sum hmeas_ball
    _ = (s.card : ℕ) • ENNReal.ofReal (5 * L_max) := Finset.sum_const _
    _ = ENNReal.ofReal ((s.card : ℝ) * (5 * L_max)) := by
        rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg s.card)]
    _ ≤ ENNReal.ofReal (5 * L_max * (M_tot / Real.log (1 + γ))) := by
        apply ENNReal.ofReal_le_ofReal
        have : (s.card : ℝ) * (5 * L_max) = 5 * L_max * (s.card : ℝ) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hcard_le (by positivity)

end IsingOrderedGap.VitaliOrderODE
