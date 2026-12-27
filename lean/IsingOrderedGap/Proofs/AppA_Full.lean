-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.AppA_JoiningTools
public import IsingOrderedGap.Proofs.AppA_B4Complete
public import IsingOrderedGap.Proofs.AppA_B4JoinOne
public import IsingOrderedGap.Proofs.AppA_B4JoinTwo
import all IsingOrderedGap.Proofs.AppA_Identities
import all IsingOrderedGap.Proofs.AppA_LossMatrix
import all IsingOrderedGap.Proofs.AppA_Comparison
import all IsingOrderedGap.Proofs.AppA_JoiningTools

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators ENNReal

namespace IsingOrderedGap.AppAFull

/-! Appendix A.1, both choices of exterior marks. The intermediate
joining condition is proved in AppA_B4Solution for the exact radii,
loss thresholds and mass floors used in the applications. -/

/-- Theorem A.1, for the two exterior measures. -/
theorem thm_A_1_join_one {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ) (hp : AppAPriorPaperCitations Δ E δ) :
    ThmA1JoinOne δ :=
  thm_A_1_join_one_of_joining h hp (AppAB4.joining h hp)

/-- Theorem A.2, keeping the sign probability of the two ghost marks. -/
theorem thm_A_2_join_two {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ) (hp : AppAPriorPaperCitations Δ E δ) :
    ThmA2JoinTwo δ :=
  thm_A_2_join_two_of_joining h hp (AppAB4.joining h hp)

/-- Critical energy bound for each marginal of `η` in Proposition A.9:
if `w ≥ 0` is a probability weight on `closedCube z R_100` (`2 * R_100 ≤ r`, `1 ≤ r`) with
`w x ≤ C₀_dens / (ϱ_rel * r) ^ 3`, `ϱ_rel = H ^ (-(1 / 200 : ℝ))`, and `H ≥ H_crit`, then
`∑_{x, y ∈ closedCube z R_100} w x * w y * criticalPair x y ≤ H * criticalA r`. -/
private lemma criticalPair_marginal_energy_le_H_criticalA {Δ E : ℝ}
    (hcrit : CriticalTheoryInputs Δ E) {C₀_dens : ℝ} (hC₀ : 0 < C₀_dens) :
    ∃ H_crit : ℝ, 2 ≤ H_crit ∧
      ∀ (z : Site) (r R_100 : ℕ) (H : ℝ) (w : Site → ℝ),
        1 ≤ r → 2 * R_100 ≤ r → H_crit ≤ H →
        let ϱ_rel : ℝ := H ^ (-(1 / 200 : ℝ))
        (∀ x, 0 ≤ w x) →
        (∑ x ∈ closedCube z R_100, w x = 1) →
        (∀ x ∈ closedCube z R_100, w x ≤ C₀_dens / (ϱ_rel * (r : ℝ)) ^ 3) →
        (∑ x ∈ closedCube z R_100, ∑ y ∈ closedCube z R_100, w x * w y * criticalPair x y) ≤
          H * criticalA r := by
  let pMinus : ℝ := (1 + 2 * Δ) / 2
  let pPlus : ℝ := (2 * Δ + 3 / 2) / 2
  have hpM1 : 1 < pMinus := by dsimp [pMinus]; linarith [hcrit.delta_gt]
  have hpM2 : pMinus < 2 * Δ := by dsimp [pMinus]; linarith [hcrit.delta_gt]
  have hpP1 : 2 * Δ < pPlus := by dsimp [pPlus]; linarith [hcrit.delta_lt]
  have hpP2 : pPlus < 3 / 2 := by dsimp [pPlus]; linarith [hcrit.delta_lt]
  obtain ⟨_, C_c, _, hC_c, hpair_c, hA_ratio⟩ :=
    hcrit.critical_pair_bounds pMinus pPlus hpM1 hpM2 hpP1 hpP2
  have hA1_pos : 0 < criticalA 1 := hcrit.criticalA_pos 1
  let C_tot : ℝ := C₀_dens * (C_c / criticalA 1) + 26 * C₀_dens * C_c ^ 2
  have hC_tot_pos : 0 < C_tot := by dsimp [C_tot]; positivity
  let H_crit : ℝ := max 2 (C_tot ^ 2)
  refine ⟨H_crit, le_max_left _ _, ?_⟩
  intro z r R_100 H w hr1 h2R hH_ge ϱ_rel hw_nn hw_sum hw_dens
  have hH_ge2 : 2 ≤ H := (le_max_left _ _).trans hH_ge
  have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_two hH_ge2
  have hH_ge1 : 1 ≤ H := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hϱ_pos : 0 < ϱ_rel := Real.rpow_pos_of_pos hH_pos _
  have hAr_pos : 0 < criticalA r := hcrit.criticalA_pos r
  have hϱ_inv3 : (ϱ_rel ^ 3)⁻¹ = H ^ (3 / 200 : ℝ) := by
    dsimp [ϱ_rel]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le, ← Real.rpow_neg hH_pos.le]
    congr 1; push_cast; norm_num
  have hone_x : ∀ x ∈ closedCube z R_100,
      (∑ y ∈ closedCube z R_100, w y * criticalPair x y) ≤
        C_tot * H ^ (3 / 200 : ℝ) * criticalA r := by
    intro x hx
    let S := closedCube z R_100
    let S0 := S.filter fun y => supDist y x = 0
    let S1 := S.filter fun y => 1 ≤ supDist y x ∧ supDist y x ≤ r
    have hcov : S ⊆ S0 ∪ S1 := by
      intro y hy
      simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
      have hx_d : supDist x z ≤ R_100 := (mem_closedCube_iff_supDist z x R_100).mp hx
      have hy_d : supDist y z ≤ R_100 := (mem_closedCube_iff_supDist z y R_100).mp hy
      have hyx_d : supDist y x ≤ r := by
        have htri := supDist_triangle y z x
        rw [supDist_comm z x] at htri
        omega
      by_cases h0 : supDist y x = 0
      · exact Or.inl ⟨hy, h0⟩
      · exact Or.inr ⟨hy, by omega, hyx_d⟩
    have hsplit :
        ∑ y ∈ S, w y * criticalPair x y ≤
          (∑ y ∈ S0, w y * criticalPair x y) + (∑ y ∈ S1, w y * criticalPair x y) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hcov fun y _ _ =>
        mul_nonneg (hw_nn y) (criticalPair_eq_sub hcrit x y).1).trans ?_
      rw [← Finset.sum_union_inter]
      linarith [Finset.sum_nonneg (s := S0 ∩ S1) fun y _ =>
        mul_nonneg (hw_nn y) (criticalPair_eq_sub hcrit x y).1]
    have hS0 : ∑ y ∈ S0, w y * criticalPair x y ≤
        C₀_dens * (C_c / criticalA 1) * H ^ (3 / 200 : ℝ) * criticalA r := by
      have hsub0 : S0 ⊆ {x} := by
        intro y hy
        have hd0 : supDist y x = 0 := (Finset.mem_filter.mp hy).2
        rw [Finset.mem_singleton]; funext i
        have hi : ((y - x) i).natAbs ≤ 0 :=
          (Finset.le_sup (f := fun j : Fin 3 => ((y - x) j).natAbs) (Finset.mem_univ i)).trans hd0.le
        have hsub : y i - x i = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hi)
        omega
      calc ∑ y ∈ S0, w y * criticalPair x y
          ≤ ∑ _y ∈ ({x} : Finset Site), C₀_dens / (ϱ_rel * (r : ℝ)) ^ 3 := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg hsub0 fun y _ _ =>
              mul_nonneg (hw_nn y) (criticalPair_eq_sub hcrit x y).1).trans
              (Finset.sum_le_sum fun y hy => ?_)
            have hyx : y = x := Finset.mem_singleton.mp hy
            subst hyx
            rw [criticalPair_self_eq_one, mul_one]
            exact hw_dens y hx
        _ = (C₀_dens / (r : ℝ) ^ 3) * (ϱ_rel ^ 3)⁻¹ := by
            simp; field_simp [hϱ_pos.ne', hr_pos.ne']
        _ = (C₀_dens / (r : ℝ) ^ 3) * H ^ (3 / 200 : ℝ) := by rw [hϱ_inv3]
        _ ≤ C₀_dens * (C_c / criticalA 1) * H ^ (3 / 200 : ℝ) * criticalA r := by
            have hA1r := (hA_ratio 1 r le_rfl hr1).2
            simp only [Nat.cast_one, div_one] at hA1r
            have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
            have hpow_le : (r : ℝ) ^ pPlus ≤ (r : ℝ) ^ (3 : ℕ) := by
              rw [← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le hr_ge1 (by push_cast; linarith)
            have h1 : criticalA 1 ≤ C_c * (r : ℝ) ^ 3 * criticalA r :=
              ((div_le_iff₀ hAr_pos).mp hA1r).trans
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpow_le hC_c.le) hAr_pos.le)
            have h2 : C₀_dens / (r : ℝ) ^ 3 ≤ C₀_dens * (C_c / criticalA 1) * criticalA r := by
              rw [div_le_iff₀ (pow_pos hr_pos 3)]
              have hm := mul_le_mul_of_nonneg_left h1 (div_nonneg hC₀.le hA1_pos.le)
              have hl : (C₀_dens / criticalA 1) * criticalA 1 = C₀_dens :=
                div_mul_cancel₀ _ hA1_pos.ne'
              have hr_eq : (C₀_dens / criticalA 1) * (C_c * (r : ℝ) ^ 3 * criticalA r) =
                  C₀_dens * (C_c / criticalA 1) * criticalA r * (r : ℝ) ^ 3 := by
                field_simp [hA1_pos.ne']
              linarith
            have hm2 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hH_pos.le (3 / 200 : ℝ))
            linarith [show C₀_dens * (C_c / criticalA 1) * criticalA r * H ^ (3 / 200 : ℝ) =
              C₀_dens * (C_c / criticalA 1) * H ^ (3 / 200 : ℝ) * criticalA r by ring]
    have hS1 : ∑ y ∈ S1, w y * criticalPair x y ≤
        26 * C₀_dens * C_c ^ 2 * H ^ (3 / 200 : ℝ) * criticalA r := by
      have hmaps : ∀ y ∈ S1, supDist y x ∈ Finset.Icc 1 r := fun y hy =>
        Finset.mem_Icc.mpr (Finset.mem_filter.mp hy).2
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hshell : ∀ k ∈ Finset.Icc 1 r,
          (∑ y ∈ S1.filter (fun y => supDist y x = k), w y * criticalPair x y) ≤
          (C₀_dens / (ϱ_rel * (r : ℝ)) ^ 3) * (26 * C_c ^ 2 * (r : ℝ) ^ 2 * criticalA r) := by
        intro k hk
        obtain ⟨hk1, hkr⟩ := Finset.mem_Icc.mp hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hsub_k : S1.filter (fun y => supDist y x = k) ⊆
            (closedCube x k).filter (fun y => supDist y x = k) := fun y hy =>
          Finset.mem_filter.mpr
            ⟨(mem_closedCube_iff_supDist x y k).mpr (Finset.mem_filter.mp hy).2.le,
              (Finset.mem_filter.mp hy).2⟩
        have hterm_k : ∀ y ∈ S1.filter (fun y => supDist y x = k),
            w y * criticalPair x y ≤
              (C₀_dens / (ϱ_rel * (r : ℝ)) ^ 3) *
                (C_c ^ 2 * ((r : ℝ) / (k : ℝ)) ^ pPlus * criticalA r) := by
          intro y hy
          have hyS : y ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
          have hdist : supDist y x = k := (Finset.mem_filter.mp hy).2
          have hyx_ne : y - x ≠ 0 := by
            intro h0
            have : supDist y x = 0 := by
              unfold supDist supNorm; rw [h0]
              exact Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ => by simp)
            omega
          obtain ⟨hc_nn, hc_eq⟩ := criticalPair_eq_sub hcrit x y
          have hc_ub1 : criticalPair x y ≤ C_c * criticalA k := by
            rw [hc_eq]
            have h1 := (hpair_c (y - x) hyx_ne).2
            rwa [show supNorm (y - x) = k from hdist] at h1
          have hA_kr := (div_le_iff₀ hAr_pos).mp (hA_ratio k r hk1 hkr).2
          have hc_ub : criticalPair x y ≤ C_c ^ 2 * ((r : ℝ) / (k : ℝ)) ^ pPlus * criticalA r := by
            calc criticalPair x y ≤ C_c * criticalA k := hc_ub1
              _ ≤ C_c * (C_c * ((r : ℝ) / (k : ℝ)) ^ pPlus * criticalA r) :=
                  mul_le_mul_of_nonneg_left hA_kr hC_c.le
              _ = _ := by ring
          exact mul_le_mul (hw_dens y hyS) hc_ub hc_nn (by positivity)
        calc ∑ y ∈ S1.filter (fun y => supDist y x = k), w y * criticalPair x y
            ≤ ∑ _y ∈ S1.filter (fun y => supDist y x = k),
                (C₀_dens / (ϱ_rel * (r : ℝ)) ^ 3) *
                  (C_c ^ 2 * ((r : ℝ) / (k : ℝ)) ^ pPlus * criticalA r) :=
              Finset.sum_le_sum hterm_k
          _ ≤ (26 * (k : ℝ) ^ 2) *
                ((C₀_dens / (ϱ_rel * (r : ℝ)) ^ 3) *
                  (C_c ^ 2 * ((r : ℝ) / (k : ℝ)) ^ pPlus * criticalA r)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right
                ((Nat.cast_le.mpr (Finset.card_le_card hsub_k)).trans (card_shell_supDist_le x hk1))
                (by positivity)
          _ = (C₀_dens / (ϱ_rel * (r : ℝ)) ^ 3) * (26 * C_c ^ 2 * criticalA r) *
                ((r : ℝ) ^ pPlus * (k : ℝ) ^ (2 - pPlus)) := by
              rw [Real.div_rpow hr_pos.le hk_pos.le, div_eq_mul_inv ((r : ℝ) ^ pPlus),
                ← Real.rpow_neg hk_pos.le]
              have hk2 : (k : ℝ) ^ (2 : ℕ) * (k : ℝ) ^ (-pPlus) = (k : ℝ) ^ (2 - pPlus) := by
                rw [← Real.rpow_natCast, ← Real.rpow_add hk_pos]; congr 1
              calc (26 * (k : ℝ) ^ 2) * ((C₀_dens / (ϱ_rel * (r : ℝ)) ^ 3) *
                      (C_c ^ 2 * ((r : ℝ) ^ pPlus * (k : ℝ) ^ (-pPlus)) * criticalA r))
                  = (C₀_dens / (ϱ_rel * (r : ℝ)) ^ 3) * (26 * C_c ^ 2 * criticalA r) *
                      ((r : ℝ) ^ pPlus * ((k : ℝ) ^ (2 : ℕ) * (k : ℝ) ^ (-pPlus))) := by ring
                _ = _ := by rw [hk2]
          _ ≤ (C₀_dens / (ϱ_rel * (r : ℝ)) ^ 3) * (26 * C_c ^ 2 * criticalA r) *
                ((r : ℝ) ^ pPlus * (r : ℝ) ^ (2 - pPlus)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow hk_pos.le (Nat.cast_le.mpr hkr) (by linarith))
                  (by positivity))
                (by positivity)
          _ = (C₀_dens / (ϱ_rel * (r : ℝ)) ^ 3) * (26 * C_c ^ 2 * (r : ℝ) ^ 2 * criticalA r) := by
              rw [← Real.rpow_add hr_pos, show pPlus + (2 - pPlus) = ((2 : ℕ) : ℝ) by push_cast; ring,
                Real.rpow_natCast]; ring
      have hcard_Icc : ((Finset.Icc 1 r).card : ℝ) = (r : ℝ) := by
        rw [Nat.card_Icc]; exact_mod_cast (by omega : r + 1 - 1 = r)
      calc ∑ k ∈ Finset.Icc 1 r, ∑ y ∈ S1.filter (fun y => supDist y x = k), w y * criticalPair x y
          ≤ ∑ _k ∈ Finset.Icc 1 r,
              (C₀_dens / (ϱ_rel * (r : ℝ)) ^ 3) * (26 * C_c ^ 2 * (r : ℝ) ^ 2 * criticalA r) :=
            Finset.sum_le_sum hshell
        _ = (r : ℝ) * ((C₀_dens / (ϱ_rel * (r : ℝ)) ^ 3) * (26 * C_c ^ 2 * (r : ℝ) ^ 2 * criticalA r)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_Icc]
        _ = 26 * C₀_dens * C_c ^ 2 * (ϱ_rel ^ 3)⁻¹ * criticalA r := by
            field_simp [hϱ_pos.ne', hr_pos.ne']
        _ = 26 * C₀_dens * C_c ^ 2 * H ^ (3 / 200 : ℝ) * criticalA r := by rw [hϱ_inv3]
    calc ∑ y ∈ S, w y * criticalPair x y
        ≤ C₀_dens * (C_c / criticalA 1) * H ^ (3 / 200 : ℝ) * criticalA r +
          26 * C₀_dens * C_c ^ 2 * H ^ (3 / 200 : ℝ) * criticalA r :=
          hsplit.trans (add_le_add hS0 hS1)
      _ = C_tot * H ^ (3 / 200 : ℝ) * criticalA r := by dsimp [C_tot]; ring
  have hsum_xy :
      (∑ x ∈ closedCube z R_100, ∑ y ∈ closedCube z R_100, w x * w y * criticalPair x y) ≤
      C_tot * H ^ (3 / 200 : ℝ) * criticalA r := by
    calc ∑ x ∈ closedCube z R_100, ∑ y ∈ closedCube z R_100, w x * w y * criticalPair x y
        = ∑ x ∈ closedCube z R_100, w x * (∑ y ∈ closedCube z R_100, w y * criticalPair x y) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
      _ ≤ ∑ x ∈ closedCube z R_100, w x * (C_tot * H ^ (3 / 200 : ℝ) * criticalA r) :=
          Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hone_x x hx) (hw_nn x)
      _ = (∑ x ∈ closedCube z R_100, w x) * (C_tot * H ^ (3 / 200 : ℝ) * criticalA r) :=
          (Finset.sum_mul _ _ _).symm
      _ = C_tot * H ^ (3 / 200 : ℝ) * criticalA r := by rw [hw_sum, one_mul]
  have hC_le_Hhalf : C_tot ≤ H ^ (1 / 2 : ℝ) := by
    have hsq : C_tot ^ 2 ≤ H := (le_max_right _ _).trans hH_ge
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_sq hC_tot_pos.le).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hH_pow_le : H ^ (3 / 200 : ℝ) ≤ H ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hH_ge1 (by norm_num)
  have hprod_le_H : C_tot * H ^ (3 / 200 : ℝ) ≤ H := by
    calc C_tot * H ^ (3 / 200 : ℝ)
        ≤ H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ) :=
          mul_le_mul hC_le_Hhalf hH_pow_le (by positivity) (by positivity)
      _ = H ^ ((1 / 2 : ℝ) + (1 / 2 : ℝ)) := (Real.rpow_add hH_pos _ _).symm
      _ = H := by norm_num
  exact hsum_xy.trans (mul_le_mul_of_nonneg_right hprod_le_H hAr_pos.le)

set_option maxHeartbeats 4000000 in
/-- **Proposition A.9 (`order:join`, version 3 TeX lines 746–765):**
Direct specialization of **Theorem A.1 (`thm_A_1_join_one`)** and **Theorem A.2 (`thm_A_2_join_two`)**
with `ε = 1 / 300`, `P = q`, `C₁ = 2`, and `K₀ ≥ max 1000 (max C₂_1 C₂_2 + 10)`:
both parts (1) and (2) hold for every `F : FiniteGraph V` intact at `z`
(`IsHomogeneousInCube F ι β z (K₀ * r)`), `ϱ_rel = H ^ (-1/200)`, and every probability `η` on
pairs in `closedCube z ⌊100 * ϱ_rel * r⌋₊` whose marginals have density `≤ C₀_dens / (ϱ_rel * r)^3`. -/
theorem prop_A_9_order_join {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hPrior : AppAPriorPaperCitations Δ E δ) :
    ∃ (c₀_join : ℝ) (K₀ : ℕ), 0 < c₀_join ∧ 1000 ≤ K₀ ∧
      ∀ (q C₀_dens : ℝ), 1 ≤ q → 0 < C₀_dens →
        ∃ (C_join C₅ H₀ : ℝ), 0 < C_join ∧ 2 ≤ C₅ ∧ 2 ≤ H₀ ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            let N := firstExcessScale β δ
            ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V) (ι : Site → Option V)
              (z z' : Site) (vz vz' : V) (r : ℕ) (H : ℝ),
              H₀ ≤ H → H ^ C₅ ≤ (r : ℝ) → (r : ℝ) ≤ c₀_join * (N : ℝ) →
              Adjacent z z' →
              IsHomogeneousInCube F ι β z (K₀ * r) →
              ι z = some vz → ι z' = some vz' →
              let ϱ_rel : ℝ := H ^ (-(1 / 200 : ℝ))
              let R_100 : ℕ := ⌊100 * ϱ_rel * (r : ℝ)⌋₊
              ∀ (η : Site → Site → ℝ),
                (∀ x y, 0 ≤ η x y) →
                (∀ x y, η x y ≠ 0 → x ∈ closedCube z R_100 ∧ y ∈ closedCube z R_100) →
                (∑ x ∈ closedCube z R_100, ∑ y ∈ closedCube z R_100, η x y = 1) →
                let η₁ : Site → ℝ := fun x => ∑ y ∈ closedCube z R_100, η x y
                let η₂ : Site → ℝ := fun y => ∑ x ∈ closedCube z R_100, η x y
                (∀ x ∈ closedCube z R_100, η₁ x ≤ C₀_dens / (ϱ_rel * (r : ℝ)) ^ 3) →
                (∀ y ∈ closedCube z R_100, η₂ y ≤ C₀_dens / (ϱ_rel * (r : ℝ)) ^ 3) →
                let X_η : (V → Bool) → ℝ := fun σ =>
                  ∑ x ∈ closedCube z R_100, ∑ y ∈ closedCube z R_100,
                    η x y *
                      match ι x, ι y with
                      | some vx, some vy => spin (σ vx) * spin (σ vy)
                      | _, _ => 0
                -- Part (1): two finite measures `α, α' ≥ 0` outside `Q_{10 r}(z)` satisfying floor `(A.9)`
                (∀ (α α' : V → ℝ),
                  (∀ a, 0 ≤ α a) → (∀ a, 0 ≤ α' a) →
                  (∀ x ∈ closedCube z (10 * r), ∀ a, ι x = some a → α a = 0 ∧ α' a = 0) →
                  let V_z : V → ℝ := embeddedUniform ι (closedCube z r)
                  let n_α : ℝ := F.pairMeasure V_z α
                  let n_α' : ℝ := F.pairMeasure V_z α'
                  H ^ (-(2 : ℝ)) * √(criticalA r) * √(F.expect (fun σ => linearSpin α σ ^ 2)) ≤ n_α →
                  H ^ (-(2 : ℝ)) * √(criticalA r) * √(F.expect (fun σ => linearSpin α' σ ^ 2)) ≤ n_α' →
                  F.cov (fun σ => linearSpin α σ * linearSpin α' σ) X_η ≤
                    C_join * (criticalA r / bondNorm (r : ℝ)) *
                      F.cov (fun σ => linearSpin α σ * linearSpin α' σ)
                        (fun σ => spin (σ vz) * spin (σ vz')) +
                    H ^ (-q) * n_α * n_α') ∧
                -- Part (2): two vertices `s, g` outside `Q_{10 r}(z)` taking both relative signs
                (∀ (s g : V),
                  (∀ x ∈ closedCube z (10 * r), ι x ≠ some s ∧ ι x ≠ some g) →
                  0 < signMatchProb F s g → signMatchProb F s g < 1 →
                  let Δ_F (f : (V → Bool) → ℝ) : ℝ :=
                    F.condMeanSign s g true f - F.condMeanSign s g false f
                  Δ_F X_η ≤
                    C_join * (criticalA r / bondNorm (r : ℝ)) *
                      Δ_F (fun σ => spin (σ vz) * spin (σ vz')) +
                    H ^ (-q) * criticalA r) := by
  obtain ⟨c₀_1, C₂_1, hc₀_1, hC₂_1, hThm1⟩ := thm_A_1_join_one h hPrior
  obtain ⟨c₀_2, C₂_2, hc₀_2, hC₂_2, hThm2⟩ := thm_A_2_join_two h hPrior
  let c₀_join : ℝ := min c₀_1 c₀_2
  let K₀ : ℕ := max 1000 (max C₂_1 C₂_2 + 10)
  refine ⟨c₀_join, K₀, lt_min hc₀_1 hc₀_2, le_max_left _ _, ?_⟩
  intro q C₀_dens hq1 hC₀
  obtain ⟨C_1, C₅_1, H₀_1, hC_1, hC₅_1, hH₀_1, hev1⟩ :=
    hThm1 (1 / 300 : ℝ) q 2 (by norm_num) (by norm_num) hq1 (by norm_num)
  obtain ⟨C_2, C₅_2, H₀_2, hC_2, hC₅_2, hH₀_2, hev2⟩ :=
    hThm2 (1 / 300 : ℝ) q 2 (by norm_num) (by norm_num) hq1 (by norm_num)
  obtain ⟨H_crit, _, hcrit_energy⟩ :=
    criticalPair_marginal_energy_le_H_criticalA h.critical hC₀
  let C_join : ℝ := max C_1 C_2
  let C₅ : ℝ := max 2 (max C₅_1 C₅_2)
  let H₀ : ℝ := max (max H₀_1 H₀_2) (max H_crit ((200 : ℝ) ^ (600 : ℝ)))
  refine ⟨C_join, C₅, H₀, lt_of_lt_of_le hC_1 (le_max_left _ _), le_max_left _ _,
    hH₀_1.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  filter_upwards [hev1, hev2] with β hβ1 hβ2
  intro N V _ _ F ι z z' vz vz' r H hH_ge hHr hr_N hadj hHom_K0 hιz hιz' ϱ_rel R_100
    η hη_nn hη_supp hη_sum η₁ η₂ hη₁_dens hη₂_dens X_η
  have hH_ge2 : 2 ≤ H := (hH₀_1.trans ((le_max_left _ _).trans (le_max_left _ _))).trans hH_ge
  have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_two hH_ge2
  have hH_ge1 : 1 ≤ H := by linarith
  have hC₅_ge2 : 2 ≤ C₅ := le_max_left _ _
  have hr_ge_H2 : H ^ (2 : ℝ) ≤ (r : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hH_ge1 hC₅_ge2).trans hHr
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ (r : ℝ) :=
      (Real.one_le_rpow hH_ge1 (by norm_num : (0 : ℝ) ≤ 2)).trans hr_ge_H2
    exact_mod_cast this
  have hH_200 : (200 : ℝ) ^ (600 : ℝ) ≤ H :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hH_ge
  have hH_1_600 : (200 : ℝ) ≤ H ^ (1 / 600 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hH_200 (by norm_num : (0 : ℝ) ≤ 1 / 600)
    rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 200),
      show (600 : ℝ) * (1 / 600 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
  have h100_le_300 : 100 * ϱ_rel ≤ H ^ (-(1 / 300 : ℝ)) := by
    have h100_le : (100 : ℝ) ≤ H ^ (1 / 600 : ℝ) := by linarith
    calc 100 * ϱ_rel
        ≤ H ^ (1 / 600 : ℝ) * H ^ (-(1 / 200 : ℝ)) :=
          mul_le_mul_of_nonneg_right h100_le (Real.rpow_nonneg hH_pos.le _)
      _ = H ^ ((1 / 600 : ℝ) + -(1 / 200 : ℝ)) := (Real.rpow_add hH_pos _ _).symm
      _ = H ^ (-(1 / 300 : ℝ)) := by norm_num
  let ϱ_thm : ℕ := ⌊(r : ℝ) * H ^ (-(1 / 300 : ℝ))⌋₊
  have hR100_le_ϱthm : R_100 ≤ ϱ_thm := by
    refine Nat.floor_mono ?_
    calc 100 * ϱ_rel * (r : ℝ)
        = (r : ℝ) * (100 * ϱ_rel) := by ring
      _ ≤ (r : ℝ) * H ^ (-(1 / 300 : ℝ)) :=
          mul_le_mul_of_nonneg_left h100_le_300 (Nat.cast_nonneg r)
  have h2R100_le_r : 2 * R_100 ≤ r := by
    have h200_le : 200 * ϱ_rel ≤ 1 := by
      have h200_pow : (200 : ℝ) ≤ H ^ (1 / 200 : ℝ) :=
        hH_1_600.trans (Real.rpow_le_rpow_of_exponent_le hH_ge1 (by norm_num))
      have hm := mul_le_mul_of_nonneg_right h200_pow (Real.rpow_nonneg hH_pos.le (-(1 / 200 : ℝ)))
      rwa [← Real.rpow_add hH_pos, show (1 / 200 : ℝ) + -(1 / 200 : ℝ) = 0 by norm_num,
        Real.rpow_zero] at hm
    have hreal : ((2 * R_100 : ℕ) : ℝ) ≤ (r : ℝ) := by
      push_cast
      have hfl : (R_100 : ℝ) ≤ 100 * ϱ_rel * (r : ℝ) := Nat.floor_le (by positivity)
      calc (2 : ℝ) * (R_100 : ℝ)
          ≤ 2 * (100 * ϱ_rel * (r : ℝ)) := mul_le_mul_of_nonneg_left hfl zero_le_two
        _ = (200 * ϱ_rel) * (r : ℝ) := by ring
        _ ≤ 1 * (r : ℝ) := mul_le_mul_of_nonneg_right h200_le (Nat.cast_nonneg r)
        _ = (r : ℝ) := one_mul _
    exact_mod_cast hreal
  have hsub_ϱ : closedCube z R_100 ⊆ closedCube z ϱ_thm :=
    AppA1Local261GProof.closedCube_mono z hR100_le_ϱthm
  have hη_supp_thm : ∀ x y, η x y ≠ 0 → x ∈ closedCube z ϱ_thm ∧ y ∈ closedCube z ϱ_thm :=
    fun x y hne => ⟨hsub_ϱ (hη_supp x y hne).1, hsub_ϱ (hη_supp x y hne).2⟩
  have hsum_y_eq : ∀ x, ∑ y ∈ closedCube z ϱ_thm, η x y = η₁ x := fun x =>
    (Finset.sum_subset hsub_ϱ fun y _ hy_not => by
      by_contra hne; exact hy_not (hη_supp x y hne).2).symm
  have hsum_x_eq : ∀ y, ∑ x ∈ closedCube z ϱ_thm, η x y = η₂ y := fun y =>
    (Finset.sum_subset hsub_ϱ fun x _ hx_not => by
      by_contra hne; exact hx_not (hη_supp x y hne).1).symm
  have hη_sum_thm : ∑ x ∈ closedCube z ϱ_thm, ∑ y ∈ closedCube z ϱ_thm, η x y = 1 := by
    simp_rw [hsum_y_eq]
    rw [← Finset.sum_subset hsub_ϱ]
    · exact hη_sum
    · intro x _ hx_not
      exact Finset.sum_eq_zero fun y _ => by
        by_contra hne; exact hx_not (hη_supp x y hne).1
  have hX_eq :
      (fun σ : V → Bool =>
        ∑ x ∈ closedCube z ϱ_thm, ∑ y ∈ closedCube z ϱ_thm,
          η x y *
            match ι x, ι y with
            | some vx, some vy => spin (σ vx) * spin (σ vy)
            | _, _ => 0) = X_η := by
    funext σ
    dsimp [X_η]
    have hinner : ∀ x,
        (∑ y ∈ closedCube z ϱ_thm, η x y *
          match ι x, ι y with | some vx, some vy => spin (σ vx) * spin (σ vy) | _, _ => 0) =
        (∑ y ∈ closedCube z R_100, η x y *
          match ι x, ι y with | some vx, some vy => spin (σ vx) * spin (σ vy) | _, _ => 0) :=
      fun x => (Finset.sum_subset hsub_ϱ fun y _ hy_not => by
        have h0 : η x y = 0 := by by_contra hne; exact hy_not (hη_supp x y hne).2
        rw [h0, zero_mul]).symm
    simp_rw [hinner]
    refine (Finset.sum_subset hsub_ϱ fun x _ hx_not => ?_).symm
    exact Finset.sum_eq_zero fun y _ => by
      have h0 : η x y = 0 := by by_contra hne; exact hx_not (hη_supp x y hne).1
      rw [h0, zero_mul]
  have hH_crit_le : H_crit ≤ H := ((le_max_left _ _).trans (le_max_right _ _)).trans hH_ge
  have hH_le_H2 : H ≤ H ^ (2 : ℝ) := by
    calc H = H ^ (1 : ℝ) := (Real.rpow_one H).symm
      _ ≤ H ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hH_ge1 one_le_two
  have hAr_nn : 0 ≤ criticalA r := (h.critical.criticalA_pos r).le
  have hη₁_sum : ∑ x ∈ closedCube z R_100, η₁ x = 1 := hη_sum
  have hη₂_sum : ∑ y ∈ closedCube z R_100, η₂ y = 1 := by
    dsimp [η₂]; rw [Finset.sum_comm]; exact hη_sum
  have hη₁_nn : ∀ x, 0 ≤ η₁ x := fun x => Finset.sum_nonneg fun y _ => hη_nn x y
  have hη₂_nn : ∀ y, 0 ≤ η₂ y := fun y => Finset.sum_nonneg fun x _ => hη_nn x y
  have hE₁ :
      (∑ x ∈ closedCube z ϱ_thm, ∑ y ∈ closedCube z ϱ_thm,
        (∑ y' ∈ closedCube z ϱ_thm, η x y') * (∑ y' ∈ closedCube z ϱ_thm, η y y') *
          criticalPair x y) ≤ H ^ (2 : ℝ) * criticalA r := by
    simp_rw [hsum_y_eq]
    have h1 :
        (∑ x ∈ closedCube z ϱ_thm, ∑ y ∈ closedCube z ϱ_thm, η₁ x * η₁ y * criticalPair x y) =
        (∑ x ∈ closedCube z R_100, ∑ y ∈ closedCube z R_100, η₁ x * η₁ y * criticalPair x y) := by
      have hinner : ∀ x,
          (∑ y ∈ closedCube z ϱ_thm, η₁ x * η₁ y * criticalPair x y) =
          (∑ y ∈ closedCube z R_100, η₁ x * η₁ y * criticalPair x y) := fun x =>
        (Finset.sum_subset hsub_ϱ fun y _ hy_not => by
          have hy0 : η₁ y = 0 := Finset.sum_eq_zero fun y' _ => by
            by_contra hne; exact hy_not (hη_supp y y' hne).1
          rw [hy0, mul_zero, zero_mul]).symm
      simp_rw [hinner]
      refine (Finset.sum_subset hsub_ϱ fun x _ hx_not => ?_).symm
      have hx0 : η₁ x = 0 := Finset.sum_eq_zero fun y' _ => by
        by_contra hne; exact hx_not (hη_supp x y' hne).1
      exact Finset.sum_eq_zero fun _ _ => by rw [hx0, zero_mul, zero_mul]
    rw [h1]
    exact (hcrit_energy z r R_100 H η₁ hr1 h2R100_le_r hH_crit_le hη₁_nn hη₁_sum hη₁_dens).trans
      (mul_le_mul_of_nonneg_right hH_le_H2 hAr_nn)
  have hE₂ :
      (∑ x ∈ closedCube z ϱ_thm, ∑ y ∈ closedCube z ϱ_thm,
        (∑ x' ∈ closedCube z ϱ_thm, η x' x) * (∑ x' ∈ closedCube z ϱ_thm, η x' y) *
          criticalPair x y) ≤ H ^ (2 : ℝ) * criticalA r := by
    simp_rw [hsum_x_eq]
    have h1 :
        (∑ x ∈ closedCube z ϱ_thm, ∑ y ∈ closedCube z ϱ_thm, η₂ x * η₂ y * criticalPair x y) =
        (∑ x ∈ closedCube z R_100, ∑ y ∈ closedCube z R_100, η₂ x * η₂ y * criticalPair x y) := by
      have hinner : ∀ x,
          (∑ y ∈ closedCube z ϱ_thm, η₂ x * η₂ y * criticalPair x y) =
          (∑ y ∈ closedCube z R_100, η₂ x * η₂ y * criticalPair x y) := fun x =>
        (Finset.sum_subset hsub_ϱ fun y _ hy_not => by
          have hy0 : η₂ y = 0 := Finset.sum_eq_zero fun x' _ => by
            by_contra hne; exact hy_not (hη_supp x' y hne).2
          rw [hy0, mul_zero, zero_mul]).symm
      simp_rw [hinner]
      refine (Finset.sum_subset hsub_ϱ fun x _ hx_not => ?_).symm
      have hx0 : η₂ x = 0 := Finset.sum_eq_zero fun x' _ => by
        by_contra hne; exact hx_not (hη_supp x' x hne).2
      exact Finset.sum_eq_zero fun _ _ => by rw [hx0, zero_mul, zero_mul]
    rw [h1]
    exact (hcrit_energy z r R_100 H η₂ hr1 h2R100_le_r hH_crit_le hη₂_nn hη₂_sum hη₂_dens).trans
      (mul_le_mul_of_nonneg_right hH_le_H2 hAr_nn)
  have hHom1 : IsHomogeneousInCube F ι β z (C₂_1 * r) := by
    have hC2_le : C₂_1 ≤ K₀ :=
      ((le_max_left C₂_1 C₂_2).trans (Nat.le_add_right _ 10)).trans (le_max_right _ _)
    exact isHomogeneousInCube_mono (Nat.mul_le_mul hC₂_1 hr1)
      (AppA1Local261GProof.closedCube_mono z (Nat.mul_le_mul_right r hC2_le)) hHom_K0
  have hHom2 : IsHomogeneousInCube F ι β z (C₂_2 * r) := by
    have hC2_le : C₂_2 ≤ K₀ :=
      ((le_max_right C₂_1 C₂_2).trans (Nat.le_add_right _ 10)).trans (le_max_right _ _)
    exact isHomogeneousInCube_mono (Nat.mul_le_mul hC₂_2 hr1)
      (AppA1Local261GProof.closedCube_mono z (Nat.mul_le_mul_right r hC2_le)) hHom_K0
  have hsub_2r : closedCube z (2 * r) ⊆ closedCube z (10 * r) :=
    AppA1Local261GProof.closedCube_mono z (by omega)
  have hd_pos : 0 < bondNorm (r : ℝ) := h.critical.bondNorm_pos (r : ℝ) (by exact_mod_cast hr1)
  obtain ⟨rc⟩ := h.appA1.exists_rc_model F
  constructor
  · -- Part (1): deduce from `thm_A_1_join_one`
    intro α α' hα_nn hα'_nn hα_out V_z n_α n_α' hfl_α hfl_α'
    have hcov_nn : 0 ≤ F.cov (fun σ => linearSpin α σ * linearSpin α' σ)
        (fun σ => spin (σ vz) * spin (σ vz')) := by
      let η_e (u w : V) : ℝ := if u = vz ∧ w = vz' then 1 else 0
      have hBe_sum : (fun σ : V → Bool => spin (σ vz) * spin (σ vz')) =
          (fun σ => ∑ u : V, ∑ w : V, η_e u w * (spin (σ u) * spin (σ w))) := by
        funext σ
        rw [Finset.sum_eq_single vz (fun u _ hu => Finset.sum_eq_zero fun w _ => by simp [η_e, hu])
          (fun h0 => absurd (Finset.mem_univ _) h0)]
        rw [Finset.sum_eq_single vz' (fun w _ hw => by simp [η_e, hw])
          (fun h0 => absurd (Finset.mem_univ _) h0)]
        simp [η_e]
      rw [hBe_sum, switching_cov_bilinear rc η_e α α']
      exact add_nonneg
        (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ =>
          Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
            mul_nonneg (mul_nonneg (mul_nonneg (by dsimp [η_e]; split_ifs <;> positivity) (hα_nn a))
              (hα'_nn b)) (rc_M_bounds rc u a w b).1)
        (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ =>
          Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
            mul_nonneg (mul_nonneg (mul_nonneg (by dsimp [η_e]; split_ifs <;> positivity) (hα'_nn a))
              (hα_nn b)) (rc_M_bounds rc u a w b).1)
    have h1 := hβ1 F ι z z' vz vz' r H
      (((le_max_left _ _).trans (le_max_left _ _)).trans hH_ge)
      ((Real.rpow_le_rpow_of_exponent_le hH_ge1
        ((le_max_left _ _).trans (le_max_right _ _))).trans hHr)
      (hr_N.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg N)))
      hadj hHom1 hιz hιz' η hη_nn hη_supp_thm hη_sum_thm hE₁ hE₂
      α α' hα_nn hα'_nn (fun x hx a hιa => hα_out x (hsub_2r hx) a hιa) hfl_α hfl_α'
    change F.cov (fun σ => linearSpin α σ * linearSpin α' σ)
        (fun σ : V → Bool =>
          ∑ x ∈ closedCube z ϱ_thm, ∑ y ∈ closedCube z ϱ_thm,
            η x y *
              match ι x, ι y with
              | some vx, some vy => spin (σ vx) * spin (σ vy)
              | _, _ => 0) ≤
      C_1 * (criticalA r / bondNorm (r : ℝ)) *
        F.cov (fun σ => linearSpin α σ * linearSpin α' σ)
          (fun σ => spin (σ vz) * spin (σ vz')) +
      H ^ (-q) * n_α * n_α' at h1
    rw [hX_eq] at h1
    refine h1.trans (add_le_add ?_ le_rfl)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C_1 C_2) (div_nonneg hAr_nn hd_pos.le))
      hcov_nn
  · -- Part (2): deduce from `thm_A_2_join_two`
    intro s g hsg_out hp0 hp1 Δ_F
    have hdelta_nn : 0 ≤ Δ_F (fun σ => spin (σ vz) * spin (σ vz')) := by
      have hcov_eq := cov_spin_pair_eq_two_p_one_sub_p_delta F s g
        (fun σ => spin (σ vz) * spin (σ vz')) hp0 hp1
      dsimp only at hcov_eq
      have hcov_nn : 0 ≤ F.cov (fun σ => spin (σ s) * spin (σ g))
          (fun σ => spin (σ vz) * spin (σ vz')) :=
        finiteGraph_cov_pair_nonneg rc s g vz vz'
      rw [hcov_eq] at hcov_nn
      have hp_pos : 0 < 2 * signMatchProb F s g * (1 - signMatchProb F s g) :=
        mul_pos (mul_pos zero_lt_two hp0) (sub_pos.mpr hp1)
      exact nonneg_of_mul_nonneg_right hcov_nn hp_pos
    have h2 := hβ2 F ι z z' vz vz' r H
      (((le_max_right _ _).trans (le_max_left _ _)).trans hH_ge)
      ((Real.rpow_le_rpow_of_exponent_le hH_ge1
        ((le_max_right _ _).trans (le_max_right _ _))).trans hHr)
      (hr_N.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg N)))
      hadj hHom2 hιz hιz' η hη_nn hη_supp_thm hη_sum_thm hE₁ hE₂
      s g (fun x hx => hsg_out x (hsub_2r hx)) hp0 hp1
    change Δ_F (fun σ : V → Bool =>
        ∑ x ∈ closedCube z ϱ_thm, ∑ y ∈ closedCube z ϱ_thm,
          η x y *
            match ι x, ι y with
            | some vx, some vy => spin (σ vx) * spin (σ vy)
            | _, _ => 0) ≤
      C_2 * (criticalA r / bondNorm (r : ℝ)) *
        Δ_F (fun σ => spin (σ vz) * spin (σ vz')) +
      H ^ (-q) * criticalA r at h2
    rw [hX_eq] at h2
    refine h2.trans (add_le_add ?_ le_rfl)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right C_1 C_2) (div_nonneg hAr_nn hd_pos.le))
      hdelta_nn

end IsingOrderedGap.AppAFull
