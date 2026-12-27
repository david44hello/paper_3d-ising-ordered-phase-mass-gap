-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.AppB_TiltPropB7

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped BigOperators ENNReal

namespace IsingOrderedGap.AppBTiltFinish

open IsingOrderedGap.AppBTiltPropB7

section HelperBounds

/-- Surface shell cardinality bound: for `1 ≤ s`, the number of lattice sites at exact `ℓ∞`
distance `s` from `x` is at most `26 * s^2`. -/
theorem sphere_card_le (x : Site) {s : ℕ} (hs : 1 ≤ s) :
    ((closedCube x s \ closedCube x (s - 1)).card : ℝ) ≤ 26 * (s : ℝ) ^ 2 := by
  have hsub : closedCube x (s - 1) ⊆ closedCube x s :=
    AppA1Local261GProof.closedCube_mono x (Nat.sub_le s 1)
  have hcard : (closedCube x s \ closedCube x (s - 1)).card =
      (2 * s + 1) ^ 3 - (2 * (s - 1) + 1) ^ 3 := by
    rw [Finset.card_sdiff_of_subset hsub, card_closedCube, card_closedCube]
  have hnat : (2 * s + 1) ^ 3 - (2 * (s - 1) + 1) ^ 3 ≤ 26 * s ^ 2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs
    have h1 : 1 + m - 1 = m := by omega
    rw [h1]
    exact Nat.sub_le_of_le_add (by nlinarith)
  have hle : (closedCube x s \ closedCube x (s - 1)).card ≤ 26 * s ^ 2 := by omega
  exact_mod_cast hle

/-- Sum of `1 / supDist` squared over `closedCube w R \ closedCube w (m₀ - 1)` is bounded by
`26 * R` (since each spherical shell of radius `s` has `≤ 26 s^2` points!). -/
theorem sum_inv_supDist_sq_le_of_sphere (w : Site) {R : ℕ} {S : Finset Site}
    (hS_sub : S ⊆ closedCube w R) (hS_pos : ∀ y ∈ S, 1 ≤ supDist w y) :
    (∑ y ∈ S, ((supDist w y : ℝ) ^ 2)⁻¹) ≤ 26 * (R : ℝ) := by
  have hsplit : ∀ y ∈ S, supDist w y ∈ Finset.Icc 1 R := by
    intro y hy
    refine Finset.mem_Icc.mpr ⟨hS_pos y hy, ?_⟩
    rw [supDist_symm]
    exact (mem_closedCube_iff_supDist w y R).mp (hS_sub hy)
  calc (∑ y ∈ S, ((supDist w y : ℝ) ^ 2)⁻¹)
      = ∑ s ∈ S.image (fun y => supDist w y),
          (S.filter (fun y => supDist w y = s)).card • (((s : ℝ) ^ 2)⁻¹) :=
        Finset.sum_comp (fun s : ℕ => ((s : ℝ) ^ 2)⁻¹) (fun y => supDist w y)
    _ ≤ ∑ s ∈ S.image (fun y => supDist w y), (26 : ℝ) := by
        refine Finset.sum_le_sum fun s hs => ?_
        obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hs
        have hs1 : 1 ≤ supDist w y₀ := hS_pos y₀ hy₀
        have hs_pos : (0 : ℝ) < (supDist w y₀ : ℝ) := Nat.cast_pos.mpr hs1
        have hsub_sph : S.filter (fun y => supDist w y = supDist w y₀) ⊆
            closedCube w (supDist w y₀) \ closedCube w (supDist w y₀ - 1) := by
          intro y hy
          have hdy : supDist w y = supDist w y₀ := (Finset.mem_filter.mp hy).2
          rw [supDist_symm] at hdy
          refine Finset.mem_sdiff.mpr ⟨(mem_closedCube_iff_supDist w y _).mpr hdy.le, fun hmem => ?_⟩
          have := (mem_closedCube_iff_supDist w y _).mp hmem
          omega
        have hcard : ((S.filter (fun y => supDist w y = supDist w y₀)).card : ℝ) ≤
            26 * (supDist w y₀ : ℝ) ^ 2 :=
          (Nat.cast_le.mpr (Finset.card_le_card hsub_sph)).trans (sphere_card_le w hs1)
        rw [nsmul_eq_mul]
        calc ((S.filter (fun y => supDist w y = supDist w y₀)).card : ℝ) *
              ((supDist w y₀ : ℝ) ^ 2)⁻¹
            ≤ (26 * (supDist w y₀ : ℝ) ^ 2) * ((supDist w y₀ : ℝ) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = 26 := by field_simp [hs_pos.ne']
    _ = ((S.image (fun y => supDist w y)).card : ℝ) * 26 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (R : ℝ) * 26 := by
        refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
        have hsub_Icc : S.image (fun y => supDist w y) ⊆ Finset.Icc 1 R := by
          intro s hs
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hs
          exact hsplit y hy
        have hc := Finset.card_le_card hsub_Icc
        rw [Nat.card_Icc] at hc
        have : (S.image (fun y => supDist w y)).card ≤ R := by omega
        exact_mod_cast this
    _ = 26 * (R : ℝ) := by ring

/-- Critical pair energy bound for the uniform probability measure on a cube `closedCube x₀ b`
contained in `closedCube z₀ ϱ`: bounds `∑_{x,y} η₁(x) η₁(y) G_c(x, y)` by
`C_en * (r_sub / b)^(3/2) * criticalA r_sub` (plus the diagonal term `b^(-3)`). -/
theorem cube_uniform_critical_energy_le {C_crit C_A : ℝ} {r_sub b ϱ : ℕ}
    (hC_crit : 1 ≤ C_crit) (hC_A : 0 < C_A)
    (hb1 : 1 ≤ b) (h2b_le : 2 * b ≤ r_sub)
    (hA_pos : ∀ s : ℕ, 0 < criticalA s)
    (hcrit_pair : ∀ x y : Site, x ≠ y → criticalPair x y ≤ C_crit * criticalA (supDist x y))
    (hA_pow : ∀ s : ℕ, 1 ≤ s → s ≤ r_sub →
      criticalA s / criticalA r_sub ≤ C_A * ((r_sub : ℝ) / (s : ℝ)) ^ (3 / 2 : ℝ))
    {z₀ x₀ : Site} (hsub : closedCube x₀ b ⊆ closedCube z₀ ϱ) :
    let Q := closedCube x₀ b
    let η₁ : Site → ℝ := fun x => if x ∈ Q then (Q.card : ℝ)⁻¹ else 0
    (∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ, η₁ x * η₁ y * criticalPair x y) ≤
      (C_A / criticalA 1 + 80 * C_crit * C_A) *
        ((r_sub : ℝ) / (b : ℝ)) ^ (3 / 2 : ℝ) * criticalA r_sub := by
  intro Q η₁
  have hr_sub1 : 1 ≤ r_sub := by omega
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
  have hr_pos : (0 : ℝ) < (r_sub : ℝ) := Nat.cast_pos.mpr hr_sub1
  have hAr_pos : 0 < criticalA r_sub := hA_pos r_sub
  have hA1_pos : 0 < criticalA 1 := hA_pos 1
  have hQ_card_eq : (Q.card : ℝ) = (2 * (b : ℝ) + 1) ^ 3 := by
    dsimp [Q]; rw [card_closedCube]; push_cast; rfl
  have hQ_card_ge : (b : ℝ) ^ 3 ≤ (Q.card : ℝ) := by
    rw [hQ_card_eq]
    have : (b : ℝ) ≤ 2 * (b : ℝ) + 1 := by linarith
    exact pow_le_pow_left₀ hb_pos.le this 3
  have hQ_pos : (0 : ℝ) < (Q.card : ℝ) := lt_of_lt_of_le (pow_pos hb_pos 3) hQ_card_ge
  -- Restrict both sums from `closedCube z₀ ϱ` to `Q`:
  have hrestrict :
      (∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ, η₁ x * η₁ y * criticalPair x y) =
      (Q.card : ℝ)⁻¹ * (∑ x ∈ Q, (Q.card : ℝ)⁻¹ * ∑ y ∈ Q, criticalPair x y) := by
    rw [← Finset.sum_subset hsub (fun x _ hx => Finset.sum_eq_zero fun y _ => by
      dsimp only [η₁]; rw [if_neg hx, zero_mul, zero_mul])]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.sum_subset hsub (fun y _ hy => by
      dsimp only [η₁]; rw [if_neg hy, mul_zero, zero_mul])]
    dsimp only [η₁]; rw [if_pos hx]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [if_pos hy]; ring
  rw [hrestrict]
  -- Bound the inner average for each fixed `x ∈ Q`:
  have hinner : ∀ x ∈ Q,
      (Q.card : ℝ)⁻¹ * ∑ y ∈ Q, criticalPair x y ≤
        (C_A / criticalA 1 + 80 * C_crit * C_A) *
          ((r_sub : ℝ) / (b : ℝ)) ^ (3 / 2 : ℝ) * criticalA r_sub := by
    intro x hx
    rw [← Finset.add_sum_erase Q _ hx, criticalPair_diag, mul_add]
    -- Diagonal term `(Q.card)⁻¹ * 1`:
    have hdiag : (Q.card : ℝ)⁻¹ * 1 ≤
        (C_A / criticalA 1) * ((r_sub : ℝ) / (b : ℝ)) ^ (3 / 2 : ℝ) * criticalA r_sub := by
      have hA1_le : criticalA 1 ≤ C_A * (r_sub : ℝ) ^ (3 / 2 : ℝ) * criticalA r_sub := by
        have h1 := hA_pow 1 le_rfl hr_sub1
        rw [Nat.cast_one, div_one] at h1
        exact (div_le_iff₀ hAr_pos).mp h1
      have h1_le : (1 : ℝ) ≤ (C_A / criticalA 1) * (r_sub : ℝ) ^ (3 / 2 : ℝ) * criticalA r_sub := by
        have hdiv : (1 : ℝ) ≤ (C_A * (r_sub : ℝ) ^ (3 / 2 : ℝ) * criticalA r_sub) / criticalA 1 :=
          (le_div_iff₀ hA1_pos).mpr (by linarith only [hA1_le])
        calc (1 : ℝ) ≤ (C_A * (r_sub : ℝ) ^ (3 / 2 : ℝ) * criticalA r_sub) / criticalA 1 := hdiv
          _ = (C_A / criticalA 1) * (r_sub : ℝ) ^ (3 / 2 : ℝ) * criticalA r_sub := by ring
      have hQ_inv : (Q.card : ℝ)⁻¹ ≤ ((b : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        have hb32 : (b : ℝ) ^ (3 / 2 : ℝ) ≤ (b : ℝ) ^ 3 := by
          rw [← Real.rpow_natCast (b : ℝ) 3]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hb1) (by norm_num)
        exact inv_anti₀ (Real.rpow_pos_of_pos hb_pos _) (hb32.trans hQ_card_ge)
      calc (Q.card : ℝ)⁻¹ * 1
          = (Q.card : ℝ)⁻¹ := mul_one _
        _ ≤ ((b : ℝ) ^ (3 / 2 : ℝ))⁻¹ := hQ_inv
        _ ≤ ((b : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
              ((C_A / criticalA 1) * (r_sub : ℝ) ^ (3 / 2 : ℝ) * criticalA r_sub) :=
            le_mul_of_one_le_right (by positivity) h1_le
        _ = (C_A / criticalA 1) * ((r_sub : ℝ) / (b : ℝ)) ^ (3 / 2 : ℝ) * criticalA r_sub := by
            rw [Real.div_rpow hr_pos.le hb_pos.le]; ring
    -- Off-diagonal sum over `y ∈ Q.erase x` grouped by `s = supDist x y ∈ [1, 2 b]`:
    have hoff : (Q.card : ℝ)⁻¹ * ∑ y ∈ Q.erase x, criticalPair x y ≤
        (80 * C_crit * C_A) * ((r_sub : ℝ) / (b : ℝ)) ^ (3 / 2 : ℝ) * criticalA r_sub := by
      have hpair_ub : ∀ y ∈ Q.erase x,
          criticalPair x y ≤
            (C_crit * C_A * (r_sub : ℝ) ^ (3 / 2 : ℝ) * criticalA r_sub) *
              ((supDist x y : ℝ) ^ (-(3 / 2 : ℝ))) := by
        intro y hy
        have hne : y ≠ x := (Finset.mem_erase.mp hy).1
        have hyQ : y ∈ Q := (Finset.mem_erase.mp hy).2
        have hs1 : 1 ≤ supDist x y := by
          by_contra h0; push_neg at h0
          exact hne ((supDist_eq_zero x y).mp (by omega)).symm
        have hs_le_2b : supDist x y ≤ 2 * b := by
          have h1 := (mem_closedCube_iff_supDist x₀ x b).mp hx
          have h2 := (mem_closedCube_iff_supDist x₀ y b).mp hyQ
          have h3 := supDist_triangle x x₀ y
          rw [supDist_symm x₀ y] at h3; omega
        have hs_le_r : supDist x y ≤ r_sub := hs_le_2b.trans h2b_le
        have hA_s : criticalA (supDist x y) ≤
            C_A * ((r_sub : ℝ) / (supDist x y : ℝ)) ^ (3 / 2 : ℝ) * criticalA r_sub :=
          (div_le_iff₀ hAr_pos).mp (hA_pow (supDist x y) hs1 hs_le_r)
        calc criticalPair x y
            ≤ C_crit * criticalA (supDist x y) := hcrit_pair x y hne.symm
          _ ≤ C_crit * (C_A * ((r_sub : ℝ) / (supDist x y : ℝ)) ^ (3 / 2 : ℝ) * criticalA r_sub) :=
              mul_le_mul_of_nonneg_left hA_s (by linarith)
          _ = (C_crit * C_A * (r_sub : ℝ) ^ (3 / 2 : ℝ) * criticalA r_sub) *
                ((supDist x y : ℝ) ^ (-(3 / 2 : ℝ))) := by
              rw [Real.div_rpow hr_pos.le (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _)]
              ring
      have hsum_s : (∑ y ∈ Q.erase x, (supDist x y : ℝ) ^ (-(3 / 2 : ℝ))) ≤
          80 * (b : ℝ) ^ (3 / 2 : ℝ) := by
        rw [Finset.sum_comp (fun s : ℕ => (s : ℝ) ^ (-(3 / 2 : ℝ))) (fun y => supDist x y)]
        have hterm : ∀ s ∈ (Q.erase x).image (fun y => supDist x y),
            ((Q.erase x).filter (fun y => supDist x y = s)).card • ((s : ℝ) ^ (-(3 / 2 : ℝ))) ≤
              26 * (2 * (b : ℝ)) ^ (1 / 2 : ℝ) := by
          intro s hs
          obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hs
          have hne : y₀ ≠ x := (Finset.mem_erase.mp hy₀).1
          have hy₀Q : y₀ ∈ Q := (Finset.mem_erase.mp hy₀).2
          have hs1 : 1 ≤ supDist x y₀ := by
            by_contra h0; push_neg at h0
            exact hne ((supDist_eq_zero x y₀).mp (by omega)).symm
          have hs_le_2b : supDist x y₀ ≤ 2 * b := by
            have h1 := (mem_closedCube_iff_supDist x₀ x b).mp hx
            have h2 := (mem_closedCube_iff_supDist x₀ y₀ b).mp hy₀Q
            have h3 := supDist_triangle x x₀ y₀
            rw [supDist_symm x₀ y₀] at h3; omega
          have hsub_sph : (Q.erase x).filter (fun y => supDist x y = supDist x y₀) ⊆
              closedCube x (supDist x y₀) \ closedCube x (supDist x y₀ - 1) := by
            intro y hy
            have hdy := (Finset.mem_filter.mp hy).2
            rw [supDist_symm] at hdy
            refine Finset.mem_sdiff.mpr ⟨(mem_closedCube_iff_supDist x y _).mpr hdy.le, fun hm => ?_⟩
            have := (mem_closedCube_iff_supDist x y _).mp hm; omega
          have hcard := (Nat.cast_le.mpr (Finset.card_le_card hsub_sph)).trans (sphere_card_le x hs1)
          have hs_pos : (0 : ℝ) < (supDist x y₀ : ℝ) := Nat.cast_pos.mpr hs1
          rw [nsmul_eq_mul]
          calc (((Q.erase x).filter (fun y => supDist x y = supDist x y₀)).card : ℝ) *
                (supDist x y₀ : ℝ) ^ (-(3 / 2 : ℝ))
              ≤ (26 * (supDist x y₀ : ℝ) ^ 2) * (supDist x y₀ : ℝ) ^ (-(3 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hs_pos.le _)
            _ = 26 * (supDist x y₀ : ℝ) ^ (1 / 2 : ℝ) := by
                rw [mul_assoc, ← Real.rpow_natCast (supDist x y₀ : ℝ) 2,
                  ← Real.rpow_add hs_pos]; norm_num
            _ ≤ 26 * (2 * (b : ℝ)) ^ (1 / 2 : ℝ) := by
                refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
                refine Real.rpow_le_rpow hs_pos.le ?_ (by norm_num)
                exact_mod_cast hs_le_2b
        have himg_sub : (Q.erase x).image (fun y => supDist x y) ⊆ Finset.Icc 1 (2 * b) := by
          intro s hs
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hs
          have hne : y ≠ x := (Finset.mem_erase.mp hy).1
          have hyQ : y ∈ Q := (Finset.mem_erase.mp hy).2
          have hs1 : 1 ≤ supDist x y := by
            by_contra h0; push_neg at h0
            exact hne ((supDist_eq_zero x y).mp (by omega)).symm
          have hs_le : supDist x y ≤ 2 * b := by
            have h1 := (mem_closedCube_iff_supDist x₀ x b).mp hx
            have h2 := (mem_closedCube_iff_supDist x₀ y b).mp hyQ
            have h3 := supDist_triangle x x₀ y
            rw [supDist_symm x₀ y] at h3; omega
          exact Finset.mem_Icc.mpr ⟨hs1, hs_le⟩
        have himg_card : (((Q.erase x).image (fun y => supDist x y)).card : ℝ) ≤ 2 * (b : ℝ) := by
          have hc := Finset.card_le_card himg_sub
          rw [Nat.card_Icc] at hc
          have : ((Q.erase x).image (fun y => supDist x y)).card ≤ 2 * b := by omega
          exact_mod_cast this
        calc (∑ s ∈ (Q.erase x).image (fun y => supDist x y),
                ((Q.erase x).filter (fun y => supDist x y = s)).card • ((s : ℝ) ^ (-(3 / 2 : ℝ))))
            ≤ ∑ _s ∈ (Q.erase x).image (fun y => supDist x y), 26 * (2 * (b : ℝ)) ^ (1 / 2 : ℝ) :=
              Finset.sum_le_sum hterm
          _ = (((Q.erase x).image (fun y => supDist x y)).card : ℝ) *
                (26 * (2 * (b : ℝ)) ^ (1 / 2 : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * (b : ℝ)) * (26 * (2 * (b : ℝ)) ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right himg_card (by positivity)
          _ = 26 * (2 : ℝ) ^ (3 / 2 : ℝ) * (b : ℝ) ^ (3 / 2 : ℝ) := by
              rw [Real.mul_rpow (by norm_num) hb_pos.le]
              have h2 : (2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (3 / 2 : ℝ) := by
                conv_lhs => arg 1; rw [← Real.rpow_one (2 : ℝ)]
                rw [← Real.rpow_add two_pos]; norm_num
              have hb' : (b : ℝ) * (b : ℝ) ^ (1 / 2 : ℝ) = (b : ℝ) ^ (3 / 2 : ℝ) := by
                conv_lhs => arg 1; rw [← Real.rpow_one (b : ℝ)]
                rw [← Real.rpow_add hb_pos]; norm_num
              calc 2 * (b : ℝ) * (26 * ((2 : ℝ) ^ (1 / 2 : ℝ) * (b : ℝ) ^ (1 / 2 : ℝ)))
                  = 26 * (2 * (2 : ℝ) ^ (1 / 2 : ℝ)) * ((b : ℝ) * (b : ℝ) ^ (1 / 2 : ℝ)) := by ring
                _ = 26 * (2 : ℝ) ^ (3 / 2 : ℝ) * (b : ℝ) ^ (3 / 2 : ℝ) := by rw [h2, hb']
          _ ≤ 80 * (b : ℝ) ^ (3 / 2 : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hb_pos.le _)
              have h2_32 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
                have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
                  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
                nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (3 / 2 : ℝ)]
              linarith
      have hQ_inv : (Q.card : ℝ)⁻¹ ≤ ((b : ℝ) ^ 3)⁻¹ :=
        inv_anti₀ (pow_pos hb_pos 3) hQ_card_ge
      calc (Q.card : ℝ)⁻¹ * ∑ y ∈ Q.erase x, criticalPair x y
          ≤ (Q.card : ℝ)⁻¹ *
              ((C_crit * C_A * (r_sub : ℝ) ^ (3 / 2 : ℝ) * criticalA r_sub) *
                ∑ y ∈ Q.erase x, (supDist x y : ℝ) ^ (-(3 / 2 : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum hpair_ub
        _ ≤ ((b : ℝ) ^ 3)⁻¹ *
              ((C_crit * C_A * (r_sub : ℝ) ^ (3 / 2 : ℝ) * criticalA r_sub) *
                (80 * (b : ℝ) ^ (3 / 2 : ℝ))) := by
            refine mul_le_mul hQ_inv
              (mul_le_mul_of_nonneg_left hsum_s (by positivity))
              (by positivity) (by positivity)
        _ = (80 * C_crit * C_A) * ((r_sub : ℝ) / (b : ℝ)) ^ (3 / 2 : ℝ) * criticalA r_sub := by
            rw [Real.div_rpow hr_pos.le hb_pos.le]
            have hb3 : (b : ℝ) ^ 3 = (b : ℝ) ^ (3 / 2 : ℝ) * (b : ℝ) ^ (3 / 2 : ℝ) := by
              rw [← Real.rpow_add hb_pos, ← Real.rpow_natCast (b : ℝ) 3]; norm_num
            rw [hb3]
            have hb32_ne : (b : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hb_pos _).ne'
            field_simp [hb32_ne]
    linarith
  calc (Q.card : ℝ)⁻¹ * (∑ x ∈ Q, (Q.card : ℝ)⁻¹ * ∑ y ∈ Q, criticalPair x y)
      ≤ (Q.card : ℝ)⁻¹ * ∑ _x ∈ Q,
          ((C_A / criticalA 1 + 80 * C_crit * C_A) *
            ((r_sub : ℝ) / (b : ℝ)) ^ (3 / 2 : ℝ) * criticalA r_sub) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (by positivity)
    _ = (C_A / criticalA 1 + 80 * C_crit * C_A) *
          ((r_sub : ℝ) / (b : ℝ)) ^ (3 / 2 : ℝ) * criticalA r_sub := by
        rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hQ_pos.ne']

/-- **Single Step-2 Hop Bound (`step2_single_jump_bound`):**
averages `tilt_thm_A2_inf` over `z₀ ∈ closedCube x_k b_k` to bound the change in averaged `tiltRho`
from `closedCube x_k b_k` to `closedCube x_{k+1} b_{k+1}` by the cube-averaged bond response
`tiltEdgeDelta (z₀, 0)` plus `H_k ^ (-5)`. -/
theorem step2_single_jump_bound
    {β' u c₀ ε C_A2 C₅ H₀_A2 H_step δ c_U C_crit C_A : ℝ}
    {C₂_A2 r_sub r b_k b_next n : ℕ}
    {z : Fin n → Site} {π : Fin n → Site → ℝ}
    (hβ' : 0 ≤ β') (hu : 0 ≤ u) (hC₂ : 2 ≤ C₂_A2)
    (hc_U : 0 < c_U) (hAr : 0 < criticalA r)
    (hC_crit : 1 ≤ C_crit) (hC_A : 0 < C_A)
    (hε0 : 0 ≤ ε) (hH_ge1 : 1 ≤ H_step)
    (hH₀ : H₀_A2 ≤ H_step) (hHC₅ : H_step ^ C₅ ≤ (r_sub : ℝ))
    (hrN : (r_sub : ℝ) ≤ c₀ * (firstExcessScale β' δ : ℝ))
    (hb_k1 : 1 ≤ b_k) (hb_next1 : 1 ≤ b_next) (hb_le : b_next ≤ b_k)
    (h2b_le : 2 * b_k ≤ r_sub)
    (h3b_le_ϱ : 3 * b_k ≤ ⌊(r_sub : ℝ) * H_step ^ (-ε)⌋₊)
    (hC1_en_k : (C_A / criticalA 1 + 80 * C_crit * C_A) *
        ((r_sub : ℝ) / (b_k : ℝ)) ^ (3 / 2 : ℝ) ≤ H_step ^ (1 : ℝ))
    (hC1_en_next : (C_A / criticalA 1 + 80 * C_crit * C_A) *
        ((r_sub : ℝ) / (b_next : ℝ)) ^ (3 / 2 : ℝ) ≤ H_step ^ (1 : ℝ))
    (hA_pos : ∀ s : ℕ, 0 < criticalA s)
    (hcrit_pair : ∀ x y : Site, x ≠ y → criticalPair x y ≤ C_crit * criticalA (supDist x y))
    (hA_pow : ∀ s : ℕ, 1 ≤ s → s ≤ r_sub →
      criticalA s / criticalA r_sub ≤ C_A * ((r_sub : ℝ) / (s : ℝ)) ^ (3 / 2 : ℝ))
    (hplus : Tendsto (fun M : ℕ => plusBoxLaw β' (cube M) 0) atTop (𝓝 (plusState β')))
    (htrans : ∀ z₀ : Site,
      (plusState β' : Measure (Site → Bool)).map (fun σ y => σ (y + z₀)) =
        (plusState β' : Measure (Site → Bool)))
    (hπ0 : ∀ i x, 0 ≤ π i x) (hπ1 : ∀ i, ∑ x ∈ closedCube (z i) (4 * r), π i x = 1)
    (hU_lb : ∀ x : Site, c_U * √(criticalA r) ≤ tiltU β' u r z π x)
    (hA2_at_β' :
      let N := firstExcessScale β' δ
      ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V) (ι : Site → Option V)
        (z₀ z₀' : Site) (vz vz' : V) (r_in : ℕ) (H_in : ℝ),
        H₀_A2 ≤ H_in → H_in ^ C₅ ≤ (r_in : ℝ) → (r_in : ℝ) ≤ c₀ * (N : ℝ) →
        Adjacent z₀ z₀' →
        IsHomogeneousInCube F ι β' z₀ (C₂_A2 * r_in) →
        ι z₀ = some vz → ι z₀' = some vz' →
        let ϱ : ℕ := ⌊(r_in : ℝ) * H_in ^ (-ε)⌋₊
        ∀ (η : Site → Site → ℝ),
          (∀ x y, 0 ≤ η x y) →
          (∀ x y, η x y ≠ 0 → x ∈ closedCube z₀ ϱ ∧ y ∈ closedCube z₀ ϱ) →
          (∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ, η x y = 1) →
          let η₁ : Site → ℝ := fun x => ∑ y ∈ closedCube z₀ ϱ, η x y
          let η₂ : Site → ℝ := fun y => ∑ x ∈ closedCube z₀ ϱ, η x y
          (∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ, η₁ x * η₁ y * criticalPair x y) ≤
            H_in ^ (1 : ℝ) * criticalA r_in →
          (∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ, η₂ x * η₂ y * criticalPair x y) ≤
            H_in ^ (1 : ℝ) * criticalA r_in →
          ∀ (s g : V),
            (∀ x ∈ closedCube z₀ (2 * r_in), ι x ≠ some s ∧ ι x ≠ some g) →
            0 < signMatchProb F s g → signMatchProb F s g < 1 →
            let Δ_F (f : (V → Bool) → ℝ) : ℝ :=
              F.condMeanSign s g true f - F.condMeanSign s g false f
            let X_η : (V → Bool) → ℝ := fun σ =>
              ∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ,
                η x y *
                  match ι x, ι y with
                  | some vx, some vy => spin (σ vx) * spin (σ vy)
                  | _, _ => 0
            Δ_F X_η ≤
              C_A2 * (criticalA r_in / bondNorm (r_in : ℝ)) *
                Δ_F (fun σ => spin (σ vz) * spin (σ vz')) +
              H_in ^ (-(5 : ℝ)) * criticalA r_in)
    {x_k x_next : Site} (hdist : supDist x_k x_next = b_k)
    (hfar_xk : ∀ i : Fin n, 4 * r + C₂_A2 * r_sub + b_k < supDist x_k (z i)) :
    let Q_k := closedCube x_k b_k
    let Q_next := closedCube x_next b_next
    |((Q_k.card : ℝ)⁻¹ * ∑ x ∈ Q_k, tiltRho β' u r z π x) -
     ((Q_next.card : ℝ)⁻¹ * ∑ y ∈ Q_next, tiltRho β' u r z π y)| ≤
      (c_U ^ 2 * criticalA r)⁻¹ *
        (C_A2 * (criticalA r_sub / bondNorm (r_sub : ℝ)) *
          ((Q_k.card : ℝ)⁻¹ * ∑ z₀ ∈ Q_k, tiltEdgeDelta β' u r z π (z₀, 0)) +
         H_step ^ (-(5 : ℝ)) * criticalA r_sub) := by
  intro Q_k Q_next
  set ϱ := ⌊(r_sub : ℝ) * H_step ^ (-ε)⌋₊
  have hr_sub1 : 1 ≤ r_sub := by omega
  have hQk_pos : (0 : ℝ) < (Q_k.card : ℝ) := by
    dsimp [Q_k]; rw [card_closedCube]; positivity
  have hQn_pos : (0 : ℝ) < (Q_next.card : ℝ) := by
    dsimp [Q_next]; rw [card_closedCube]; positivity
  let η : Site → Site → ℝ := fun x y =>
    (if x ∈ Q_k then (Q_k.card : ℝ)⁻¹ else 0) * (if y ∈ Q_next then (Q_next.card : ℝ)⁻¹ else 0)
  have hη_nn : ∀ x y, 0 ≤ η x y := fun x y => by
    dsimp [η]; split_ifs <;> positivity
  have hbas := tilt_basic_and_lp_bounds hβ' hu hplus htrans hπ0 hπ1
  have hU_pos : ∀ x : Site, 0 < tiltU β' u r z π x := fun x =>
    lt_of_lt_of_le (mul_pos hc_U (Real.sqrt_pos.mpr hAr)) (hU_lb x)
  have hden_pos : 0 < c_U ^ 2 * criticalA r := by positivity
  -- Step A: `|avg_{Q_k} ρ - avg_{Q_next} ρ| ≤ (c_U^2 A_r)⁻¹ ∑_{x ∈ Q_k, y ∈ Q_next} η x y * tiltPairDelta x y`:
  have hdiff_le :
      |((Q_k.card : ℝ)⁻¹ * ∑ x ∈ Q_k, tiltRho β' u r z π x) -
       ((Q_next.card : ℝ)⁻¹ * ∑ y ∈ Q_next, tiltRho β' u r z π y)| ≤
      (c_U ^ 2 * criticalA r)⁻¹ *
        ∑ x ∈ Q_k, ∑ y ∈ Q_next, η x y * tiltPairDelta β' u r z π x y := by
    have hrew :
        ((Q_k.card : ℝ)⁻¹ * ∑ x ∈ Q_k, tiltRho β' u r z π x) -
        ((Q_next.card : ℝ)⁻¹ * ∑ y ∈ Q_next, tiltRho β' u r z π y) =
        ∑ x ∈ Q_k, ∑ y ∈ Q_next, η x y * (tiltRho β' u r z π x - tiltRho β' u r z π y) := by
      have h1 : ∑ x ∈ Q_k, ∑ y ∈ Q_next, η x y * (tiltRho β' u r z π x - tiltRho β' u r z π y) =
          (∑ x ∈ Q_k, ∑ y ∈ Q_next,
            ((Q_k.card : ℝ)⁻¹ * (Q_next.card : ℝ)⁻¹) * tiltRho β' u r z π x) -
          (∑ x ∈ Q_k, ∑ y ∈ Q_next,
            ((Q_k.card : ℝ)⁻¹ * (Q_next.card : ℝ)⁻¹) * tiltRho β' u r z π y) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y hy => ?_
        simp only [η, hx, hy, ↓reduceIte]; ring
      rw [h1]
      have ha : (∑ x ∈ Q_k, ∑ _y ∈ Q_next,
          ((Q_k.card : ℝ)⁻¹ * (Q_next.card : ℝ)⁻¹) * tiltRho β' u r z π x) =
          (Q_k.card : ℝ)⁻¹ * ∑ x ∈ Q_k, tiltRho β' u r z π x := by
        simp_rw [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        field_simp [hQn_pos.ne']
      have hb : (∑ _x ∈ Q_k, ∑ y ∈ Q_next,
          ((Q_k.card : ℝ)⁻¹ * (Q_next.card : ℝ)⁻¹) * tiltRho β' u r z π y) =
          (Q_next.card : ℝ)⁻¹ * ∑ y ∈ Q_next, tiltRho β' u r z π y := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        field_simp [hQk_pos.ne']
      rw [ha, hb]
    rw [hrew, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy => ?_)
    rw [abs_mul, abs_of_nonneg (hη_nn x y)]
    have hlp := hbas.2.2.1 x y (hU_pos x) (hU_pos y)
    have hprod_ge : c_U ^ 2 * criticalA r ≤ tiltU β' u r z π x * tiltU β' u r z π y := by
      calc c_U ^ 2 * criticalA r
          = (c_U * √(criticalA r)) * (c_U * √(criticalA r)) := by
            rw [mul_mul_mul_comm, Real.mul_self_sqrt hAr.le]; ring
        _ ≤ tiltU β' u r z π x * tiltU β' u r z π y :=
            mul_le_mul (hU_lb x) (hU_lb y) (by positivity) (hU_pos x).le
    have hrho_le : |tiltRho β' u r z π x - tiltRho β' u r z π y| ≤
        (c_U ^ 2 * criticalA r)⁻¹ * tiltPairDelta β' u r z π x y := by
      rw [inv_mul_eq_div, le_div_iff₀ hden_pos, mul_comm]
      exact (mul_le_mul_of_nonneg_right hprod_ge (abs_nonneg _)).trans hlp
    calc η x y * |tiltRho β' u r z π x - tiltRho β' u r z π y|
        ≤ η x y * ((c_U ^ 2 * criticalA r)⁻¹ * tiltPairDelta β' u r z π x y) :=
          mul_le_mul_of_nonneg_left hrho_le (hη_nn x y)
      _ = (c_U ^ 2 * criticalA r)⁻¹ * (η x y * tiltPairDelta β' u r z π x y) := by ring
  -- Step B: For EVERY `z₀ ∈ Q_k`, `tilt_thm_A2_inf` bounds `∑_{Q_k, Q_next} η * tiltPairDelta`:
  have hper_z₀ : ∀ z₀ ∈ Q_k,
      (∑ x ∈ Q_k, ∑ y ∈ Q_next, η x y * tiltPairDelta β' u r z π x y) ≤
        C_A2 * (criticalA r_sub / bondNorm (r_sub : ℝ)) * tiltEdgeDelta β' u r z π (z₀, 0) +
        H_step ^ (-(5 : ℝ)) * criticalA r_sub := by
    intro z₀ hz₀
    have hz₀_dist : supDist z₀ x_k ≤ b_k := (mem_closedCube_iff_supDist x_k z₀ b_k).mp hz₀
    have hQk_sub : Q_k ⊆ closedCube z₀ ϱ := by
      intro x hx
      rw [mem_closedCube_iff_supDist]
      have hx_d := (mem_closedCube_iff_supDist x_k x b_k).mp hx
      have htri := supDist_triangle x x_k z₀
      rw [supDist_symm x_k z₀] at htri; omega
    have hQn_sub : Q_next ⊆ closedCube z₀ ϱ := by
      intro y hy
      rw [mem_closedCube_iff_supDist]
      have hy_d := (mem_closedCube_iff_supDist x_next y b_next).mp hy
      have ht1 := supDist_triangle y x_next x_k
      have ht2 := supDist_triangle y x_k z₀
      rw [supDist_symm x_next x_k] at ht1
      rw [supDist_symm x_k z₀] at ht2; omega
    have hadj : Adjacent z₀ (z₀ + Pi.single (0 : Fin 3) 1) :=
      (adjacent_iff_exists_dir' _ _).mpr (Or.inl ⟨0, rfl⟩)
    have hfar_z₀ : ∀ i : Fin n, 4 * r + C₂_A2 * r_sub < supDist z₀ (z i) := by
      intro i
      have h1 := hfar_xk i
      have h2 := supDist_triangle x_k z₀ (z i)
      rw [supDist_symm x_k z₀] at h2; omega
    have hη_supp : ∀ x y, η x y ≠ 0 → x ∈ closedCube z₀ ϱ ∧ y ∈ closedCube z₀ ϱ := by
      intro x y hne
      have hx : x ∈ Q_k := by
        by_contra hnot; exact hne (by dsimp only [η]; rw [if_neg hnot, zero_mul])
      have hy : y ∈ Q_next := by
        by_contra hnot; exact hne (by dsimp only [η]; rw [if_neg hnot, mul_zero])
      exact ⟨hQk_sub hx, hQn_sub hy⟩
    have hη_sum : ∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ, η x y = 1 := by
      rw [← Finset.sum_subset hQk_sub (fun x _ hx => Finset.sum_eq_zero fun y _ => by
        dsimp only [η]; rw [if_neg hx, zero_mul])]
      have h1 : ∀ x ∈ Q_k, ∑ y ∈ closedCube z₀ ϱ, η x y = (Q_k.card : ℝ)⁻¹ := by
        intro x hx
        rw [← Finset.sum_subset hQn_sub (fun y _ hy => by
          dsimp only [η]; rw [if_neg hy, mul_zero])]
        have hterm : ∀ y ∈ Q_next, η x y = (Q_k.card : ℝ)⁻¹ * (Q_next.card : ℝ)⁻¹ := fun y hy => by
          dsimp only [η]; rw [if_pos hx, if_pos hy]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        rw [← mul_assoc, mul_comm (Q_next.card : ℝ) _, mul_assoc, mul_inv_cancel₀ hQn_pos.ne', mul_one]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hQk_pos.ne']
    have hη₁_eq : ∀ x ∈ closedCube z₀ ϱ,
        (∑ y ∈ closedCube z₀ ϱ, η x y) = (if x ∈ Q_k then (Q_k.card : ℝ)⁻¹ else 0) := by
      intro x _
      by_cases hx : x ∈ Q_k
      · rw [if_pos hx, ← Finset.sum_subset hQn_sub (fun y _ hy => by
          dsimp only [η]; rw [if_neg hy, mul_zero])]
        have hterm : ∀ y ∈ Q_next, η x y = (Q_k.card : ℝ)⁻¹ * (Q_next.card : ℝ)⁻¹ := fun y hy => by
          dsimp only [η]; rw [if_pos hx, if_pos hy]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        rw [← mul_assoc, mul_comm (Q_next.card : ℝ) _, mul_assoc, mul_inv_cancel₀ hQn_pos.ne', mul_one]
      · rw [if_neg hx]; exact Finset.sum_eq_zero fun y _ => by dsimp only [η]; rw [if_neg hx, zero_mul]
    have hη₂_eq : ∀ y ∈ closedCube z₀ ϱ,
        (∑ x ∈ closedCube z₀ ϱ, η x y) = (if y ∈ Q_next then (Q_next.card : ℝ)⁻¹ else 0) := by
      intro y _
      by_cases hy : y ∈ Q_next
      · rw [if_pos hy, ← Finset.sum_subset hQk_sub (fun x _ hx => by
          dsimp only [η]; rw [if_neg hx, zero_mul])]
        have hterm : ∀ x ∈ Q_k, η x y = (Q_k.card : ℝ)⁻¹ * (Q_next.card : ℝ)⁻¹ := fun x hx => by
          dsimp only [η]; rw [if_pos hx, if_pos hy]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        rw [← mul_assoc, mul_inv_cancel₀ hQk_pos.ne', one_mul]
      · rw [if_neg hy]; exact Finset.sum_eq_zero fun x _ => by dsimp only [η]; rw [if_neg hy, mul_zero]
    have hη₁_en :
        (∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ,
          (∑ y' ∈ closedCube z₀ ϱ, η x y') * (∑ y' ∈ closedCube z₀ ϱ, η y y') * criticalPair x y) ≤
          H_step ^ (1 : ℝ) * criticalA r_sub := by
      have hcongr : (∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ,
          (∑ y' ∈ closedCube z₀ ϱ, η x y') * (∑ y' ∈ closedCube z₀ ϱ, η y y') * criticalPair x y) =
          ∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ,
            (if x ∈ Q_k then (Q_k.card : ℝ)⁻¹ else 0) *
            (if y ∈ Q_k then (Q_k.card : ℝ)⁻¹ else 0) * criticalPair x y :=
        Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by
          rw [hη₁_eq x hx, hη₁_eq y hy]
      rw [hcongr]
      exact (cube_uniform_critical_energy_le hC_crit hC_A hb_k1 h2b_le hA_pos hcrit_pair hA_pow
        hQk_sub).trans (mul_le_mul_of_nonneg_right hC1_en_k (hA_pos r_sub).le)
    have hη₂_en :
        (∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ,
          (∑ x' ∈ closedCube z₀ ϱ, η x' x) * (∑ x' ∈ closedCube z₀ ϱ, η x' y) * criticalPair x y) ≤
          H_step ^ (1 : ℝ) * criticalA r_sub := by
      have hcongr : (∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ,
          (∑ x' ∈ closedCube z₀ ϱ, η x' x) * (∑ x' ∈ closedCube z₀ ϱ, η x' y) * criticalPair x y) =
          ∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ,
            (if x ∈ Q_next then (Q_next.card : ℝ)⁻¹ else 0) *
            (if y ∈ Q_next then (Q_next.card : ℝ)⁻¹ else 0) * criticalPair x y :=
        Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by
          rw [hη₂_eq x hx, hη₂_eq y hy]
      rw [hcongr]
      exact (cube_uniform_critical_energy_le hC_crit hC_A hb_next1 (by omega) hA_pos hcrit_pair
        hA_pow hQn_sub).trans (mul_le_mul_of_nonneg_right hC1_en_next (hA_pos r_sub).le)
    have hA2_res := tilt_thm_A2_inf hβ' hu hC₂ hplus hπ0 hπ1 hA2_at_β' hadj hr_sub1
      hH₀ hHC₅ hrN hfar_z₀ hε0 hH_ge1 η hη_nn hη_supp hη_sum hη₁_en hη₂_en
    have hlhs_eq :
        (∑ x ∈ Q_k, ∑ y ∈ Q_next, η x y * tiltPairDelta β' u r z π x y) =
        ∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ, η x y * tiltPairDelta β' u r z π x y := by
      rw [← Finset.sum_subset hQk_sub (fun x _ hx => Finset.sum_eq_zero fun y _ => by simp [η, hx])]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_subset hQn_sub (fun y _ hy => by simp [η, hy])]
    rw [hlhs_eq]
    exact hA2_res
  -- Average `hper_z₀` over `z₀ ∈ Q_k`:
  have havg : (∑ x ∈ Q_k, ∑ y ∈ Q_next, η x y * tiltPairDelta β' u r z π x y) ≤
      C_A2 * (criticalA r_sub / bondNorm (r_sub : ℝ)) *
        ((Q_k.card : ℝ)⁻¹ * ∑ z₀ ∈ Q_k, tiltEdgeDelta β' u r z π (z₀, 0)) +
      H_step ^ (-(5 : ℝ)) * criticalA r_sub := by
    have hsum_le :
        (Q_k.card : ℝ) * (∑ x ∈ Q_k, ∑ y ∈ Q_next, η x y * tiltPairDelta β' u r z π x y) ≤
        ∑ z₀ ∈ Q_k,
          (C_A2 * (criticalA r_sub / bondNorm (r_sub : ℝ)) * tiltEdgeDelta β' u r z π (z₀, 0) +
           H_step ^ (-(5 : ℝ)) * criticalA r_sub) := by
      calc (Q_k.card : ℝ) * (∑ x ∈ Q_k, ∑ y ∈ Q_next, η x y * tiltPairDelta β' u r z π x y)
          = ∑ _z₀ ∈ Q_k, (∑ x ∈ Q_k, ∑ y ∈ Q_next, η x y * tiltPairDelta β' u r z π x y) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hper_z₀
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum_le
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hQk_pos.le)
    rw [inv_mul_cancel_left₀ hQk_pos.ne', mul_add] at hmul
    have hr1 : (Q_k.card : ℝ)⁻¹ * (C_A2 * (criticalA r_sub / bondNorm (r_sub : ℝ)) *
        ∑ z₀ ∈ Q_k, tiltEdgeDelta β' u r z π (z₀, 0)) =
        C_A2 * (criticalA r_sub / bondNorm (r_sub : ℝ)) *
          ((Q_k.card : ℝ)⁻¹ * ∑ z₀ ∈ Q_k, tiltEdgeDelta β' u r z π (z₀, 0)) := by ring
    have hr2 : (Q_k.card : ℝ)⁻¹ * ((Q_k.card : ℝ) * (H_step ^ (-(5 : ℝ)) * criticalA r_sub)) =
        H_step ^ (-(5 : ℝ)) * criticalA r_sub := inv_mul_cancel_left₀ hQk_pos.ne' _
    linarith only [hmul, hr1, hr2]
  exact hdiff_le.trans (mul_le_mul_of_nonneg_left havg (by positivity))

end HelperBounds

section RayGeometryAndCounting

open Classical in
/-- Good cone directions for patch `i` and starting point `y₀`: rays that never enter
`closedCube (z j) (4 * r + (C₂_A2 + 4) * r_sub)` for any other patch `j ≠ i`. -/
noncomputable def goodCone (r r_sub C₂_A2 M_g : ℕ) {n : ℕ} (z : Fin n → Site)
    (i : Fin n) (y₀ : Site) : Finset (ℤ × ℤ) :=
  (coneGrid M_g).filter fun p =>
    ∀ j : Fin n, j ≠ i → ∀ t : ℕ,
      rayPt (z i) y₀ M_g p t ∉ closedCube (z j) (4 * r + (C₂_A2 + 4) * r_sub)

/-- **Step 1 of Lemma B.12 (`good_cone_card_ge_half`):** for `H₀` large enough depending ONLY on
`(a, C₄)`, at least half of all grid directions in `coneGrid M_g` are good. -/
theorem good_cone_card_ge_half {a C₄ H H₀ : ℝ} {r r_sub C₂_A2 M_g n : ℕ}
    {z : Fin n → Site}
    (hr1 : 1 ≤ r) (ha1 : 1 ≤ a) (ha2 : a < 2) (hC₄ : 0 ≤ C₄)
    (hH₀_ge : max 100 ((2 * (15984 * C₄ * (2 : ℝ) ^ a * (1 - (2 : ℝ) ^ (a - 2))⁻¹)) ^ ((2 - a)⁻¹)) ≤ H₀)
    (hH_ge : H₀ ≤ H)
    (hr_sub_small : (C₂_A2 + 20) * r_sub ≤ r)
    (i : Fin n)
    (hMg_large : ∀ j : Fin n, supDist (z j) (z i) + 6 * r ≤ M_g)
    (hgrow : ∀ (R : ℕ) (y : Site), r ≤ R →
      ((Finset.univ.filter fun k : Fin n => z k ∈ closedCube y R).card : ℝ) ≤
        C₄ * ((R : ℝ) / (r : ℝ)) ^ a)
    (hsep : ∀ k l : Fin n, k ≠ l → H * (r : ℝ) ≤ (supDist (z k) (z l) : ℝ))
    {y₀ : Site} (hy₀ : y₀ ∈ shellSetPlus r r_sub (z i)) :
    ((coneGrid M_g).card : ℝ) / 2 ≤ ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ) := by
  classical
  have hH₀_100 : 100 ≤ H₀ := (le_max_left _ _).trans hH₀_ge
  have hH₀_pos : 0 < H₀ := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hy₀_d : supDist y₀ (z i) ≤ 5 * r + 11 * r_sub :=
    (mem_closedCube_iff_supDist (z i) y₀ _).mp (Finset.mem_sdiff.mp hy₀).1
  have h20r : 20 * r_sub ≤ r := by nlinarith
  have hC4r : (C₂_A2 + 4) * r_sub ≤ r := by nlinarith
  have hy₀_6r : supDist y₀ (z i) ≤ 6 * r := by omega
  let B_bad : ℕ := 4 * r + (C₂_A2 + 4) * r_sub
  have hB_le_5r : B_bad ≤ 5 * r := by dsimp [B_bad]; omega
  set Bad : Finset (ℤ × ℤ) :=
    (coneGrid M_g).filter fun p =>
      ∃ j : Fin n, j ≠ i ∧ ∃ t : ℕ, rayPt (z i) y₀ M_g p t ∈ closedCube (z j) B_bad
  have hpart : (goodCone r r_sub C₂_A2 M_g z i y₀).card + Bad.card = (coneGrid M_g).card := by
    have hdisj : Disjoint (goodCone r r_sub C₂_A2 M_g z i y₀) Bad := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨j, hj, t, ht⟩ := (Finset.mem_filter.mp hp2).2
      exact (Finset.mem_filter.mp hp1).2 j hj t ht
    have hunion : goodCone r r_sub C₂_A2 M_g z i y₀ ∪ Bad = coneGrid M_g := by
      ext p; simp only [Finset.mem_union, goodCone, Bad, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hc : ∀ j : Fin n, j ≠ i → ∀ t : ℕ,
            rayPt (z i) y₀ M_g p t ∉ closedCube (z j) B_bad
        · exact Or.inl ⟨h, hc⟩
        · push_neg at hc; exact Or.inr ⟨h, hc⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  let F_far := Finset.univ.filter fun j : Fin n => H₀ * (r : ℝ) ≤ (supDist (z i) (z j) : ℝ)
  have hBad_sub : Bad ⊆ F_far.biUnion fun j =>
      (coneGrid M_g).filter fun p => ∃ t : ℕ, rayPt (z i) y₀ M_g p t ∈ closedCube (z j) B_bad := by
    intro p hp
    obtain ⟨hp_g, j, hji, t, ht⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_biUnion.mpr ⟨j, ?_, Finset.mem_filter.mpr ⟨hp_g, t, ht⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
    exact (mul_le_mul_of_nonneg_right hH_ge hr_pos.le).trans (hsep i j hji.symm)
  have hBad_card : (Bad.card : ℝ) ≤
      ∑ j ∈ F_far,
        (((coneGrid M_g).filter fun p =>
          ∃ t : ℕ, rayPt (z i) y₀ M_g p t ∈ closedCube (z j) B_bad).card : ℝ) := by
    have hnat := (Finset.card_le_card hBad_sub).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  have hper_j : ∀ j ∈ F_far,
      (((coneGrid M_g).filter fun p =>
        ∃ t : ℕ, rayPt (z i) y₀ M_g p t ∈ closedCube (z j) B_bad).card : ℝ) ≤
      15984 * ((supDist (z i) (z j) : ℝ) / (r : ℝ)) ^ (-(2 : ℝ)) * ((coneGrid M_g).card : ℝ) := by
    intro j hj
    have hdist_ge : H₀ * (r : ℝ) ≤ (supDist (z i) (z j) : ℝ) := (Finset.mem_filter.mp hj).2
    have h100r : 100 * r ≤ supDist (z i) (z j) := by
      have : (100 : ℝ) * (r : ℝ) ≤ (supDist (z i) (z j) : ℝ) :=
        (mul_le_mul_of_nonneg_right hH₀_100 hr_pos.le).trans hdist_ge
      exact_mod_cast this
    have hd_wy_ge : supDist (z i) (z j) / 2 ≤ supDist (z j) y₀ := by
      have htri := supDist_triangle (z i) y₀ (z j)
      rw [supDist_symm (z i) y₀, supDist_symm y₀ (z j)] at htri; omega
    have hd_wy_le : supDist (z j) y₀ ≤ M_g := by
      have htri := supDist_triangle (z j) (z i) y₀
      rw [supDist_symm (z i) y₀] at htri
      have := hMg_large j; omega
    have h8B : 8 * (B_bad + 1) ≤ supDist (z j) y₀ := by omega
    have hhit := cone_hit_card_le (z i) y₀ (z j) h8B le_rfl hd_wy_le
    have hratio : (((B_bad + 1 : ℕ) : ℝ) / (supDist (z j) y₀ : ℝ)) ^ 2 ≤
        144 * ((supDist (z i) (z j) : ℝ) / (r : ℝ)) ^ (-(2 : ℝ)) := by
      have hwy_pos : (0 : ℝ) < (supDist (z j) y₀ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hzij_pos : (0 : ℝ) < (supDist (z i) (z j) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hB1 : ((B_bad + 1 : ℕ) : ℝ) ≤ 6 * (r : ℝ) := by
        have : B_bad + 1 ≤ 6 * r := by omega
        exact_mod_cast this
      have hwy_lb : (supDist (z i) (z j) : ℝ) / 2 ≤ (supDist (z j) y₀ : ℝ) := by
        have : supDist (z i) (z j) ≤ 2 * supDist (z j) y₀ := by
          have htri := supDist_triangle (z i) y₀ (z j)
          rw [supDist_symm (z i) y₀, supDist_symm y₀ (z j)] at htri; omega
        have hcast : (supDist (z i) (z j) : ℝ) ≤ 2 * (supDist (z j) y₀ : ℝ) := by exact_mod_cast this
        linarith
      have hdiv : ((B_bad + 1 : ℕ) : ℝ) / (supDist (z j) y₀ : ℝ) ≤
          12 * ((r : ℝ) / (supDist (z i) (z j) : ℝ)) := by
        rw [div_le_iff₀ hwy_pos]
        have h1 : 12 * ((r : ℝ) / (supDist (z i) (z j) : ℝ)) * (supDist (z j) y₀ : ℝ) ≥
            12 * ((r : ℝ) / (supDist (z i) (z j) : ℝ)) * ((supDist (z i) (z j) : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hwy_lb (by positivity)
        have h2 : 12 * ((r : ℝ) / (supDist (z i) (z j) : ℝ)) * ((supDist (z i) (z j) : ℝ) / 2) =
            6 * (r : ℝ) := by field_simp [hzij_pos.ne']; ring
        linarith
      calc (((B_bad + 1 : ℕ) : ℝ) / (supDist (z j) y₀ : ℝ)) ^ 2
          ≤ (12 * ((r : ℝ) / (supDist (z i) (z j) : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hdiv 2
        _ = 144 * ((supDist (z i) (z j) : ℝ) / (r : ℝ)) ^ (-(2 : ℝ)) := by
            rw [Real.rpow_neg (by positivity),
              show ((supDist (z i) (z j) : ℝ) / (r : ℝ)) ^ (2 : ℝ) =
                ((supDist (z i) (z j) : ℝ) / (r : ℝ)) ^ 2 by norm_cast,
              div_pow, inv_div]; ring
    calc (((coneGrid M_g).filter fun p =>
            ∃ t : ℕ, rayPt (z i) y₀ M_g p t ∈ closedCube (z j) B_bad).card : ℝ)
        ≤ 111 * (((B_bad + 1 : ℕ) : ℝ) / (supDist (z j) y₀ : ℝ)) ^ 2 * ((coneGrid M_g).card : ℝ) := hhit
      _ ≤ 111 * (144 * ((supDist (z i) (z j) : ℝ) / (r : ℝ)) ^ (-(2 : ℝ))) * ((coneGrid M_g).card : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by norm_num)) (Nat.cast_nonneg _)
      _ = 15984 * ((supDist (z i) (z j) : ℝ) / (r : ℝ)) ^ (-(2 : ℝ)) * ((coneGrid M_g).card : ℝ) := by ring
  have hdyad := dyadic_patch_power_sum_le hr1 ha1 le_rfl (by linarith) hC₄ (by linarith : 1 ≤ H₀)
    hgrow (z i)
  simp only [add_zero] at hdyad
  have hcoeff_le : 15984 * (C₄ * (2 : ℝ) ^ a * (1 - (2 : ℝ) ^ (a - 2))⁻¹ * H₀ ^ (a - 2)) ≤ 1 / 2 := by
    have h1m_pos : 0 < 1 - (2 : ℝ) ^ (a - 2) := by
      have : (2 : ℝ) ^ (a - 2) < (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      rw [Real.rpow_zero] at this; linarith
    set M_c : ℝ := 15984 * C₄ * (2 : ℝ) ^ a * (1 - (2 : ℝ) ^ (a - 2))⁻¹
    have hMc_nn : 0 ≤ M_c := by dsimp [M_c]; positivity
    have hH_pow : 2 * M_c ≤ H₀ ^ (2 - a) := by
      have h1 : (2 * M_c) ^ ((2 - a)⁻¹) ≤ H₀ := (le_max_right _ _).trans hH₀_ge
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h1 (by linarith : 0 ≤ 2 - a)
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by linarith), Real.rpow_one] at h2
      exact h2
    have hH_neg : H₀ ^ (a - 2) = (H₀ ^ (2 - a))⁻¹ := by
      rw [← Real.rpow_neg hH₀_pos.le]; congr 1; ring
    have hH_pos2 : 0 < H₀ ^ (2 - a) := Real.rpow_pos_of_pos hH₀_pos _
    calc 15984 * (C₄ * (2 : ℝ) ^ a * (1 - (2 : ℝ) ^ (a - 2))⁻¹ * H₀ ^ (a - 2))
        = M_c * (H₀ ^ (2 - a))⁻¹ := by dsimp [M_c]; rw [hH_neg]; ring
      _ = M_c / H₀ ^ (2 - a) := (div_eq_mul_inv _ _).symm
      _ ≤ 1 / 2 := by rw [div_le_div_iff₀ hH_pos2 two_pos]; linarith
  have hBad_half : (Bad.card : ℝ) ≤ ((coneGrid M_g).card : ℝ) / 2 := by
    calc (Bad.card : ℝ)
        ≤ ∑ j ∈ F_far,
            15984 * ((supDist (z i) (z j) : ℝ) / (r : ℝ)) ^ (-(2 : ℝ)) * ((coneGrid M_g).card : ℝ) :=
          hBad_card.trans (Finset.sum_le_sum hper_j)
      _ = 15984 * (∑ j ∈ F_far, ((supDist (z i) (z j) : ℝ) / (r : ℝ)) ^ (-(2 : ℝ))) *
            ((coneGrid M_g).card : ℝ) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ 15984 * (C₄ * (2 : ℝ) ^ a * (1 - (2 : ℝ) ^ (a - 2))⁻¹ * H₀ ^ (a - 2)) *
            ((coneGrid M_g).card : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdyad (by norm_num)) (Nat.cast_nonneg _)
      _ ≤ (1 / 2 : ℝ) * ((coneGrid M_g).card : ℝ) :=
          mul_le_mul_of_nonneg_right hcoeff_le (Nat.cast_nonneg _)
      _ = ((coneGrid M_g).card : ℝ) / 2 := by ring
  have hpart_R : ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ) + (Bad.card : ℝ) =
      ((coneGrid M_g).card : ℝ) := by exact_mod_cast hpart
  linarith

set_option maxHeartbeats 800000 in
/-- **Step 2 Edge-Weight Multiplicity Bound (`step2_total_weight_le`):**
for any lattice site `w_e`, the total Step-2 weight contributed to `w_e` across ALL patches `i`,
starting points `y₀ ∈ shellSetPlus`, good rays `p ∈ goodCone`, and steps `k < k_*` is at most
`C_s2 * H₀ ^ ε * r_sub ^ (-3)`. -/
theorem step2_total_weight_le {a C₄ H H₀ ε : ℝ} {r r_sub C₂_A2 K_sh M_g D_0 k_star n : ℕ}
    {z : Fin n → Site}
    (hr1 : 1 ≤ r) (hr_sub1 : 1 ≤ r_sub) (hK_sh : 1 ≤ K_sh) (hMg1 : 1 ≤ M_g)
    (ha1 : 1 ≤ a) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) (haε : a + ε < 2)
    (hC₄ : 0 ≤ C₄) (hH₀ : 100 ≤ H₀) (hH_ge : H₀ ≤ H)
    (h20r_sub : 20 * r_sub ≤ r) (hr_le : r ≤ K_sh * r_sub)
    (hD0_eq : D_0 = 5 * r + 11 * r_sub)
    (w_e : Site)
    (hMg_ge : ∀ i : Fin n, ∀ y₀ ∈ shellSetPlus r r_sub (z i),
      supDist w_e y₀ ≤ M_g)
    (hgrow : ∀ (R : ℕ) (y : Site), r ≤ R →
      ((Finset.univ.filter fun k : Fin n => z k ∈ closedCube y R).card : ℝ) ≤
        C₄ * ((R : ℝ) / (r : ℝ)) ^ a)
    (hsep : ∀ k l : Fin n, k ≠ l → H * (r : ℝ) ≤ (supDist (z k) (z l) : ℝ))
    (hgood_half : ∀ (i : Fin n) (y₀ : Site), y₀ ∈ shellSetPlus r r_sub (z i) →
      ((coneGrid M_g).card : ℝ) / 2 ≤ ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ))
    (hb_ge2 : ∀ k < k_star,
      2 ≤ (1 / 10 : ℝ) * (r_sub : ℝ) * (stepH H₀ ε r_sub D_0 k) ^ (-ε))
    (hB_ge_far : ∀ i : Fin n, ∀ y₀ ∈ shellSetPlus r r_sub (z i),
      ∀ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀, ∀ k < k_star,
        w_e ∈ closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
          (stepB H₀ ε r_sub D_0 k) →
        2 ≤ (1 / 10 : ℝ) * (r_sub : ℝ) *
          (max H₀ ((supDist w_e (z i) : ℝ) / (r_sub : ℝ))) ^ (-ε)) :
    (∑ i : Fin n,
      ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
      ∑ y₀ ∈ shellSetPlus r r_sub (z i),
        ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
        ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
          ∑ k ∈ Finset.range k_star,
            if w_e ∈ closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                (stepB H₀ ε r_sub D_0 k)
            then ((closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                (stepB H₀ ε r_sub D_0 k)).card : ℝ)⁻¹
            else 0) ≤
    (10 ^ 13 * ((K_sh : ℝ) + 1) ^ 6 * (1 + C₄ * (2 : ℝ) ^ a * (1 - (2 : ℝ) ^ (a + ε - 2))⁻¹)) *
      H₀ ^ ε * (r_sub : ℝ) ^ (-(3 : ℝ)) := by
  classical
  have hH₀1 : 1 ≤ H₀ := by linarith
  have hH₀2 : 2 ≤ H₀ := by linarith
  have hH₀_pos : 0 < H₀ := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hr_sub_pos : (0 : ℝ) < (r_sub : ℝ) := Nat.cast_pos.mpr hr_sub1
  have hMg_grid_pos : (0 : ℝ) < ((coneGrid M_g).card : ℝ) := by
    rw [card_coneGrid]; positivity
  -- Split patches `i : Fin n` into Near (`supDist w_e (z i) ≤ 2 * D_0`) and Far (`2 * D_0 < supDist w_e (z i)`):
  let I_near := Finset.univ.filter fun i : Fin n => supDist w_e (z i) ≤ 2 * D_0
  let I_far := Finset.univ.filter fun i : Fin n => 2 * D_0 < supDist w_e (z i)
  have hsplit_i : (Finset.univ : Finset (Fin n)) = I_near ∪ I_far := by
    ext i; dsimp only [I_near, I_far]
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    exact ⟨fun hi => (le_or_gt (supDist w_e (z i)) (2 * D_0)).imp (fun h => ⟨hi, h⟩) (fun h => ⟨hi, h⟩),
      fun _ => Finset.mem_univ i⟩
  have hdisj_i : Disjoint I_near I_far := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  -- Helper: if ANY `(y₀, p, k)` hits `w_e` for patch `i`, then `stepB ... k` is comparable to `B_e i`:
  have hB_cmp : ∀ (i : Fin n) (y₀ : Site), y₀ ∈ shellSetPlus r r_sub (z i) →
      ∀ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀, ∀ k < k_star,
      w_e ∈ closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
        (stepB H₀ ε r_sub D_0 k) →
      let D_i := supDist w_e (z i)
      let H_e := max H₀ ((D_i : ℝ) / (r_sub : ℝ))
      let B_e := ⌊(1 / 10 : ℝ) * (r_sub : ℝ) * H_e ^ (-ε)⌋₊
      5 * r + 3 * r_sub ≤ D_i ∧
      B_e ≤ 4 * stepB H₀ ε r_sub D_0 k ∧
      stepB H₀ ε r_sub D_0 k ≤ 4 * B_e ∧
      (1 / 20 : ℝ) * (r_sub : ℝ) * H_e ^ (-ε) ≤ (B_e : ℝ) ∧
      1 ≤ B_e := by
    intro i y₀ hy₀ p hp k hk hmem D_i H_e B_e
    have hp_g : p ∈ coneGrid M_g := (Finset.mem_filter.mp hp).1
    have hD_i_lo : 5 * r + 3 * r_sub ≤ D_i := by
      have hy₀_lo : ¬ supDist y₀ (z i) ≤ 5 * r + 4 * r_sub := fun hle =>
        (Finset.mem_sdiff.mp hy₀).2 ((mem_closedCube_iff_supDist (z i) y₀ _).mpr hle)
      have hx_d := supDist_rayPt_center (z i) y₀ hMg1 hp_g (stepSchedule H₀ ε r_sub D_0 k)
      have hwx := (mem_closedCube_iff_supDist _ w_e _).mp hmem
      have hbk_le := stepB_le_rsub hH₀1 hε0.le r_sub D_0 k
      have htri := supDist_triangle (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k)) w_e (z i)
      rw [supDist_symm _ w_e] at htri
      dsimp [D_i]; omega
    have hdt_cmp : (D_i : ℝ) / 2 ≤ ((D_0 + stepSchedule H₀ ε r_sub D_0 k : ℕ) : ℝ) ∧
        ((D_0 + stepSchedule H₀ ε r_sub D_0 k : ℕ) : ℝ) ≤ 2 * (D_i : ℝ) := by
      have hy₀_lo : ¬ supDist y₀ (z i) ≤ 5 * r + 4 * r_sub := fun hle =>
        (Finset.mem_sdiff.mp hy₀).2 ((mem_closedCube_iff_supDist (z i) y₀ _).mpr hle)
      have hy₀_hi := (mem_closedCube_iff_supDist (z i) y₀ _).mp (Finset.mem_sdiff.mp hy₀).1
      have hx_d := supDist_rayPt_center (z i) y₀ hMg1 hp_g (stepSchedule H₀ ε r_sub D_0 k)
      have hwx := (mem_closedCube_iff_supDist _ w_e _).mp hmem
      have hbk_le := stepB_le_rsub hH₀1 hε0.le r_sub D_0 k
      have htri1 := supDist_triangle w_e (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k)) (z i)
      have htri2 := supDist_triangle (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k)) w_e (z i)
      rw [supDist_symm _ w_e] at htri2
      have hnat1 : D_i ≤ 2 * (D_0 + stepSchedule H₀ ε r_sub D_0 k) := by dsimp [D_i]; omega
      have hnat2 : D_0 + stepSchedule H₀ ε r_sub D_0 k ≤ 2 * D_i := by dsimp [D_i]; omega
      have hc1 : (D_i : ℝ) ≤ 2 * ((D_0 + stepSchedule H₀ ε r_sub D_0 k : ℕ) : ℝ) := by exact_mod_cast hnat1
      have hc2 : ((D_0 + stepSchedule H₀ ε r_sub D_0 k : ℕ) : ℝ) ≤ 2 * (D_i : ℝ) := by exact_mod_cast hnat2
      exact ⟨by linarith, hc2⟩
    have hH_cmp1 : stepH H₀ ε r_sub D_0 k ≤ 2 * H_e := by
      unfold stepH; dsimp [H_e]
      refine max_le (by linarith [le_max_left H₀ ((D_i : ℝ) / (r_sub : ℝ))]) ?_
      have hdiv : ((D_0 + stepSchedule H₀ ε r_sub D_0 k : ℕ) : ℝ) / (r_sub : ℝ) ≤
          2 * ((D_i : ℝ) / (r_sub : ℝ)) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hdt_cmp.2 hr_sub_pos.le
      exact hdiv.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    have hH_cmp2 : H_e ≤ 2 * stepH H₀ ε r_sub D_0 k := by
      unfold stepH; dsimp [H_e]
      refine max_le (by linarith [le_max_left H₀ (((D_0 + stepSchedule H₀ ε r_sub D_0 k : ℕ) : ℝ) / (r_sub : ℝ))]) ?_
      have hdiv : (D_i : ℝ) / (r_sub : ℝ) ≤
          2 * (((D_0 + stepSchedule H₀ ε r_sub D_0 k : ℕ) : ℝ) / (r_sub : ℝ)) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith [hdt_cmp.1]) hr_sub_pos.le
      exact hdiv.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    have h2pow : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-ε) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hHe_pos : 0 < H_e := lt_of_lt_of_le hH₀_pos (le_max_left _ _)
    have hHk_pos : 0 < stepH H₀ ε r_sub D_0 k := lt_of_lt_of_le hH₀_pos (stepH_ge_H₀ _ _ _ _ _)
    have hBe2 := hB_ge_far i y₀ hy₀ p hp k hk hmem
    have hBk2 := hb_ge2 k hk
    have hBe_lb : (1 / 20 : ℝ) * (r_sub : ℝ) * H_e ^ (-ε) ≤ (B_e : ℝ) := by
      have := (Nat.lt_floor_add_one ((1 / 10 : ℝ) * (r_sub : ℝ) * H_e ^ (-ε))).le
      dsimp [B_e] at *; linarith
    have hBk_lb : (1 / 20 : ℝ) * (r_sub : ℝ) * (stepH H₀ ε r_sub D_0 k) ^ (-ε) ≤
        (stepB H₀ ε r_sub D_0 k : ℝ) := by
      have := (Nat.lt_floor_add_one ((1 / 10 : ℝ) * (r_sub : ℝ) * (stepH H₀ ε r_sub D_0 k) ^ (-ε))).le
      unfold stepB; linarith
    have hBe_ub : (B_e : ℝ) ≤ (1 / 10 : ℝ) * (r_sub : ℝ) * H_e ^ (-ε) :=
      Nat.floor_le (by positivity)
    have hBk_ub : (stepB H₀ ε r_sub D_0 k : ℝ) ≤
        (1 / 10 : ℝ) * (r_sub : ℝ) * (stepH H₀ ε r_sub D_0 k) ^ (-ε) :=
      Nat.floor_le (by positivity)
    have hpow1 : (1 / 2 : ℝ) * H_e ^ (-ε) ≤ (stepH H₀ ε r_sub D_0 k) ^ (-ε) :=
      (mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hHe_pos.le _)).trans
        ((Real.mul_rpow (by norm_num) hHe_pos.le).symm.trans_le
          (Real.rpow_le_rpow_of_nonpos hHk_pos hH_cmp1 (by linarith)))
    have hpow2 : (1 / 2 : ℝ) * (stepH H₀ ε r_sub D_0 k) ^ (-ε) ≤ H_e ^ (-ε) :=
      (mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hHk_pos.le _)).trans
        ((Real.mul_rpow (by norm_num) hHk_pos.le).symm.trans_le
          (Real.rpow_le_rpow_of_nonpos hHe_pos hH_cmp2 (by linarith)))
    have h1 : (B_e : ℝ) ≤ 4 * (stepB H₀ ε r_sub D_0 k : ℝ) := by nlinarith
    have h2 : (stepB H₀ ε r_sub D_0 k : ℝ) ≤ 4 * (B_e : ℝ) := by nlinarith
    refine ⟨hD_i_lo, by exact_mod_cast h1, by exact_mod_cast h2, hBe_lb,
      Nat.le_floor (by linarith)⟩
  -- For any fixed `i` and `y₀`, the inner `(p, k)` average is bounded by `72 * (B_e / 4)^(-3)` times hit fraction:
  have hinner_pk : ∀ (i : Fin n) (y₀ : Site), y₀ ∈ shellSetPlus r r_sub (z i) →
      let D_i := supDist w_e (z i)
      let H_e := max H₀ ((D_i : ℝ) / (r_sub : ℝ))
      let B_e := ⌊(1 / 10 : ℝ) * (r_sub : ℝ) * H_e ^ (-ε)⌋₊
      (((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
        ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
          ∑ k ∈ Finset.range k_star,
            if w_e ∈ closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                (stepB H₀ ε r_sub D_0 k)
            then ((closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                (stepB H₀ ε r_sub D_0 k)).card : ℝ)⁻¹
            else 0) ≤
      if ∃ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀, ∃ k < k_star,
          w_e ∈ closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
            (stepB H₀ ε r_sub D_0 k)
      then 18 * ((B_e : ℝ) / 4) ^ (-(3 : ℝ)) *
        ((((coneGrid M_g).filter fun p =>
            ∃ t : ℕ, rayPt (z i) y₀ M_g p t ∈ closedCube w_e (4 * B_e)).card : ℝ) /
          ((coneGrid M_g).card : ℝ))
      else 0 := by
    intro i y₀ hy₀ D_i H_e B_e
    split_ifs with hex
    · obtain ⟨p_w, hp_w, k_w, hk_w, hmem_w⟩ := hex
      obtain ⟨_, _, _, _, hBe1⟩ := hB_cmp i y₀ hy₀ p_w hp_w k_w hk_w hmem_w
      have hBe_pos : (0 : ℝ) < (B_e : ℝ) := Nat.cast_pos.mpr hBe1
      have hG_half := hgood_half i y₀ hy₀
      have hG_pos : (0 : ℝ) < ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ) := by linarith
      have hG_inv : ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ ≤
          2 * ((coneGrid M_g).card : ℝ)⁻¹ := by
        rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hG_pos hMg_grid_pos]
        linarith
      let HitP := (coneGrid M_g).filter fun p =>
        ∃ t : ℕ, rayPt (z i) y₀ M_g p t ∈ closedCube w_e (4 * B_e)
      have hsum_p :
          (∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
            ∑ k ∈ Finset.range k_star,
              if w_e ∈ closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                  (stepB H₀ ε r_sub D_0 k)
              then ((closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                  (stepB H₀ ε r_sub D_0 k)).card : ℝ)⁻¹
              else 0) ≤
          (HitP.card : ℝ) * (9 * ((B_e : ℝ) / 4) ^ (-(3 : ℝ))) := by
        have hper_p : ∀ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
            (∑ k ∈ Finset.range k_star,
              if w_e ∈ closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                  (stepB H₀ ε r_sub D_0 k)
              then ((closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                  (stepB H₀ ε r_sub D_0 k)).card : ℝ)⁻¹
              else 0) ≤
            if p ∈ HitP then 9 * ((B_e : ℝ) / 4) ^ (-(3 : ℝ)) else 0 := by
          intro p hp
          have hp_g : p ∈ coneGrid M_g := (Finset.mem_filter.mp hp).1
          by_cases hpHit : p ∈ HitP
          · rw [if_pos hpHit]
            rw [← Finset.sum_filter]
            have hle_each : ∀ k ∈ (Finset.range k_star).filter (fun k =>
                w_e ∈ closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                  (stepB H₀ ε r_sub D_0 k)),
                ((closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                  (stepB H₀ ε r_sub D_0 k)).card : ℝ)⁻¹ ≤ ((B_e : ℝ) / 4) ^ (-(3 : ℝ)) := by
              intro k hk
              obtain ⟨hk_lt, hmem_k⟩ := Finset.mem_filter.mp hk
              obtain ⟨_, hBe_le_4bk, _, _, _⟩ := hB_cmp i y₀ hy₀ p hp k (Finset.mem_range.mp hk_lt) hmem_k
              rw [card_closedCube]
              have h4bk : (B_e : ℝ) / 4 ≤ (2 * (stepB H₀ ε r_sub D_0 k : ℝ) + 1) := by
                have hc : (B_e : ℝ) ≤ 4 * (stepB H₀ ε r_sub D_0 k : ℝ) := by exact_mod_cast hBe_le_4bk
                linarith
              have hpow : ((B_e : ℝ) / 4) ^ 3 ≤ ((2 * stepB H₀ ε r_sub D_0 k + 1) ^ 3 : ℕ) := by
                push_cast; exact pow_le_pow_left₀ (by positivity) h4bk 3
              rw [Real.rpow_neg (by positivity), show ((B_e : ℝ) / 4) ^ (3 : ℝ) = ((B_e : ℝ) / 4) ^ 3 by norm_cast]
              exact inv_anti₀ (by positivity) hpow
            have hhit9 := step_hit_card_le_nine hH₀2 hε0 hε1 hr_sub1 hMg1 (z i) y₀ w_e hp_g hb_ge2
            calc (∑ k ∈ (Finset.range k_star).filter _, _)
                ≤ ∑ _k ∈ (Finset.range k_star).filter _, ((B_e : ℝ) / 4) ^ (-(3 : ℝ)) :=
                  Finset.sum_le_sum hle_each
              _ = (((Finset.range k_star).filter _).card : ℝ) * ((B_e : ℝ) / 4) ^ (-(3 : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ 9 * ((B_e : ℝ) / 4) ^ (-(3 : ℝ)) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hhit9) (by positivity)
          · rw [if_neg hpHit]
            refine le_of_eq (Finset.sum_eq_zero fun k hk => ?_)
            rw [if_neg]; intro hmem_k
            apply hpHit
            obtain ⟨_, _, hbk_le_4Be, _, _⟩ :=
              hB_cmp i y₀ hy₀ p hp k (Finset.mem_range.mp hk) hmem_k
            refine Finset.mem_filter.mpr ⟨hp_g, stepSchedule H₀ ε r_sub D_0 k, ?_⟩
            rw [mem_closedCube_iff_supDist, supDist_symm]
            have hdist := (mem_closedCube_iff_supDist _ w_e _).mp hmem_k
            dsimp only [D_i, H_e, B_e] at hbk_le_4Be ⊢
            omega
        calc _ ≤ ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
                if p ∈ HitP then 9 * ((B_e : ℝ) / 4) ^ (-(3 : ℝ)) else 0 :=
              Finset.sum_le_sum hper_p
          _ = ((goodCone r r_sub C₂_A2 M_g z i y₀).filter (· ∈ HitP)).card *
                (9 * ((B_e : ℝ) / 4) ^ (-(3 : ℝ))) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          _ ≤ (HitP.card : ℝ) * (9 * ((B_e : ℝ) / 4) ^ (-(3 : ℝ))) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast Finset.card_le_card (fun p hp => (Finset.mem_filter.mp hp).2)
      calc _ ≤ (2 * ((coneGrid M_g).card : ℝ)⁻¹) * ((HitP.card : ℝ) * (9 * ((B_e : ℝ) / 4) ^ (-(3 : ℝ)))) :=
            mul_le_mul hG_inv hsum_p
              (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun k _ => by
                split_ifs
                · exact inv_nonneg.mpr (Nat.cast_nonneg _)
                · exact le_rfl)
              (mul_nonneg zero_le_two (inv_nonneg.mpr (Nat.cast_nonneg _)))
        _ = 18 * ((B_e : ℝ) / 4) ^ (-(3 : ℝ)) * ((HitP.card : ℝ) / ((coneGrid M_g).card : ℝ)) := by
            rw [div_eq_mul_inv]; ring
    · refine le_of_eq (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun p hp =>
        Finset.sum_eq_zero fun k hk => ?_))
      rw [if_neg]; intro hmem
      exact hex ⟨p, hp, k, Finset.mem_range.mp hk, hmem⟩
  -- Case A (`I_near`): at most ONE patch `i` satisfies `supDist w_e (z i) ≤ 2 * D_0`!
  have hNear_card : I_near.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ => ?_
    by_contra hne
    have h1 := (Finset.mem_filter.mp hi₁).2
    have h2 := (Finset.mem_filter.mp hi₂).2
    have hsep_12 := hsep i₁ i₂ hne
    have h100r : 100 * r ≤ supDist (z i₁) (z i₂) := by
      have : (100 : ℝ) * (r : ℝ) ≤ (supDist (z i₁) (z i₂) : ℝ) :=
        (mul_le_mul_of_nonneg_right (hH₀.trans hH_ge) hr_pos.le).trans hsep_12
      exact_mod_cast this
    have htri := supDist_triangle (z i₁) w_e (z i₂)
    rw [supDist_symm (z i₁) w_e] at htri
    rw [hD0_eq] at h1 h2
    omega
  have hNear_per_i : ∀ i ∈ I_near,
      (((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
      ∑ y₀ ∈ shellSetPlus r r_sub (z i),
        ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
        ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
          ∑ k ∈ Finset.range k_star,
            if w_e ∈ closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                (stepB H₀ ε r_sub D_0 k)
            then ((closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                (stepB H₀ ε r_sub D_0 k)).card : ℝ)⁻¹
            else 0) ≤
      10 ^ 13 * ((K_sh : ℝ) + 1) ^ 2 * H₀ ^ ε * (r_sub : ℝ) ^ (-(3 : ℝ)) := by
    intro i hi
    have hDi_le : supDist w_e (z i) ≤ 2 * D_0 := (Finset.mem_filter.mp hi).2
    set D_i := supDist w_e (z i)
    set H_e := max H₀ ((D_i : ℝ) / (r_sub : ℝ))
    set B_e := ⌊(1 / 10 : ℝ) * (r_sub : ℝ) * H_e ^ (-ε)⌋₊
    by_cases hex_i : ∃ y₀ ∈ shellSetPlus r r_sub (z i),
        ∃ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀, ∃ k < k_star,
          w_e ∈ closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
            (stepB H₀ ε r_sub D_0 k)
    · obtain ⟨y_w, hy_w, p_w, hp_w, k_w, hk_w, hmem_w⟩ := hex_i
      obtain ⟨hDi_lo, _, _, hBe_lb, hBe1_raw⟩ := hB_cmp i y_w hy_w p_w hp_w k_w hk_w hmem_w
      have hBe1 : 1 ≤ B_e := hBe1_raw
      have hBe_pos : (0 : ℝ) < (B_e : ℝ) := Nat.cast_pos.mpr hBe1
      have hsh_lb : (r_sub : ℝ) ^ 3 ≤ ((shellSet r r_sub (z i)).card : ℝ) :=
        (shellSetPlus_div_shellSet_le hr_sub1 hr_le (z i)).1
      have hsh_inv : ((shellSet r r_sub (z i)).card : ℝ)⁻¹ ≤ (r_sub : ℝ) ^ (-(3 : ℝ)) := by
        rw [Real.rpow_neg hr_sub_pos.le, show (r_sub : ℝ) ^ (3 : ℝ) = (r_sub : ℝ) ^ 3 by norm_cast]
        exact inv_anti₀ (pow_pos hr_sub_pos 3) hsh_lb
      -- Split `y₀ ∈ shellSetPlus` into `supDist w_e y₀ < 8 * (4 * B_e + 1)` and `≥ 8 * (4 * B_e + 1)`:
      let Y_close := (shellSetPlus r r_sub (z i)).filter fun y₀ => supDist w_e y₀ < 8 * (4 * B_e + 1)
      let Y_mid := (shellSetPlus r r_sub (z i)).filter fun y₀ => 8 * (4 * B_e + 1) ≤ supDist w_e y₀
      have hY_sum : (∑ y₀ ∈ shellSetPlus r r_sub (z i),
          ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
          ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
            ∑ k ∈ Finset.range k_star,
              if w_e ∈ closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                  (stepB H₀ ε r_sub D_0 k)
              then ((closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                  (stepB H₀ ε r_sub D_0 k)).card : ℝ)⁻¹
              else 0) ≤
          (∑ y₀ ∈ Y_close, 18 * ((B_e : ℝ) / 4) ^ (-(3 : ℝ))) +
          (∑ y₀ ∈ Y_mid, 18 * ((B_e : ℝ) / 4) ^ (-(3 : ℝ)) *
            (111 * (((4 * B_e + 1 : ℕ) : ℝ) / (supDist w_e y₀ : ℝ)) ^ 2)) := by
        have hpartY : shellSetPlus r r_sub (z i) = Y_close ∪ Y_mid := by
          ext y₀; dsimp only [Y_close, Y_mid]
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          constructor
          · intro hy; by_cases hlt : supDist w_e y₀ < 8 * (4 * B_e + 1)
            · exact Or.inl ⟨hy, hlt⟩
            · exact Or.inr ⟨hy, by omega⟩
          · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
        have hdisjY : Disjoint Y_close Y_mid := by
          rw [Finset.disjoint_left]; intro y₀ h1 h2
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        rw [hpartY, Finset.sum_union hdisjY]
        refine add_le_add (Finset.sum_le_sum fun y₀ hy₀ => ?_) (Finset.sum_le_sum fun y₀ hy₀ => ?_)
        · have hy₀_sh := (Finset.mem_filter.mp hy₀).1
          refine (hinner_pk i y₀ hy₀_sh).trans ?_
          split_ifs
          · have hfrac : (((coneGrid M_g).filter fun p =>
                ∃ t : ℕ, rayPt (z i) y₀ M_g p t ∈ closedCube w_e (4 * B_e)).card : ℝ) /
                ((coneGrid M_g).card : ℝ) ≤ 1 := by
              apply (div_le_one hMg_grid_pos).mpr
              exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
            calc 18 * ((B_e : ℝ) / 4) ^ (-(3 : ℝ)) * _
                ≤ 18 * ((B_e : ℝ) / 4) ^ (-(3 : ℝ)) * 1 :=
                  mul_le_mul_of_nonneg_left hfrac (by positivity)
              _ = 18 * ((B_e : ℝ) / 4) ^ (-(3 : ℝ)) := mul_one _
          · positivity
        · have hy₀_sh := (Finset.mem_filter.mp hy₀).1
          have h8B : 8 * (4 * B_e + 1) ≤ supDist w_e y₀ := (Finset.mem_filter.mp hy₀).2
          refine (hinner_pk i y₀ hy₀_sh).trans ?_
          split_ifs
          · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hhit := cone_hit_card_le (z i) y₀ w_e h8B le_rfl (hMg_ge i y₀ hy₀_sh)
            exact (div_le_iff₀ hMg_grid_pos).mpr hhit
          · positivity
      -- Bound `Y_close` sum (`≤ 18 * 64 * 81^3 ≤ 10^9`):
      have hYc_ub : (∑ _y₀ ∈ Y_close, 18 * ((B_e : ℝ) / 4) ^ (-(3 : ℝ))) ≤ 10 ^ 9 := by
        have hYc_sub : Y_close ⊆ closedCube w_e (32 * B_e + 8) := by
          intro y₀ hy₀
          rw [mem_closedCube_iff_supDist, supDist_symm]
          have hlt : supDist w_e y₀ < 8 * (4 * B_e + 1) := (Finset.mem_filter.mp hy₀).2
          omega
        have hYc_card : (Y_close.card : ℝ) ≤ (81 * (B_e : ℝ)) ^ 3 := by
          have hc := Finset.card_le_card hYc_sub
          rw [card_closedCube] at hc
          have hside : 2 * (32 * B_e + 8) + 1 ≤ 81 * B_e := by omega
          have hnat : Y_close.card ≤ (81 * B_e) ^ 3 := hc.trans (Nat.pow_le_pow_left hside 3)
          have hcast : (Y_close.card : ℝ) ≤ ((81 * B_e : ℕ) : ℝ) ^ 3 := by exact_mod_cast hnat
          simpa [Nat.cast_mul] using hcast
        rw [Finset.sum_const, nsmul_eq_mul]
        have hpow_eq : ((B_e : ℝ) / 4) ^ (-(3 : ℝ)) = 64 / (B_e : ℝ) ^ 3 := by
          rw [Real.rpow_neg (by positivity), show ((B_e : ℝ) / 4) ^ (3 : ℝ) = ((B_e : ℝ) / 4) ^ 3 by norm_cast]
          field_simp [hBe_pos.ne']; ring
        rw [hpow_eq]
        calc (Y_close.card : ℝ) * (18 * (64 / (B_e : ℝ) ^ 3))
            ≤ (81 * (B_e : ℝ)) ^ 3 * (18 * (64 / (B_e : ℝ) ^ 3)) :=
              mul_le_mul_of_nonneg_right hYc_card (by positivity)
          _ = 81 ^ 3 * 18 * 64 := by field_simp [hBe_pos.ne']
          _ ≤ 10 ^ 9 := by norm_num
      -- Bound `Y_mid` sum (`≤ 18 * 64 * 111 * 25 * 26 * 3 * 7100 * (K_sh + 1)^2 * H₀^ε ≤ 2e12 * ...`):
      have hYm_ub : (∑ y₀ ∈ Y_mid, 18 * ((B_e : ℝ) / 4) ^ (-(3 : ℝ)) *
            (111 * (((4 * B_e + 1 : ℕ) : ℝ) / (supDist w_e y₀ : ℝ)) ^ 2)) ≤
          2 * 10 ^ 12 * ((K_sh : ℝ) + 1) ^ 2 * H₀ ^ ε := by
        have hYm_sub : Y_mid ⊆ closedCube w_e (3 * D_0) := by
          intro y₀ hy₀
          rw [mem_closedCube_iff_supDist, supDist_symm]
          have hy₀_d := (mem_closedCube_iff_supDist (z i) y₀ _).mp
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy₀).1).1
          have htri := supDist_triangle w_e (z i) y₀
          rw [supDist_symm (z i) y₀] at htri
          have hDi_eq : D_i = supDist w_e (z i) := rfl
          omega
        have hYm_pos : ∀ y₀ ∈ Y_mid, 1 ≤ supDist w_e y₀ := fun y₀ hy₀ => by
          have := (Finset.mem_filter.mp hy₀).2; omega
        have hsum_inv := sum_inv_supDist_sq_le_of_sphere w_e hYm_sub hYm_pos
        have hpow_eq : ((B_e : ℝ) / 4) ^ (-(3 : ℝ)) = 64 / (B_e : ℝ) ^ 3 := by
          rw [Real.rpow_neg (by positivity), show ((B_e : ℝ) / 4) ^ (3 : ℝ) = ((B_e : ℝ) / 4) ^ 3 by norm_cast]
          field_simp [hBe_pos.ne']; ring
        have h4Be1 : ((4 * B_e + 1 : ℕ) : ℝ) ≤ 5 * (B_e : ℝ) := by
          have : 4 * B_e + 1 ≤ 5 * B_e := by omega
          exact_mod_cast this
        have hHe_ub : H_e ≤ 22 * ((K_sh : ℝ) + 1) * H₀ := by
          dsimp [H_e]
          have hDi_R : (D_i : ℝ) / (r_sub : ℝ) ≤ 22 * ((K_sh : ℝ) + 1) := by
            have hnat : D_i ≤ 2 * (5 * K_sh * r_sub + 11 * r_sub) := by
              have : 5 * r ≤ 5 * K_sh * r_sub := by nlinarith only [hr_le]
              rw [hD0_eq] at hDi_le; omega
            have hc : (D_i : ℝ) ≤ (10 * (K_sh : ℝ) + 22) * (r_sub : ℝ) := by
              have : (D_i : ℝ) ≤ ((2 * (5 * K_sh * r_sub + 11 * r_sub) : ℕ) : ℝ) := by exact_mod_cast hnat
              push_cast at this; linarith only [this]
            have hK_nn : (0 : ℝ) ≤ (K_sh : ℝ) := Nat.cast_nonneg _
            rw [div_le_iff₀ hr_sub_pos]; nlinarith only [hc, hr_sub_pos, hK_nn]
          have hK_nn : (0 : ℝ) ≤ (K_sh : ℝ) := Nat.cast_nonneg _
          refine max_le (by nlinarith only [hH₀, hK_nn]) (by nlinarith only [hDi_R, hH₀, hK_nn])
        have hD0_ub : (D_0 : ℝ) ≤ 16 * (K_sh : ℝ) * (r_sub : ℝ) := by
          have hnat : D_0 ≤ 16 * K_sh * r_sub := by
            have h5 : 5 * r ≤ 5 * K_sh * r_sub := by nlinarith only [hr_le]
            have h11 : 11 * r_sub ≤ 11 * K_sh * r_sub := by nlinarith only [hK_sh, hr_sub1]
            rw [hD0_eq]; nlinarith only [h5, h11]
          exact_mod_cast hnat
        have hHe_eps : H_e ^ ε ≤ 22 * ((K_sh : ℝ) + 1) * H₀ ^ ε := by
          have h1 := Real.rpow_le_rpow (by positivity) hHe_ub hε0.le
          rw [Real.mul_rpow (by positivity) hH₀_pos.le] at h1
          have h2 : (22 * ((K_sh : ℝ) + 1)) ^ ε ≤ 22 * ((K_sh : ℝ) + 1) := by
            calc (22 * ((K_sh : ℝ) + 1)) ^ ε
                ≤ (22 * ((K_sh : ℝ) + 1)) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) K_sh]) (by linarith)
              _ = 22 * ((K_sh : ℝ) + 1) := Real.rpow_one _
          exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hH₀_pos.le _))
        have hD0_div_Be : (D_0 : ℝ) / (B_e : ℝ) ≤ 7100 * ((K_sh : ℝ) + 1) ^ 2 * H₀ ^ ε := by
          have hinv_Be : (B_e : ℝ)⁻¹ ≤ 20 * H_e ^ ε / (r_sub : ℝ) := by
            rw [inv_eq_one_div, div_le_div_iff₀ hBe_pos hr_sub_pos]
            have h1 := mul_le_mul_of_nonneg_right hBe_lb (Real.rpow_pos_of_pos (show 0 < H_e from lt_of_lt_of_le hH₀_pos (le_max_left _ _)) ε).le
            have hcancel : H_e ^ (-ε) * H_e ^ ε = 1 := by
              rw [← Real.rpow_add (lt_of_lt_of_le hH₀_pos (le_max_left _ _)), neg_add_cancel, Real.rpow_zero]
            have : (1 / 20 : ℝ) * (r_sub : ℝ) ≤ (B_e : ℝ) * H_e ^ ε := by
              calc (1 / 20 : ℝ) * (r_sub : ℝ)
                  = (1 / 20 : ℝ) * (r_sub : ℝ) * (H_e ^ (-ε) * H_e ^ ε) := by rw [hcancel, mul_one]
                _ = (1 / 20 : ℝ) * (r_sub : ℝ) * H_e ^ (-ε) * H_e ^ ε := by ring
                _ ≤ (B_e : ℝ) * H_e ^ ε := h1
            linarith
          calc (D_0 : ℝ) / (B_e : ℝ)
              = (D_0 : ℝ) * (B_e : ℝ)⁻¹ := div_eq_mul_inv _ _
            _ ≤ (16 * (K_sh : ℝ) * (r_sub : ℝ)) * (20 * H_e ^ ε / (r_sub : ℝ)) :=
                mul_le_mul hD0_ub hinv_Be (by positivity) (by positivity)
            _ = 320 * (K_sh : ℝ) * H_e ^ ε := by field_simp [hr_sub_pos.ne']; ring
            _ ≤ 320 * (K_sh : ℝ) * (22 * ((K_sh : ℝ) + 1) * H₀ ^ ε) :=
                mul_le_mul_of_nonneg_left hHe_eps (by positivity)
            _ ≤ 7100 * ((K_sh : ℝ) + 1) ^ 2 * H₀ ^ ε := by
                have hK_nn : (0 : ℝ) ≤ (K_sh : ℝ) := Nat.cast_nonneg _
                have hH_nn : 0 ≤ H₀ ^ ε := Real.rpow_nonneg hH₀_pos.le _
                nlinarith
        calc (∑ y₀ ∈ Y_mid, 18 * ((B_e : ℝ) / 4) ^ (-(3 : ℝ)) *
                (111 * (((4 * B_e + 1 : ℕ) : ℝ) / (supDist w_e y₀ : ℝ)) ^ 2))
            ≤ ∑ y₀ ∈ Y_mid, (18 * (64 / (B_e : ℝ) ^ 3) * (111 * (5 * (B_e : ℝ)) ^ 2)) *
                ((supDist w_e y₀ : ℝ) ^ 2)⁻¹ := by
              refine Finset.sum_le_sum fun y₀ _ => ?_
              rw [hpow_eq, div_pow, div_eq_mul_inv]
              have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) h4Be1 2
              have h1 := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 111))
                (by positivity : 0 ≤ ((supDist w_e y₀ : ℝ) ^ 2)⁻¹)
              have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 18 * (64 / (B_e : ℝ) ^ 3))
              calc 18 * (64 / (B_e : ℝ) ^ 3) * (111 * (((4 * B_e + 1 : ℕ) : ℝ) ^ 2 * ((supDist w_e y₀ : ℝ) ^ 2)⁻¹))
                  = 18 * (64 / (B_e : ℝ) ^ 3) * (111 * ((4 * B_e + 1 : ℕ) : ℝ) ^ 2 * ((supDist w_e y₀ : ℝ) ^ 2)⁻¹) := by ring
                _ ≤ 18 * (64 / (B_e : ℝ) ^ 3) * (111 * (5 * (B_e : ℝ)) ^ 2 * ((supDist w_e y₀ : ℝ) ^ 2)⁻¹) := h2
                _ = (18 * (64 / (B_e : ℝ) ^ 3) * (111 * (5 * (B_e : ℝ)) ^ 2)) * ((supDist w_e y₀ : ℝ) ^ 2)⁻¹ := by ring
          _ = (18 * (64 / (B_e : ℝ) ^ 3) * (111 * (5 * (B_e : ℝ)) ^ 2)) *
                ∑ y₀ ∈ Y_mid, ((supDist w_e y₀ : ℝ) ^ 2)⁻¹ := (Finset.mul_sum _ _ _).symm
          _ ≤ (18 * (64 / (B_e : ℝ) ^ 3) * (111 * (5 * (B_e : ℝ)) ^ 2)) * (26 * (3 * (D_0 : ℝ))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              simpa [Nat.cast_mul] using hsum_inv
          _ = (18 * 64 * 111 * 25 * 26 * 3) * ((D_0 : ℝ) / (B_e : ℝ)) := by
              field_simp [hBe_pos.ne']; ring
          _ ≤ (18 * 64 * 111 * 25 * 26 * 3) * (7100 * ((K_sh : ℝ) + 1) ^ 2 * H₀ ^ ε) :=
              mul_le_mul_of_nonneg_left hD0_div_Be (by positivity)
          _ ≤ 2 * 10 ^ 12 * ((K_sh : ℝ) + 1) ^ 2 * H₀ ^ ε := by
              have hnn : 0 ≤ ((K_sh : ℝ) + 1) ^ 2 * H₀ ^ ε := by positivity
              nlinarith
      have hH₀_eps_ge1 : 1 ≤ H₀ ^ ε := Real.one_le_rpow hH₀1 hε0.le
      have hK1_ge1 : (1 : ℝ) ≤ ((K_sh : ℝ) + 1) ^ 2 := by
        have : (1 : ℝ) ≤ (K_sh : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K_sh]
        nlinarith
      have hY_tot : (∑ y₀ ∈ shellSetPlus r r_sub (z i),
          ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
          ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
            ∑ k ∈ Finset.range k_star,
              if w_e ∈ closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                  (stepB H₀ ε r_sub D_0 k)
              then ((closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                  (stepB H₀ ε r_sub D_0 k)).card : ℝ)⁻¹
              else 0) ≤
          10 ^ 13 * ((K_sh : ℝ) + 1) ^ 2 * H₀ ^ ε := by
        have h1 : (10 ^ 9 : ℝ) ≤ 10 ^ 9 * (((K_sh : ℝ) + 1) ^ 2 * H₀ ^ ε) :=
          le_mul_of_one_le_right (by norm_num) (by nlinarith)
        linarith [hY_sum, hYc_ub, hYm_ub, h1]
      exact (mul_le_mul hsh_inv hY_tot
        (Finset.sum_nonneg fun _ _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
            split_ifs
            · exact inv_nonneg.mpr (Nat.cast_nonneg _)
            · exact le_rfl))
        (by positivity)).trans_eq (by ring)
    · have hzero : (∑ y₀ ∈ shellSetPlus r r_sub (z i),
          ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
          ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
            ∑ k ∈ Finset.range k_star,
              if w_e ∈ closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                  (stepB H₀ ε r_sub D_0 k)
              then ((closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                  (stepB H₀ ε r_sub D_0 k)).card : ℝ)⁻¹
              else 0) = 0 := by
        refine Finset.sum_eq_zero fun y₀ hy₀ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun p hp =>
          Finset.sum_eq_zero fun k hk => ?_)
        rw [if_neg]; intro hmem
        exact hex_i ⟨y₀, hy₀, p, hp, k, Finset.mem_range.mp hk, hmem⟩
      rw [hzero, mul_zero]; positivity
  -- Case B (`I_far`): `2 * D_0 < supDist w_e (z i)`, so `supDist w_e y₀ ≥ D_i / 2 ≥ 8 * (4 * B_e + 1)`!
  have hFar_per_i : ∀ i ∈ I_far,
      (((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
      ∑ y₀ ∈ shellSetPlus r r_sub (z i),
        ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
        ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
          ∑ k ∈ Finset.range k_star,
            if w_e ∈ closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                (stepB H₀ ε r_sub D_0 k)
            then ((closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                (stepB H₀ ε r_sub D_0 k)).card : ℝ)⁻¹
            else 0) ≤
      (10 ^ 13 * ((K_sh : ℝ) + 1) ^ 6) * H₀ ^ ε * (r_sub : ℝ) ^ (-(3 : ℝ)) *
        ((supDist w_e (z i) : ℝ) / (r : ℝ)) ^ (-2 + ε) := by
    intro i hi
    have hDi_gt : 2 * D_0 < supDist w_e (z i) := (Finset.mem_filter.mp hi).2
    set D_i := supDist w_e (z i)
    set H_e := max H₀ ((D_i : ℝ) / (r_sub : ℝ))
    set B_e := ⌊(1 / 10 : ℝ) * (r_sub : ℝ) * H_e ^ (-ε)⌋₊
    by_cases hex_i : ∃ y₀ ∈ shellSetPlus r r_sub (z i),
        ∃ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀, ∃ k < k_star,
          w_e ∈ closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
            (stepB H₀ ε r_sub D_0 k)
    · obtain ⟨y_w, hy_w, p_w, hp_w, k_w, hk_w, hmem_w⟩ := hex_i
      obtain ⟨hDi_lo, _, _, hBe_lb, hBe1_raw⟩ := hB_cmp i y_w hy_w p_w hp_w k_w hk_w hmem_w
      have hBe1 : 1 ≤ B_e := hBe1_raw
      have hBe_pos : (0 : ℝ) < (B_e : ℝ) := Nat.cast_pos.mpr hBe1
      have hDi_pos : (0 : ℝ) < (D_i : ℝ) := Nat.cast_pos.mpr (by omega)
      have hBe_le_rsub : B_e ≤ r_sub := by
        have h1 : H_e ^ (-ε) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (hH₀1.trans (le_max_left _ _)) (by linarith)
        have h2 : (B_e : ℝ) ≤ (r_sub : ℝ) := by
          dsimp [B_e]
          refine (Nat.floor_le (by positivity)).trans ?_
          nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1 / 10 : ℝ) * (r_sub : ℝ))]
        exact_mod_cast h2
      have hper_y₀ : ∀ y₀ ∈ shellSetPlus r r_sub (z i),
          (((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
            ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
              ∑ k ∈ Finset.range k_star,
                if w_e ∈ closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                    (stepB H₀ ε r_sub D_0 k)
                then ((closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                    (stepB H₀ ε r_sub D_0 k)).card : ℝ)⁻¹
                else 0) ≤
          18 * ((B_e : ℝ) / 4) ^ (-(3 : ℝ)) *
            (111 * (((4 * B_e + 1 : ℕ) : ℝ) / ((D_i / 2 : ℕ) : ℝ)) ^ 2) := by
        intro y₀ hy₀
        have hy₀_d := (mem_closedCube_iff_supDist (z i) y₀ _).mp (Finset.mem_sdiff.mp hy₀).1
        have htri := supDist_triangle w_e y₀ (z i)
        have hDi_eq : D_i = supDist w_e (z i) := rfl
        have hwy_ge : D_i / 2 ≤ supDist w_e y₀ := by omega
        have h8B : 8 * (4 * B_e + 1) ≤ D_i / 2 := by omega
        have hT_Mg : D_i / 2 ≤ M_g := hwy_ge.trans (hMg_ge i y₀ hy₀)
        refine (hinner_pk i y₀ hy₀).trans ?_
        split_ifs
        · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hhit := cone_hit_card_le (z i) y₀ w_e h8B hwy_ge hT_Mg
          exact (div_le_iff₀ hMg_grid_pos).mpr hhit
        · exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _))
            (mul_nonneg (by norm_num) (sq_nonneg _))
      have hsh_rat := (shellSetPlus_div_shellSet_le hr_sub1 hr_le (z i)).2
      have hsum_y :
          (((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
            ∑ y₀ ∈ shellSetPlus r r_sub (z i),
              ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
              ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
                ∑ k ∈ Finset.range k_star,
                  if w_e ∈ closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                      (stepB H₀ ε r_sub D_0 k)
                  then ((closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                      (stepB H₀ ε r_sub D_0 k)).card : ℝ)⁻¹
                  else 0) ≤
          (10 * (K_sh : ℝ) + 23) ^ 3 *
            (18 * ((B_e : ℝ) / 4) ^ (-(3 : ℝ)) *
              (111 * (((4 * B_e + 1 : ℕ) : ℝ) / ((D_i / 2 : ℕ) : ℝ)) ^ 2)) := by
        calc _ ≤ ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
              ∑ _y₀ ∈ shellSetPlus r r_sub (z i),
                (18 * ((B_e : ℝ) / 4) ^ (-(3 : ℝ)) *
                  (111 * (((4 * B_e + 1 : ℕ) : ℝ) / ((D_i / 2 : ℕ) : ℝ)) ^ 2)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_y₀) (inv_nonneg.mpr (Nat.cast_nonneg _))
          _ = (((shellSetPlus r r_sub (z i)).card : ℝ) / ((shellSet r r_sub (z i)).card : ℝ)) *
                (18 * ((B_e : ℝ) / 4) ^ (-(3 : ℝ)) *
                  (111 * (((4 * B_e + 1 : ℕ) : ℝ) / ((D_i / 2 : ℕ) : ℝ)) ^ 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_eq_div]
          _ ≤ _ := mul_le_mul_of_nonneg_right hsh_rat (by positivity)
      -- Simplify `B_e^(-3) * (4 B_e + 1)^2 / (D_i / 2)^2 ≤ C * (B_e)⁻¹ * D_i^(-2) ≤ C' * H₀^ε * r_sub^(-3) * (D_i / r)^(-2 + ε)`:
      have hpow_eq : ((B_e : ℝ) / 4) ^ (-(3 : ℝ)) = 64 / (B_e : ℝ) ^ 3 := by
        rw [Real.rpow_neg (by positivity), show ((B_e : ℝ) / 4) ^ (3 : ℝ) = ((B_e : ℝ) / 4) ^ 3 by norm_cast]
        field_simp [hBe_pos.ne']; ring
      have h4Be1 : ((4 * B_e + 1 : ℕ) : ℝ) ≤ 5 * (B_e : ℝ) := by
        have : 4 * B_e + 1 ≤ 5 * B_e := by omega
        exact_mod_cast this
      have hDi_half_lb : (D_i : ℝ) / 3 ≤ ((D_i / 2 : ℕ) : ℝ) := by
        have hnat : D_i ≤ 3 * (D_i / 2) := by omega
        have hc : (D_i : ℝ) ≤ 3 * ((D_i / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hDi_half_pos : (0 : ℝ) < ((D_i / 2 : ℕ) : ℝ) := by linarith
      have hHe_le : H_e ≤ H₀ * ((D_i : ℝ) / (r_sub : ℝ)) := by
        dsimp [H_e]
        have hge1 : (1 : ℝ) ≤ (D_i : ℝ) / (r_sub : ℝ) :=
          (one_le_div hr_sub_pos).mpr (by exact_mod_cast (by omega : r_sub ≤ D_i))
        exact max_le (le_mul_of_one_le_right hH₀_pos.le hge1)
          (le_mul_of_one_le_left (by positivity) hH₀1)
      have hinv_Be : (B_e : ℝ)⁻¹ ≤ 20 * H₀ ^ ε * ((D_i : ℝ) / (r_sub : ℝ)) ^ ε / (r_sub : ℝ) := by
        have hHe_pos : 0 < H_e := lt_of_lt_of_le hH₀_pos (le_max_left _ _)
        have hinv1 : (B_e : ℝ)⁻¹ ≤ 20 * H_e ^ ε / (r_sub : ℝ) := by
          rw [inv_eq_one_div, div_le_div_iff₀ hBe_pos hr_sub_pos]
          have h1 := mul_le_mul_of_nonneg_right hBe_lb (Real.rpow_pos_of_pos hHe_pos ε).le
          have hcancel : H_e ^ (-ε) * H_e ^ ε = 1 := by
            rw [← Real.rpow_add hHe_pos, neg_add_cancel, Real.rpow_zero]
          have : (1 / 20 : ℝ) * (r_sub : ℝ) ≤ (B_e : ℝ) * H_e ^ ε := by
            calc (1 / 20 : ℝ) * (r_sub : ℝ)
                = (1 / 20 : ℝ) * (r_sub : ℝ) * (H_e ^ (-ε) * H_e ^ ε) := by rw [hcancel, mul_one]
              _ = (1 / 20 : ℝ) * (r_sub : ℝ) * H_e ^ (-ε) * H_e ^ ε := by ring
              _ ≤ (B_e : ℝ) * H_e ^ ε := h1
          linarith
        have hHe_eps : H_e ^ ε ≤ H₀ ^ ε * ((D_i : ℝ) / (r_sub : ℝ)) ^ ε := by
          calc H_e ^ ε ≤ (H₀ * ((D_i : ℝ) / (r_sub : ℝ))) ^ ε :=
                Real.rpow_le_rpow hHe_pos.le hHe_le hε0.le
            _ = H₀ ^ ε * ((D_i : ℝ) / (r_sub : ℝ)) ^ ε :=
                Real.mul_rpow hH₀_pos.le (by positivity)
        calc (B_e : ℝ)⁻¹ ≤ 20 * H_e ^ ε / (r_sub : ℝ) := hinv1
          _ ≤ 20 * (H₀ ^ ε * ((D_i : ℝ) / (r_sub : ℝ)) ^ ε) / (r_sub : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hHe_eps (by norm_num)) hr_sub_pos.le
          _ = 20 * H₀ ^ ε * ((D_i : ℝ) / (r_sub : ℝ)) ^ ε / (r_sub : ℝ) := by ring
      have hrat_r : ((D_i : ℝ) / (r_sub : ℝ)) ^ ε * ((D_i : ℝ) ^ 2)⁻¹ ≤
          ((K_sh : ℝ) + 1) ^ 3 * (r_sub : ℝ) ^ (-(2 : ℝ)) * ((D_i : ℝ) / (r : ℝ)) ^ (-2 + ε) := by
        have hr_le_R : (r : ℝ) ≤ (K_sh : ℝ) * (r_sub : ℝ) := by exact_mod_cast hr_le
        have hDr_pos : 0 < (D_i : ℝ) / (r : ℝ) := div_pos hDi_pos hr_pos
        have hr_div_rsub : (r : ℝ) / (r_sub : ℝ) ≤ (K_sh : ℝ) + 1 := by
          rw [div_le_iff₀ hr_sub_pos]; nlinarith
        have h1 : ((D_i : ℝ) / (r_sub : ℝ)) ^ ε ≤ ((K_sh : ℝ) + 1) * ((D_i : ℝ) / (r : ℝ)) ^ ε := by
          have hrew : (D_i : ℝ) / (r_sub : ℝ) = ((r : ℝ) / (r_sub : ℝ)) * ((D_i : ℝ) / (r : ℝ)) := by
            field_simp [hr_pos.ne', hr_sub_pos.ne']
          rw [hrew, Real.mul_rpow (by positivity) hDr_pos.le]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hDr_pos.le _)
          calc ((r : ℝ) / (r_sub : ℝ)) ^ ε
              ≤ ((K_sh : ℝ) + 1) ^ ε := Real.rpow_le_rpow (by positivity) hr_div_rsub hε0.le
            _ ≤ ((K_sh : ℝ) + 1) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) K_sh]) (by linarith)
            _ = (K_sh : ℝ) + 1 := Real.rpow_one _
        have h2 : ((D_i : ℝ) ^ 2)⁻¹ = (r : ℝ) ^ (-(2 : ℝ)) * ((D_i : ℝ) / (r : ℝ)) ^ (-(2 : ℝ)) := by
          rw [Real.div_rpow hDi_pos.le hr_pos.le, Real.rpow_neg hr_pos.le, Real.rpow_neg hDi_pos.le]
          have hr2 : (r : ℝ) ^ (2 : ℝ) = (r : ℝ) ^ 2 := by norm_cast
          have hD2 : (D_i : ℝ) ^ (2 : ℝ) = (D_i : ℝ) ^ 2 := by norm_cast
          rw [hr2, hD2]; field_simp [hr_pos.ne', hDi_pos.ne']
        have h3 : (r : ℝ) ^ (-(2 : ℝ)) ≤ (r_sub : ℝ) ^ (-(2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hr_sub_pos (by exact_mod_cast (by omega : r_sub ≤ r)) (by norm_num)
        have hK_ge1 : (1 : ℝ) ≤ ((K_sh : ℝ) + 1) ^ 2 := by
          have : (1 : ℝ) ≤ (K_sh : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K_sh]
          nlinarith
        calc ((D_i : ℝ) / (r_sub : ℝ)) ^ ε * ((D_i : ℝ) ^ 2)⁻¹
            ≤ (((K_sh : ℝ) + 1) * ((D_i : ℝ) / (r : ℝ)) ^ ε) *
                ((r_sub : ℝ) ^ (-(2 : ℝ)) * ((D_i : ℝ) / (r : ℝ)) ^ (-(2 : ℝ))) := by
              rw [h2]
              exact mul_le_mul h1 (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hDr_pos.le _))
                (by positivity) (by positivity)
          _ = ((K_sh : ℝ) + 1) * (r_sub : ℝ) ^ (-(2 : ℝ)) *
                (((D_i : ℝ) / (r : ℝ)) ^ (-(2 : ℝ)) * ((D_i : ℝ) / (r : ℝ)) ^ ε) := by ring
          _ = ((K_sh : ℝ) + 1) * (r_sub : ℝ) ^ (-(2 : ℝ)) * ((D_i : ℝ) / (r : ℝ)) ^ (-2 + ε) := by
              rw [← Real.rpow_add hDr_pos]
          _ ≤ ((K_sh : ℝ) + 1) ^ 3 * (r_sub : ℝ) ^ (-(2 : ℝ)) * ((D_i : ℝ) / (r : ℝ)) ^ (-2 + ε) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
              nlinarith [Nat.cast_nonneg (α := ℝ) K_sh]
      have hK_cube : (10 * (K_sh : ℝ) + 23) ^ 3 ≤ 23 ^ 3 * ((K_sh : ℝ) + 1) ^ 3 := by
        have h1 : 10 * (K_sh : ℝ) + 23 ≤ 23 * ((K_sh : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) K_sh]
        calc (10 * (K_sh : ℝ) + 23) ^ 3
            ≤ (23 * ((K_sh : ℝ) + 1)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
          _ = 23 ^ 3 * ((K_sh : ℝ) + 1) ^ 3 := by ring
      have hsq_frac : (((4 * B_e + 1 : ℕ) : ℝ) / ((D_i / 2 : ℕ) : ℝ)) ^ 2 ≤
          225 * (B_e : ℝ) ^ 2 * ((D_i : ℝ) ^ 2)⁻¹ := by
        have hdiv : ((4 * B_e + 1 : ℕ) : ℝ) / ((D_i / 2 : ℕ) : ℝ) ≤ 15 * (B_e : ℝ) / (D_i : ℝ) := by
          rw [div_le_div_iff₀ hDi_half_pos hDi_pos]; nlinarith
        calc (((4 * B_e + 1 : ℕ) : ℝ) / ((D_i / 2 : ℕ) : ℝ)) ^ 2
            ≤ (15 * (B_e : ℝ) / (D_i : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hdiv 2
          _ = 225 * (B_e : ℝ) ^ 2 * ((D_i : ℝ) ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]; ring
      have hrsub_pow : (r_sub : ℝ)⁻¹ * (r_sub : ℝ) ^ (-(2 : ℝ)) = (r_sub : ℝ) ^ (-(3 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hr_sub_pos]; norm_num
      refine hsum_y.trans ?_
      calc (10 * (K_sh : ℝ) + 23) ^ 3 *
            (18 * ((B_e : ℝ) / 4) ^ (-(3 : ℝ)) *
              (111 * (((4 * B_e + 1 : ℕ) : ℝ) / ((D_i / 2 : ℕ) : ℝ)) ^ 2))
          ≤ (23 ^ 3 * ((K_sh : ℝ) + 1) ^ 3) *
              (18 * (64 / (B_e : ℝ) ^ 3) * (111 * (225 * (B_e : ℝ) ^ 2 * ((D_i : ℝ) ^ 2)⁻¹))) := by
            rw [hpow_eq]
            refine mul_le_mul hK_cube
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_frac (by norm_num)) (by positivity))
              (by positivity) (by positivity)
        _ = (23 ^ 3 * 18 * 64 * 111 * 225) * ((K_sh : ℝ) + 1) ^ 3 * (B_e : ℝ)⁻¹ * ((D_i : ℝ) ^ 2)⁻¹ := by
            field_simp [hBe_pos.ne']
        _ ≤ (23 ^ 3 * 18 * 64 * 111 * 225) * ((K_sh : ℝ) + 1) ^ 3 *
              (20 * H₀ ^ ε * ((D_i : ℝ) / (r_sub : ℝ)) ^ ε / (r_sub : ℝ)) * ((D_i : ℝ) ^ 2)⁻¹ := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hinv_Be (by positivity)) (by positivity)
        _ = (23 ^ 3 * 18 * 64 * 111 * 225 * 20) * ((K_sh : ℝ) + 1) ^ 3 * H₀ ^ ε * (r_sub : ℝ)⁻¹ *
              (((D_i : ℝ) / (r_sub : ℝ)) ^ ε * ((D_i : ℝ) ^ 2)⁻¹) := by
            rw [div_eq_mul_inv]; ring
        _ ≤ (23 ^ 3 * 18 * 64 * 111 * 225 * 20) * ((K_sh : ℝ) + 1) ^ 3 * H₀ ^ ε * (r_sub : ℝ)⁻¹ *
              (((K_sh : ℝ) + 1) ^ 3 * (r_sub : ℝ) ^ (-(2 : ℝ)) * ((D_i : ℝ) / (r : ℝ)) ^ (-2 + ε)) := by
            refine mul_le_mul_of_nonneg_left hrat_r (by positivity)
        _ = (23 ^ 3 * 18 * 64 * 111 * 225 * 20) * ((K_sh : ℝ) + 1) ^ 6 * H₀ ^ ε *
              ((r_sub : ℝ)⁻¹ * (r_sub : ℝ) ^ (-(2 : ℝ))) * ((D_i : ℝ) / (r : ℝ)) ^ (-2 + ε) := by ring
        _ = (23 ^ 3 * 18 * 64 * 111 * 225 * 20) * ((K_sh : ℝ) + 1) ^ 6 * H₀ ^ ε *
              (r_sub : ℝ) ^ (-(3 : ℝ)) * ((D_i : ℝ) / (r : ℝ)) ^ (-2 + ε) := by rw [hrsub_pow]
        _ ≤ (10 ^ 13 * ((K_sh : ℝ) + 1) ^ 6) * H₀ ^ ε * (r_sub : ℝ) ^ (-(3 : ℝ)) *
              ((D_i : ℝ) / (r : ℝ)) ^ (-2 + ε) := by
            have hconst : (23 ^ 3 * 18 * 64 * 111 * 225 * 20 : ℝ) ≤ 10 ^ 13 := by norm_num
            have htail_nn : 0 ≤ ((K_sh : ℝ) + 1) ^ 6 * H₀ ^ ε * (r_sub : ℝ) ^ (-(3 : ℝ)) *
                ((D_i : ℝ) / (r : ℝ)) ^ (-2 + ε) := by positivity
            nlinarith
    · have hzero : (∑ y₀ ∈ shellSetPlus r r_sub (z i),
          ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
          ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
            ∑ k ∈ Finset.range k_star,
              if w_e ∈ closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                  (stepB H₀ ε r_sub D_0 k)
              then ((closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                  (stepB H₀ ε r_sub D_0 k)).card : ℝ)⁻¹
              else 0) = 0 := by
        refine Finset.sum_eq_zero fun y₀ hy₀ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun p hp =>
          Finset.sum_eq_zero fun k hk => ?_)
        rw [if_neg]; intro hmem
        exact hex_i ⟨y₀, hy₀, p, hp, k, Finset.mem_range.mp hk, hmem⟩
      rw [hzero, mul_zero]; positivity
  -- Combine Case A (`I_near`, `card ≤ 1`) and Case B (`I_far`, via `dyadic_patch_power_sum_le`):
  have hFar_sub : I_far ⊆ Finset.univ.filter (fun i : Fin n => (1 : ℝ) * (r : ℝ) ≤ (supDist w_e (z i) : ℝ)) := by
    intro i hi
    have hgt := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    rw [one_mul]; exact_mod_cast (by omega : r ≤ supDist w_e (z i))
  have hdyad_far := dyadic_patch_power_sum_le hr1 ha1 hε0.le haε hC₄ le_rfl hgrow w_e
  rw [Real.one_rpow, mul_one] at hdyad_far
  have hNear_sum :
      (∑ i ∈ I_near,
        ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
        ∑ y₀ ∈ shellSetPlus r r_sub (z i),
          ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
          ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
            ∑ k ∈ Finset.range k_star,
              if w_e ∈ closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                  (stepB H₀ ε r_sub D_0 k)
              then ((closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                  (stepB H₀ ε r_sub D_0 k)).card : ℝ)⁻¹
              else 0) ≤
      (10 ^ 13 * ((K_sh : ℝ) + 1) ^ 6) * H₀ ^ ε * (r_sub : ℝ) ^ (-(3 : ℝ)) := by
    calc _ ≤ ∑ _i ∈ I_near, 10 ^ 13 * ((K_sh : ℝ) + 1) ^ 2 * H₀ ^ ε * (r_sub : ℝ) ^ (-(3 : ℝ)) :=
          Finset.sum_le_sum hNear_per_i
      _ = (I_near.card : ℝ) * (10 ^ 13 * ((K_sh : ℝ) + 1) ^ 2 * H₀ ^ ε * (r_sub : ℝ) ^ (-(3 : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * (10 ^ 13 * ((K_sh : ℝ) + 1) ^ 2 * H₀ ^ ε * (r_sub : ℝ) ^ (-(3 : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hNear_card) (by positivity)
      _ ≤ (10 ^ 13 * ((K_sh : ℝ) + 1) ^ 6) * H₀ ^ ε * (r_sub : ℝ) ^ (-(3 : ℝ)) := by
          have hK_pow : ((K_sh : ℝ) + 1) ^ 2 ≤ ((K_sh : ℝ) + 1) ^ 6 := by
            have : (1 : ℝ) ≤ (K_sh : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K_sh]
            exact pow_le_pow_right₀ this (by norm_num)
          have hrest : 0 ≤ 10 ^ 13 * (H₀ ^ ε * (r_sub : ℝ) ^ (-(3 : ℝ))) := by positivity
          nlinarith
  have hFar_sum :
      (∑ i ∈ I_far,
        ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
        ∑ y₀ ∈ shellSetPlus r r_sub (z i),
          ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
          ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
            ∑ k ∈ Finset.range k_star,
              if w_e ∈ closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                  (stepB H₀ ε r_sub D_0 k)
              then ((closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                  (stepB H₀ ε r_sub D_0 k)).card : ℝ)⁻¹
              else 0) ≤
      (10 ^ 13 * ((K_sh : ℝ) + 1) ^ 6) *
        (C₄ * (2 : ℝ) ^ a * (1 - (2 : ℝ) ^ (a + ε - 2))⁻¹) *
        H₀ ^ ε * (r_sub : ℝ) ^ (-(3 : ℝ)) := by
    calc _ ≤ ∑ i ∈ I_far,
            ((10 ^ 13 * ((K_sh : ℝ) + 1) ^ 6) * H₀ ^ ε * (r_sub : ℝ) ^ (-(3 : ℝ))) *
              ((supDist w_e (z i) : ℝ) / (r : ℝ)) ^ (-2 + ε) :=
          Finset.sum_le_sum hFar_per_i
      _ = ((10 ^ 13 * ((K_sh : ℝ) + 1) ^ 6) * H₀ ^ ε * (r_sub : ℝ) ^ (-(3 : ℝ))) *
            ∑ i ∈ I_far, ((supDist w_e (z i) : ℝ) / (r : ℝ)) ^ (-2 + ε) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((10 ^ 13 * ((K_sh : ℝ) + 1) ^ 6) * H₀ ^ ε * (r_sub : ℝ) ^ (-(3 : ℝ))) *
            (C₄ * (2 : ℝ) ^ a * (1 - (2 : ℝ) ^ (a + ε - 2))⁻¹) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (Finset.sum_le_sum_of_subset_of_nonneg hFar_sub fun _ _ _ => by positivity).trans hdyad_far
      _ = _ := by ring
  rw [hsplit_i, Finset.sum_union hdisj_i]
  linarith

/-- Shifted Step-3 ray point starting from `v ∈ closedCube (rayPt z₀ y₀ M_g p T_start) b_star`. -/
def shiftedRayPt (z₀ y₀ : Site) (M_g T_start s' : ℕ) (p : ℤ × ℤ) (v : Site) (l : ℕ) : Site :=
  rayPt z₀ y₀ M_g p (T_start + s' * l) + (v - rayPt z₀ y₀ M_g p T_start)

theorem shiftedRayPt_zero (z₀ y₀ : Site) (M_g T_start s' : ℕ) (p : ℤ × ℤ) (v : Site) :
    shiftedRayPt z₀ y₀ M_g T_start s' p v 0 = v := by
  unfold shiftedRayPt; simp [Nat.mul_zero, Nat.add_zero]

theorem supDist_shiftedRayPt_succ (z₀ y₀ : Site) {M_g : ℕ} (hMg : 1 ≤ M_g)
    (T_start s' : ℕ) {p : ℤ × ℤ} (hp : p ∈ coneGrid M_g) (v : Site) (l : ℕ) :
    supDist (shiftedRayPt z₀ y₀ M_g T_start s' p v l)
      (shiftedRayPt z₀ y₀ M_g T_start s' p v (l + 1)) = s' := by
  have hsub : shiftedRayPt z₀ y₀ M_g T_start s' p v l -
      shiftedRayPt z₀ y₀ M_g T_start s' p v (l + 1) =
      rayPt z₀ y₀ M_g p (T_start + s' * l) - rayPt z₀ y₀ M_g p (T_start + s' * (l + 1)) := by
    unfold shiftedRayPt; abel
  change supNorm (shiftedRayPt z₀ y₀ M_g T_start s' p v l -
      shiftedRayPt z₀ y₀ M_g T_start s' p v (l + 1)) = s'
  rw [hsub]
  have h1 := supDist_rayPt_sub z₀ y₀ hMg hp (t₁ := T_start + s' * l) (t₂ := T_start + s' * (l + 1))
    (Nat.add_le_add_left (Nat.mul_le_mul_left s' (Nat.le_succ l)) T_start)
  change supNorm (rayPt z₀ y₀ M_g p (T_start + s' * l) -
      rayPt z₀ y₀ M_g p (T_start + s' * (l + 1))) = _ at h1
  rw [h1]
  have : T_start + s' * (l + 1) - (T_start + s' * l) = s' := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  exact this

set_option maxHeartbeats 800000 in
/-- **Step 3 Edge-Weight Multiplicity Bound (`step3_total_weight_le`):**
simultaneously bounds the Step-3 main-term multiplicity (`shiftedRayPt ... v l = w_e`) and
error-term multiplicity (`w_e ∈ closedCube (shiftedRayPt ... v l) r'`) uniformly in `L_ray` and `w_e`. -/
theorem step3_total_weight_le {a C₄ R₀ : ℝ}
    {r r_sub C₂_A2 K_sh M_g T_start s' b_star r' L_ray n : ℕ}
    {z : Fin n → Site}
    (hr1 : 1 ≤ r) (hr_sub1 : 1 ≤ r_sub) (hK_sh : 1 ≤ K_sh) (hMg1 : 1 ≤ M_g)
    (hs'1 : 1 ≤ s') (hb_star1 : 1 ≤ b_star) (hb_le : b_star ≤ r_sub) (hr'_le : r' ≤ r_sub)
    (ha1 : 1 ≤ a) (ha2 : a < 2) (hC₄ : 0 ≤ C₄)
    (h20r_sub : 20 * r_sub ≤ r) (hr_le : r ≤ K_sh * r_sub)
    (hR₀_ge : (4 * (K_sh : ℝ) : ℝ) ≤ R₀)
    (hT_ge_R₀ : R₀ * (r_sub : ℝ) ≤ (T_start : ℝ))
    (hT_ge_D : 4 * (5 * r + 11 * r_sub) ≤ T_start)
    (w_e : Site)
    (hMg_ge : ∀ i : Fin n, ∀ y₀ ∈ shellSetPlus r r_sub (z i), supDist w_e y₀ ≤ M_g)
    (hgrow : ∀ (R : ℕ) (y : Site), r ≤ R →
      ((Finset.univ.filter fun k : Fin n => z k ∈ closedCube y R).card : ℝ) ≤
        C₄ * ((R : ℝ) / (r : ℝ)) ^ a)
    (hgood_half : ∀ (i : Fin n) (y₀ : Site), y₀ ∈ shellSetPlus r r_sub (z i) →
      ((coneGrid M_g).card : ℝ) / 2 ≤ ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)) :
    (∑ i : Fin n,
      ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
      ∑ y₀ ∈ shellSetPlus r r_sub (z i),
        ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
        ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
          ((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ)⁻¹ *
          ∑ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
            ∑ l ∈ Finset.range L_ray,
              if shiftedRayPt (z i) y₀ M_g T_start s' p v l = w_e then (1 : ℝ) else 0) ≤
      (10 ^ 5 * (10 * (K_sh : ℝ) + 23) ^ 3 * (2 * (K_sh : ℝ)) ^ (2 - a) *
        (C₄ * (2 : ℝ) ^ a * (1 - (2 : ℝ) ^ (a - 2))⁻¹)) *
        (r_sub : ℝ) ^ (-(2 : ℝ)) * R₀ ^ (a - 2) * ((s' : ℝ)⁻¹ + (b_star : ℝ)⁻¹) ∧
    (∑ i : Fin n,
      ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
      ∑ y₀ ∈ shellSetPlus r r_sub (z i),
        ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
        ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
          ((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ)⁻¹ *
          ∑ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
            ∑ l ∈ Finset.range L_ray,
              if w_e ∈ closedCube (shiftedRayPt (z i) y₀ M_g T_start s' p v l) r'
              then (1 : ℝ) else 0) ≤
      (10 ^ 6 * (10 * (K_sh : ℝ) + 23) ^ 3 *
        (C₄ * (2 : ℝ) ^ a * (1 - (2 : ℝ) ^ (a - 2))⁻¹)) * (r_sub : ℝ) := by
  classical
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hr_sub_pos : (0 : ℝ) < (r_sub : ℝ) := Nat.cast_pos.mpr hr_sub1
  have hs'_pos : (0 : ℝ) < (s' : ℝ) := Nat.cast_pos.mpr hs'1
  have hb_pos : (0 : ℝ) < (b_star : ℝ) := Nat.cast_pos.mpr hb_star1
  have hK_pos : (0 : ℝ) < (K_sh : ℝ) := Nat.cast_pos.mpr hK_sh
  have hR₀_pos : 0 < R₀ := by linarith
  have hMg_grid_pos : (0 : ℝ) < ((coneGrid M_g).card : ℝ) := by
    rw [card_coneGrid]; positivity
  -- Helper: if ANY `(y₀, p, v, l)` satisfies `supDist (shiftedRayPt ... v l) w_e ≤ r'`,
  -- then `T_start / 2 ≤ supDist w_e (z i)` AND `(R₀ / (2 * K_sh)) * r ≤ supDist w_e (z i)`!
  have hDi_of_hit : ∀ (i : Fin n) (y₀ : Site), y₀ ∈ shellSetPlus r r_sub (z i) →
      ∀ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
      ∀ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
      ∀ l < L_ray,
      supDist (shiftedRayPt (z i) y₀ M_g T_start s' p v l) w_e ≤ r' →
      T_start / 2 ≤ supDist w_e (z i) ∧
      (R₀ / (2 * (K_sh : ℝ))) * (r : ℝ) ≤ (supDist w_e (z i) : ℝ) := by
    intro i y₀ hy₀ p hp v hv l _ hdist
    have hp_g : p ∈ coneGrid M_g := (Finset.mem_filter.mp hp).1
    have hv_d : supDist v (rayPt (z i) y₀ M_g p T_start) ≤ b_star :=
      (mem_closedCube_iff_supDist _ v b_star).mp hv
    have hshift_d : supDist (shiftedRayPt (z i) y₀ M_g T_start s' p v l)
        (rayPt (z i) y₀ M_g p (T_start + s' * l)) ≤ b_star := by
      have hsub : shiftedRayPt (z i) y₀ M_g T_start s' p v l -
          rayPt (z i) y₀ M_g p (T_start + s' * l) = v - rayPt (z i) y₀ M_g p T_start := by
        unfold shiftedRayPt; abel
      change supNorm (shiftedRayPt (z i) y₀ M_g T_start s' p v l -
          rayPt (z i) y₀ M_g p (T_start + s' * l)) ≤ b_star
      rw [hsub]; exact hv_d
    have hx_d := supDist_rayPt_center (z i) y₀ hMg1 hp_g (T_start + s' * l)
    have htri1 := supDist_triangle (rayPt (z i) y₀ M_g p (T_start + s' * l))
      (shiftedRayPt (z i) y₀ M_g T_start s' p v l) w_e
    have htri2 := supDist_triangle (rayPt (z i) y₀ M_g p (T_start + s' * l)) w_e (z i)
    rw [supDist_symm (rayPt (z i) y₀ M_g p (T_start + s' * l))
      (shiftedRayPt (z i) y₀ M_g T_start s' p v l)] at htri1
    have hT_half : T_start / 2 ≤ supDist w_e (z i) := by omega
    refine ⟨hT_half, ?_⟩
    have hr_le_R : (r : ℝ) ≤ (K_sh : ℝ) * (r_sub : ℝ) := by exact_mod_cast hr_le
    have h1 : R₀ * (r_sub : ℝ) / 2 ≤ (supDist w_e (z i) : ℝ) := by
      have hnat : T_start ≤ 2 * supDist w_e (z i) := by omega
      have hcast : (T_start : ℝ) ≤ 2 * (supDist w_e (z i) : ℝ) := by exact_mod_cast hnat
      linarith
    have h2 : (R₀ / (2 * (K_sh : ℝ))) * (r : ℝ) ≤ R₀ * (r_sub : ℝ) / 2 := by
      calc (R₀ / (2 * (K_sh : ℝ))) * (r : ℝ)
          ≤ (R₀ / (2 * (K_sh : ℝ))) * ((K_sh : ℝ) * (r_sub : ℝ)) :=
            mul_le_mul_of_nonneg_left hr_le_R (by positivity)
        _ = R₀ * (r_sub : ℝ) / 2 := by field_simp [hK_pos.ne']
    exact h2.trans h1
  -- PART 1: Main-term bound (`shiftedRayPt ... v l = w_e`):
  have hpart1 :
      (∑ i : Fin n,
        ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
        ∑ y₀ ∈ shellSetPlus r r_sub (z i),
          ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
          ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
            ((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ)⁻¹ *
            ∑ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
              ∑ l ∈ Finset.range L_ray,
                if shiftedRayPt (z i) y₀ M_g T_start s' p v l = w_e then (1 : ℝ) else 0) ≤
      (10 ^ 5 * (10 * (K_sh : ℝ) + 23) ^ 3 * (2 * (K_sh : ℝ)) ^ (2 - a) *
        (C₄ * (2 : ℝ) ^ a * (1 - (2 : ℝ) ^ (a - 2))⁻¹)) *
        (r_sub : ℝ) ^ (-(2 : ℝ)) * R₀ ^ (a - 2) * ((s' : ℝ)⁻¹ + (b_star : ℝ)⁻¹) := by
    let D_min : ℝ := R₀ / (2 * (K_sh : ℝ))
    have hDmin_ge1 : 1 ≤ D_min := by
      dsimp [D_min]; rw [one_le_div (by positivity)]; linarith
    let I_hit := Finset.univ.filter fun i : Fin n => D_min * (r : ℝ) ≤ (supDist w_e (z i) : ℝ)
    have hzero_out : ∀ i : Fin n, i ∉ I_hit →
        (((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
        ∑ y₀ ∈ shellSetPlus r r_sub (z i),
          ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
          ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
            ((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ)⁻¹ *
            ∑ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
              ∑ l ∈ Finset.range L_ray,
                if shiftedRayPt (z i) y₀ M_g T_start s' p v l = w_e then (1 : ℝ) else 0) = 0 := by
      intro i hi
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y₀ hy₀ => mul_eq_zero_of_right _
        (Finset.sum_eq_zero fun p hp => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun v hv =>
          Finset.sum_eq_zero fun l hl => ?_)))
      rw [if_neg]; intro heq
      apply hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      exact (hDi_of_hit i y₀ hy₀ p hp v hv l (Finset.mem_range.mp hl)
        (by rw [heq, supDist_self]; omega)).2
    rw [← Finset.sum_subset (Finset.subset_univ I_hit) (fun i _ hi => hzero_out i hi)]
    have hper_i : ∀ i ∈ I_hit,
        (((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
        ∑ y₀ ∈ shellSetPlus r r_sub (z i),
          ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
          ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
            ((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ)⁻¹ *
            ∑ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
              ∑ l ∈ Finset.range L_ray,
                if shiftedRayPt (z i) y₀ M_g T_start s' p v l = w_e then (1 : ℝ) else 0) ≤
        (10 ^ 5 * (10 * (K_sh : ℝ) + 23) ^ 3) *
          (r_sub : ℝ) ^ (-(2 : ℝ)) * ((s' : ℝ)⁻¹ + (b_star : ℝ)⁻¹) *
          ((supDist w_e (z i) : ℝ) / (r : ℝ)) ^ (-(2 : ℝ)) := by
      intro i hi
      by_cases hex_i : ∃ y₀ ∈ shellSetPlus r r_sub (z i),
          ∃ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
          ∃ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
          ∃ l < L_ray, shiftedRayPt (z i) y₀ M_g T_start s' p v l = w_e
      · obtain ⟨y_w, hy_w, p_w, hp_w, v_w, hv_w, l_w, hl_w, heq_w⟩ := hex_i
        have hDi_ge : T_start / 2 ≤ supDist w_e (z i) :=
          (hDi_of_hit i y_w hy_w p_w hp_w v_w hv_w l_w hl_w (by rw [heq_w, supDist_self]; omega)).1
        set D_i := supDist w_e (z i)
        have hDi_pos : (0 : ℝ) < (D_i : ℝ) := Nat.cast_pos.mpr (by omega)
        have hper_y₀ : ∀ y₀ ∈ shellSetPlus r r_sub (z i),
            (((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
            ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
              ((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ)⁻¹ *
              ∑ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
                ∑ l ∈ Finset.range L_ray,
                  if shiftedRayPt (z i) y₀ M_g T_start s' p v l = w_e then (1 : ℝ) else 0) ≤
            2 * 111 * (((b_star + 1 : ℕ) : ℝ) / ((D_i / 2 : ℕ) : ℝ)) ^ 2 *
              ((8 * (b_star : ℝ) ^ 3)⁻¹ * (2 * (b_star : ℝ) / (s' : ℝ) + 1)) := by
          intro y₀ hy₀
          have hG_half := hgood_half i y₀ hy₀
          have hG_pos : (0 : ℝ) < ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ) := by linarith
          have hG_inv : ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ ≤
              2 * ((coneGrid M_g).card : ℝ)⁻¹ := by
            rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hG_pos hMg_grid_pos]
            linarith
          let HitP := (coneGrid M_g).filter fun p =>
            ∃ t : ℕ, rayPt (z i) y₀ M_g p t ∈ closedCube w_e b_star
          have hper_p : ∀ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
              (((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ)⁻¹ *
              ∑ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
                ∑ l ∈ Finset.range L_ray,
                  if shiftedRayPt (z i) y₀ M_g T_start s' p v l = w_e then (1 : ℝ) else 0) ≤
              if p ∈ HitP then (8 * (b_star : ℝ) ^ 3)⁻¹ * (2 * (b_star : ℝ) / (s' : ℝ) + 1) else 0 := by
            intro p hp
            have hp_g : p ∈ coneGrid M_g := (Finset.mem_filter.mp hp).1
            have hQ_inv : ((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ)⁻¹ ≤
                (8 * (b_star : ℝ) ^ 3)⁻¹ := by
              rw [card_closedCube]
              have hge : 8 * (b_star : ℝ) ^ 3 ≤ ((2 * b_star + 1) ^ 3 : ℕ) := by
                push_cast
                have : 2 * (b_star : ℝ) ≤ 2 * (b_star : ℝ) + 1 := by linarith
                calc 8 * (b_star : ℝ) ^ 3 = (2 * (b_star : ℝ)) ^ 3 := by ring
                  _ ≤ (2 * (b_star : ℝ) + 1) ^ 3 := pow_le_pow_left₀ (by positivity) this 3
              exact inv_anti₀ (by positivity) hge
            by_cases hpHit : p ∈ HitP
            · rw [if_pos hpHit]
              refine mul_le_mul hQ_inv ?_
                (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
                (by positivity)
              rw [Finset.sum_comm]
              let L_hit := (Finset.range L_ray).filter fun l =>
                rayPt (z i) y₀ M_g p (T_start + s' * l) ∈ closedCube w_e b_star
              have hper_l : ∀ l ∈ Finset.range L_ray,
                  (∑ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
                    if shiftedRayPt (z i) y₀ M_g T_start s' p v l = w_e then (1 : ℝ) else 0) ≤
                  if l ∈ L_hit then 1 else 0 := by
                intro l hl
                by_cases hlh : l ∈ L_hit
                · rw [if_pos hlh]
                  let v₀ : Site := w_e - rayPt (z i) y₀ M_g p (T_start + s' * l) +
                    rayPt (z i) y₀ M_g p T_start
                  have huniq : ∀ v : Site, shiftedRayPt (z i) y₀ M_g T_start s' p v l = w_e ↔ v = v₀ := by
                    intro v; constructor
                    · intro h; unfold shiftedRayPt at h; dsimp [v₀]; rw [← h]; abel
                    · rintro rfl; unfold shiftedRayPt; dsimp [v₀]; abel
                  calc (∑ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
                          if shiftedRayPt (z i) y₀ M_g T_start s' p v l = w_e then (1 : ℝ) else 0)
                      = ∑ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
                          if v = v₀ then (1 : ℝ) else 0 :=
                        Finset.sum_congr rfl fun v _ => by simp [huniq v]
                    _ ≤ 1 := by
                        rw [Finset.sum_ite_eq']
                        split_ifs <;> norm_num
                · rw [if_neg hlh]
                  refine le_of_eq (Finset.sum_eq_zero fun v hv => ?_)
                  rw [if_neg]; intro heq; apply hlh
                  refine Finset.mem_filter.mpr ⟨hl, ?_⟩
                  rw [mem_closedCube_iff_supDist]
                  have hv_d := (mem_closedCube_iff_supDist _ v b_star).mp hv
                  have hsub : rayPt (z i) y₀ M_g p (T_start + s' * l) - w_e =
                      -(v - rayPt (z i) y₀ M_g p T_start) := by
                    unfold shiftedRayPt at heq; rw [← heq]; abel
                  change supNorm (rayPt (z i) y₀ M_g p (T_start + s' * l) - w_e) ≤ b_star
                  rw [hsub]
                  have hneg : supNorm (-(v - rayPt (z i) y₀ M_g p T_start)) =
                      supDist v (rayPt (z i) y₀ M_g p T_start) := by
                    unfold supDist supNorm
                    exact Finset.sup_congr rfl fun c _ => by simp only [Pi.neg_apply, Int.natAbs_neg]
                  rw [hneg]; exact hv_d
              calc (∑ l ∈ Finset.range L_ray,
                      ∑ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
                        if shiftedRayPt (z i) y₀ M_g T_start s' p v l = w_e then (1 : ℝ) else 0)
                  ≤ ∑ l ∈ Finset.range L_ray, if l ∈ L_hit then (1 : ℝ) else 0 :=
                    Finset.sum_le_sum hper_l
                _ = (L_hit.card : ℝ) := by
                    rw [← Finset.sum_filter,
                      show (Finset.range L_ray).filter (· ∈ L_hit) = L_hit by ext l; simp [L_hit],
                      Finset.sum_const, nsmul_eq_mul, mul_one]
                _ ≤ 2 * (b_star : ℝ) / (s' : ℝ) + 1 :=
                    far_step_hit_card_le hMg1 hs'1 (z i) y₀ w_e hp_g
            · rw [if_neg hpHit]
              refine le_of_eq (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun v hv =>
                Finset.sum_eq_zero fun l hl => ?_))
              rw [if_neg]; intro heq; apply hpHit
              refine Finset.mem_filter.mpr ⟨hp_g, T_start + s' * l, ?_⟩
              rw [mem_closedCube_iff_supDist]
              have hv_d := (mem_closedCube_iff_supDist _ v b_star).mp hv
              have hsub : rayPt (z i) y₀ M_g p (T_start + s' * l) - w_e =
                  -(v - rayPt (z i) y₀ M_g p T_start) := by
                unfold shiftedRayPt at heq; rw [← heq]; abel
              change supNorm (rayPt (z i) y₀ M_g p (T_start + s' * l) - w_e) ≤ b_star
              rw [hsub]
              have hneg : supNorm (-(v - rayPt (z i) y₀ M_g p T_start)) =
                  supDist v (rayPt (z i) y₀ M_g p T_start) := by
                unfold supDist supNorm
                exact Finset.sup_congr rfl fun c _ => by simp only [Pi.neg_apply, Int.natAbs_neg]
              rw [hneg]; exact hv_d
          have hy₀_d := (mem_closedCube_iff_supDist (z i) y₀ _).mp (Finset.mem_sdiff.mp hy₀).1
          have htri := supDist_triangle w_e y₀ (z i)
          have hwy_ge : D_i / 2 ≤ supDist w_e y₀ := by omega
          have h8B : 8 * (b_star + 1) ≤ D_i / 2 := by omega
          have hhit := cone_hit_card_le (z i) y₀ w_e h8B hwy_ge (hwy_ge.trans (hMg_ge i y₀ hy₀))
          have hHit_div : (HitP.card : ℝ) / ((coneGrid M_g).card : ℝ) ≤
              111 * (((b_star + 1 : ℕ) : ℝ) / ((D_i / 2 : ℕ) : ℝ)) ^ 2 :=
            (div_le_iff₀ hMg_grid_pos).mpr hhit
          have hsum_p : (∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
              ((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ)⁻¹ *
              ∑ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
                ∑ l ∈ Finset.range L_ray,
                  if shiftedRayPt (z i) y₀ M_g T_start s' p v l = w_e then (1 : ℝ) else 0) ≤
              (HitP.card : ℝ) * ((8 * (b_star : ℝ) ^ 3)⁻¹ * (2 * (b_star : ℝ) / (s' : ℝ) + 1)) := by
            calc _ ≤ ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
                    if p ∈ HitP then (8 * (b_star : ℝ) ^ 3)⁻¹ * (2 * (b_star : ℝ) / (s' : ℝ) + 1) else 0 :=
                  Finset.sum_le_sum hper_p
              _ = ((goodCone r r_sub C₂_A2 M_g z i y₀).filter (· ∈ HitP)).card *
                    ((8 * (b_star : ℝ) ^ 3)⁻¹ * (2 * (b_star : ℝ) / (s' : ℝ) + 1)) := by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              _ ≤ (HitP.card : ℝ) * ((8 * (b_star : ℝ) ^ 3)⁻¹ * (2 * (b_star : ℝ) / (s' : ℝ) + 1)) :=
                  mul_le_mul_of_nonneg_right
                    (by exact_mod_cast Finset.card_le_card (fun p hp => (Finset.mem_filter.mp hp).2))
                    (by positivity)
          calc _ ≤ (2 * ((coneGrid M_g).card : ℝ)⁻¹) *
                ((HitP.card : ℝ) * ((8 * (b_star : ℝ) ^ 3)⁻¹ * (2 * (b_star : ℝ) / (s' : ℝ) + 1))) :=
                mul_le_mul hG_inv hsum_p
                  (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
                    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))
                  (by positivity)
            _ = 2 * ((HitP.card : ℝ) / ((coneGrid M_g).card : ℝ)) *
                  ((8 * (b_star : ℝ) ^ 3)⁻¹ * (2 * (b_star : ℝ) / (s' : ℝ) + 1)) := by
                rw [div_eq_mul_inv]; ring
            _ ≤ 2 * (111 * (((b_star + 1 : ℕ) : ℝ) / ((D_i / 2 : ℕ) : ℝ)) ^ 2) *
                  ((8 * (b_star : ℝ) ^ 3)⁻¹ * (2 * (b_star : ℝ) / (s' : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHit_div (by norm_num)) (by positivity)
            _ = _ := by ring
        have hsh_rat := (shellSetPlus_div_shellSet_le hr_sub1 hr_le (z i)).2
        have hb1_le : ((b_star + 1 : ℕ) : ℝ) ≤ 2 * (b_star : ℝ) := by
          have : b_star + 1 ≤ 2 * b_star := by omega
          exact_mod_cast this
        have hDi_half_lb : (D_i : ℝ) / 3 ≤ ((D_i / 2 : ℕ) : ℝ) := by
          have : D_i ≤ 3 * (D_i / 2) := by omega
          have hc : (D_i : ℝ) ≤ 3 * ((D_i / 2 : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        have hDi_half_pos : (0 : ℝ) < ((D_i / 2 : ℕ) : ℝ) := by linarith
        have hfrac_sq : (((b_star + 1 : ℕ) : ℝ) / ((D_i / 2 : ℕ) : ℝ)) ^ 2 ≤
            36 * (b_star : ℝ) ^ 2 * ((D_i : ℝ) ^ 2)⁻¹ := by
          have hdiv : ((b_star + 1 : ℕ) : ℝ) / ((D_i / 2 : ℕ) : ℝ) ≤ 6 * (b_star : ℝ) / (D_i : ℝ) := by
            rw [div_le_div_iff₀ hDi_half_pos hDi_pos]; nlinarith
          calc _ ≤ (6 * (b_star : ℝ) / (D_i : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hdiv 2
            _ = 36 * (b_star : ℝ) ^ 2 * ((D_i : ℝ) ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]; ring
        have hDi_inv_sq : ((D_i : ℝ) ^ 2)⁻¹ ≤ (r_sub : ℝ) ^ (-(2 : ℝ)) * ((D_i : ℝ) / (r : ℝ)) ^ (-(2 : ℝ)) := by
          have h1 : ((D_i : ℝ) ^ 2)⁻¹ = (r : ℝ) ^ (-(2 : ℝ)) * ((D_i : ℝ) / (r : ℝ)) ^ (-(2 : ℝ)) := by
            rw [Real.div_rpow hDi_pos.le hr_pos.le, Real.rpow_neg hr_pos.le, Real.rpow_neg hDi_pos.le]
            have hr2 : (r : ℝ) ^ (2 : ℝ) = (r : ℝ) ^ 2 := by norm_cast
            have hD2 : (D_i : ℝ) ^ (2 : ℝ) = (D_i : ℝ) ^ 2 := by norm_cast
            rw [hr2, hD2]; field_simp [hr_pos.ne', hDi_pos.ne']
          rw [h1]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hr_sub_pos (by exact_mod_cast (by omega : r_sub ≤ r)) (by norm_num))
            (by positivity)
        have hsimp_b : (b_star : ℝ) ^ 2 * ((8 * (b_star : ℝ) ^ 3)⁻¹ * (2 * (b_star : ℝ) / (s' : ℝ) + 1)) ≤
            ((s' : ℝ)⁻¹ + (b_star : ℝ)⁻¹) := by
          have heq : (b_star : ℝ) ^ 2 * ((8 * (b_star : ℝ) ^ 3)⁻¹ * (2 * (b_star : ℝ) / (s' : ℝ) + 1)) =
              (1 / 4 : ℝ) * (s' : ℝ)⁻¹ + (1 / 8 : ℝ) * (b_star : ℝ)⁻¹ := by
            field_simp [hb_pos.ne', hs'_pos.ne']; ring
          rw [heq]; linarith [inv_pos.mpr hs'_pos, inv_pos.mpr hb_pos]
        calc _ ≤ ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
              ∑ _y₀ ∈ shellSetPlus r r_sub (z i),
                (2 * 111 * (((b_star + 1 : ℕ) : ℝ) / ((D_i / 2 : ℕ) : ℝ)) ^ 2 *
                  ((8 * (b_star : ℝ) ^ 3)⁻¹ * (2 * (b_star : ℝ) / (s' : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_y₀) (by positivity)
          _ = (((shellSetPlus r r_sub (z i)).card : ℝ) / ((shellSet r r_sub (z i)).card : ℝ)) *
                (2 * 111 * (((b_star + 1 : ℕ) : ℝ) / ((D_i / 2 : ℕ) : ℝ)) ^ 2 *
                  ((8 * (b_star : ℝ) ^ 3)⁻¹ * (2 * (b_star : ℝ) / (s' : ℝ) + 1))) := by
              rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_eq_div]
          _ ≤ (10 * (K_sh : ℝ) + 23) ^ 3 *
                (2 * 111 * (36 * (b_star : ℝ) ^ 2 * ((D_i : ℝ) ^ 2)⁻¹) *
                  ((8 * (b_star : ℝ) ^ 3)⁻¹ * (2 * (b_star : ℝ) / (s' : ℝ) + 1))) :=
              mul_le_mul hsh_rat
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac_sq (by norm_num)) (by positivity))
                (by positivity) (by positivity)
          _ = (2 * 111 * 36) * (10 * (K_sh : ℝ) + 23) ^ 3 * ((D_i : ℝ) ^ 2)⁻¹ *
                ((b_star : ℝ) ^ 2 * ((8 * (b_star : ℝ) ^ 3)⁻¹ * (2 * (b_star : ℝ) / (s' : ℝ) + 1))) := by ring
          _ ≤ (2 * 111 * 36) * (10 * (K_sh : ℝ) + 23) ^ 3 *
                ((r_sub : ℝ) ^ (-(2 : ℝ)) * ((D_i : ℝ) / (r : ℝ)) ^ (-(2 : ℝ))) *
                ((s' : ℝ)⁻¹ + (b_star : ℝ)⁻¹) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hDi_inv_sq (by positivity)) hsimp_b (by positivity) (by positivity)
          _ ≤ (10 ^ 5 * (10 * (K_sh : ℝ) + 23) ^ 3) *
                (r_sub : ℝ) ^ (-(2 : ℝ)) * ((s' : ℝ)⁻¹ + (b_star : ℝ)⁻¹) *
                ((D_i : ℝ) / (r : ℝ)) ^ (-(2 : ℝ)) := by
              have hc : (2 * 111 * 36 : ℝ) ≤ 10 ^ 5 := by norm_num
              have hnn : 0 ≤ (10 * (K_sh : ℝ) + 23) ^ 3 * (r_sub : ℝ) ^ (-(2 : ℝ)) *
                  ((s' : ℝ)⁻¹ + (b_star : ℝ)⁻¹) * ((D_i : ℝ) / (r : ℝ)) ^ (-(2 : ℝ)) := by positivity
              nlinarith
      · have hzero :
            (∑ y₀ ∈ shellSetPlus r r_sub (z i),
              ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
              ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
                ((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ)⁻¹ *
                ∑ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
                  ∑ l ∈ Finset.range L_ray,
                    if shiftedRayPt (z i) y₀ M_g T_start s' p v l = w_e then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun y₀ hy₀ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun p hp =>
            mul_eq_zero_of_right _ (Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun l hl => by
              rw [if_neg]; intro heq; exact hex_i ⟨y₀, hy₀, p, hp, v, hv, l, Finset.mem_range.mp hl, heq⟩))
        rw [hzero, mul_zero]; positivity
    have hdyad := dyadic_patch_power_sum_le hr1 ha1 le_rfl (by linarith) hC₄ hDmin_ge1 hgrow w_e
    simp only [add_zero] at hdyad
    have hDmin_pow : D_min ^ (a - 2) = (2 * (K_sh : ℝ)) ^ (2 - a) * R₀ ^ (a - 2) := by
      dsimp [D_min]
      rw [Real.div_rpow hR₀_pos.le (by positivity), div_eq_mul_inv,
        ← Real.rpow_neg (by positivity), mul_comm]
      congr 2; ring
    calc _ ≤ ∑ i ∈ I_hit,
            (10 ^ 5 * (10 * (K_sh : ℝ) + 23) ^ 3) *
              (r_sub : ℝ) ^ (-(2 : ℝ)) * ((s' : ℝ)⁻¹ + (b_star : ℝ)⁻¹) *
              ((supDist w_e (z i) : ℝ) / (r : ℝ)) ^ (-(2 : ℝ)) := Finset.sum_le_sum hper_i
      _ = ((10 ^ 5 * (10 * (K_sh : ℝ) + 23) ^ 3) *
            (r_sub : ℝ) ^ (-(2 : ℝ)) * ((s' : ℝ)⁻¹ + (b_star : ℝ)⁻¹)) *
            ∑ i ∈ I_hit, ((supDist w_e (z i) : ℝ) / (r : ℝ)) ^ (-(2 : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((10 ^ 5 * (10 * (K_sh : ℝ) + 23) ^ 3) *
            (r_sub : ℝ) ^ (-(2 : ℝ)) * ((s' : ℝ)⁻¹ + (b_star : ℝ)⁻¹)) *
            (C₄ * (2 : ℝ) ^ a * (1 - (2 : ℝ) ^ (a - 2))⁻¹ * D_min ^ (a - 2)) :=
          mul_le_mul_of_nonneg_left hdyad (by positivity)
      _ = _ := by rw [hDmin_pow]; ring
  -- PART 2: Error-term bound (`w_e ∈ closedCube (shiftedRayPt ... v l) r'`):
  have hpart2 :
      (∑ i : Fin n,
        ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
        ∑ y₀ ∈ shellSetPlus r r_sub (z i),
          ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
          ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
            ((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ)⁻¹ *
            ∑ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
              ∑ l ∈ Finset.range L_ray,
                if w_e ∈ closedCube (shiftedRayPt (z i) y₀ M_g T_start s' p v l) r'
                then (1 : ℝ) else 0) ≤
      (10 ^ 6 * (10 * (K_sh : ℝ) + 23) ^ 3 *
        (C₄ * (2 : ℝ) ^ a * (1 - (2 : ℝ) ^ (a - 2))⁻¹)) * (r_sub : ℝ) := by
    let I_hit := Finset.univ.filter fun i : Fin n => (1 : ℝ) * (r : ℝ) ≤ (supDist w_e (z i) : ℝ)
    have hzero_out : ∀ i : Fin n, i ∉ I_hit →
        (((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
        ∑ y₀ ∈ shellSetPlus r r_sub (z i),
          ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
          ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
            ((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ)⁻¹ *
            ∑ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
              ∑ l ∈ Finset.range L_ray,
                if w_e ∈ closedCube (shiftedRayPt (z i) y₀ M_g T_start s' p v l) r'
                then (1 : ℝ) else 0) = 0 := by
      intro i hi
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y₀ hy₀ => mul_eq_zero_of_right _
        (Finset.sum_eq_zero fun p hp => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun v hv =>
          Finset.sum_eq_zero fun l hl => ?_)))
      rw [if_neg]; intro hmem; apply hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      have hdist : supDist (shiftedRayPt (z i) y₀ M_g T_start s' p v l) w_e ≤ r' := by
        rw [supDist_symm]; exact (mem_closedCube_iff_supDist _ w_e r').mp hmem
      have hDi_ge := (hDi_of_hit i y₀ hy₀ p hp v hv l (Finset.mem_range.mp hl) hdist).1
      rw [one_mul]; exact_mod_cast (by omega : r ≤ supDist w_e (z i))
    rw [← Finset.sum_subset (Finset.subset_univ I_hit) (fun i _ hi => hzero_out i hi)]
    have hper_i : ∀ i ∈ I_hit,
        (((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
        ∑ y₀ ∈ shellSetPlus r r_sub (z i),
          ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
          ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
            ((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ)⁻¹ *
            ∑ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
              ∑ l ∈ Finset.range L_ray,
                if w_e ∈ closedCube (shiftedRayPt (z i) y₀ M_g T_start s' p v l) r'
                then (1 : ℝ) else 0) ≤
        (10 ^ 6 * (10 * (K_sh : ℝ) + 23) ^ 3) * (r_sub : ℝ) *
          ((supDist w_e (z i) : ℝ) / (r : ℝ)) ^ (-(2 : ℝ)) := by
      intro i hi
      by_cases hex_i : ∃ y₀ ∈ shellSetPlus r r_sub (z i),
          ∃ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
          ∃ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
          ∃ l < L_ray, w_e ∈ closedCube (shiftedRayPt (z i) y₀ M_g T_start s' p v l) r'
      · obtain ⟨y_w, hy_w, p_w, hp_w, v_w, hv_w, l_w, hl_w, hmem_w⟩ := hex_i
        have hDi_ge : T_start / 2 ≤ supDist w_e (z i) :=
          (hDi_of_hit i y_w hy_w p_w hp_w v_w hv_w l_w hl_w
            (by rw [supDist_symm]; exact (mem_closedCube_iff_supDist _ w_e r').mp hmem_w)).1
        set D_i := supDist w_e (z i)
        have hDi_pos : (0 : ℝ) < (D_i : ℝ) := Nat.cast_pos.mpr (by omega)
        have hper_y₀ : ∀ y₀ ∈ shellSetPlus r r_sub (z i),
            (((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
            ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
              ((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ)⁻¹ *
              ∑ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
                ∑ l ∈ Finset.range L_ray,
                  if w_e ∈ closedCube (shiftedRayPt (z i) y₀ M_g T_start s' p v l) r'
                  then (1 : ℝ) else 0) ≤
            2 * 111 * (((2 * r_sub + 1 : ℕ) : ℝ) / ((D_i / 2 : ℕ) : ℝ)) ^ 2 * (5 * (r_sub : ℝ)) := by
          intro y₀ hy₀
          have hG_half := hgood_half i y₀ hy₀
          have hG_pos : (0 : ℝ) < ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ) := by linarith
          have hG_inv : ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ ≤
              2 * ((coneGrid M_g).card : ℝ)⁻¹ := by
            rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hG_pos hMg_grid_pos]
            linarith
          let HitP := (coneGrid M_g).filter fun p =>
            ∃ t : ℕ, rayPt (z i) y₀ M_g p t ∈ closedCube w_e (2 * r_sub)
          have hper_p : ∀ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
              (((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ)⁻¹ *
              ∑ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
                ∑ l ∈ Finset.range L_ray,
                  if w_e ∈ closedCube (shiftedRayPt (z i) y₀ M_g T_start s' p v l) r'
                  then (1 : ℝ) else 0) ≤
              if p ∈ HitP then 5 * (r_sub : ℝ) else 0 := by
            intro p hp
            have hp_g : p ∈ coneGrid M_g := (Finset.mem_filter.mp hp).1
            have hQ_pos : (0 : ℝ) < ((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ) := by
              rw [card_closedCube]; positivity
            have hhit_implies : ∀ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
                ∀ l : ℕ, w_e ∈ closedCube (shiftedRayPt (z i) y₀ M_g T_start s' p v l) r' →
                rayPt (z i) y₀ M_g p (T_start + s' * l) ∈ closedCube w_e (2 * r_sub) := by
              intro v hv l hmem
              rw [mem_closedCube_iff_supDist]
              have hv_d := (mem_closedCube_iff_supDist _ v b_star).mp hv
              have hwe_d := (mem_closedCube_iff_supDist _ w_e r').mp hmem
              have hsh_d : supDist (shiftedRayPt (z i) y₀ M_g T_start s' p v l)
                  (rayPt (z i) y₀ M_g p (T_start + s' * l)) ≤ b_star := by
                have hsub : shiftedRayPt (z i) y₀ M_g T_start s' p v l -
                    rayPt (z i) y₀ M_g p (T_start + s' * l) = v - rayPt (z i) y₀ M_g p T_start := by
                  unfold shiftedRayPt; abel
                change supNorm (shiftedRayPt (z i) y₀ M_g T_start s' p v l -
                    rayPt (z i) y₀ M_g p (T_start + s' * l)) ≤ b_star
                rw [hsub]; exact hv_d
              have htri := supDist_triangle (rayPt (z i) y₀ M_g p (T_start + s' * l))
                (shiftedRayPt (z i) y₀ M_g T_start s' p v l) w_e
              rw [supDist_symm (rayPt (z i) y₀ M_g p (T_start + s' * l))
                (shiftedRayPt (z i) y₀ M_g T_start s' p v l)] at htri
              rw [supDist_symm (shiftedRayPt (z i) y₀ M_g T_start s' p v l) w_e] at htri
              omega
            by_cases hpHit : p ∈ HitP
            · rw [if_pos hpHit]
              let L_hit := (Finset.range L_ray).filter fun l =>
                rayPt (z i) y₀ M_g p (T_start + s' * l) ∈ closedCube w_e (2 * r_sub)
              have hL_ub : (L_hit.card : ℝ) ≤ 5 * (r_sub : ℝ) := by
                have h1 := far_step_hit_card_le hMg1 hs'1 (z i) y₀ w_e hp_g
                  (T_start := T_start) (R_rad := 2 * r_sub) (L_ray := L_ray)
                have h2 : 2 * ((2 * r_sub : ℕ) : ℝ) / (s' : ℝ) ≤ 4 * (r_sub : ℝ) := by
                  rw [div_le_iff₀ hs'_pos]
                  have hs1_R : (1 : ℝ) ≤ (s' : ℝ) := by exact_mod_cast hs'1
                  push_cast; nlinarith
                have hr1_R : (1 : ℝ) ≤ (r_sub : ℝ) := by exact_mod_cast hr_sub1
                linarith
              have hper_v : ∀ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
                  (∑ l ∈ Finset.range L_ray,
                    if w_e ∈ closedCube (shiftedRayPt (z i) y₀ M_g T_start s' p v l) r'
                    then (1 : ℝ) else 0) ≤ 5 * (r_sub : ℝ) := by
                intro v hv
                calc _ ≤ ∑ l ∈ Finset.range L_ray, if l ∈ L_hit then (1 : ℝ) else 0 := by
                      refine Finset.sum_le_sum fun l hl => ?_
                      split_ifs with h1 h2
                      · exact le_rfl
                      · exact absurd (Finset.mem_filter.mpr ⟨hl, hhit_implies v hv l h1⟩) h2
                      · norm_num
                      · exact le_rfl
                  _ = (L_hit.card : ℝ) := by
                      rw [← Finset.sum_filter,
                        show (Finset.range L_ray).filter (· ∈ L_hit) = L_hit by ext l; simp [L_hit],
                        Finset.sum_const, nsmul_eq_mul, mul_one]
                  _ ≤ 5 * (r_sub : ℝ) := hL_ub
              calc _ ≤ ((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ)⁻¹ *
                    ∑ _v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star, 5 * (r_sub : ℝ) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_v) (by positivity)
                _ = 5 * (r_sub : ℝ) := by
                    rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hQ_pos.ne']
            · rw [if_neg hpHit]
              refine le_of_eq (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun v hv =>
                Finset.sum_eq_zero fun l hl => ?_))
              rw [if_neg]; intro hmem; apply hpHit
              exact Finset.mem_filter.mpr ⟨hp_g, T_start + s' * l, hhit_implies v hv l hmem⟩
          have hy₀_d := (mem_closedCube_iff_supDist (z i) y₀ _).mp (Finset.mem_sdiff.mp hy₀).1
          have htri := supDist_triangle w_e y₀ (z i)
          have hwy_ge : D_i / 2 ≤ supDist w_e y₀ := by omega
          have h8B : 8 * (2 * r_sub + 1) ≤ D_i / 2 := by omega
          have hhit := cone_hit_card_le (z i) y₀ w_e h8B hwy_ge (hwy_ge.trans (hMg_ge i y₀ hy₀))
          have hHit_div : (HitP.card : ℝ) / ((coneGrid M_g).card : ℝ) ≤
              111 * (((2 * r_sub + 1 : ℕ) : ℝ) / ((D_i / 2 : ℕ) : ℝ)) ^ 2 :=
            (div_le_iff₀ hMg_grid_pos).mpr hhit
          have hsum_p : (∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
              ((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ)⁻¹ *
              ∑ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
                ∑ l ∈ Finset.range L_ray,
                  if w_e ∈ closedCube (shiftedRayPt (z i) y₀ M_g T_start s' p v l) r'
                  then (1 : ℝ) else 0) ≤
              (HitP.card : ℝ) * (5 * (r_sub : ℝ)) := by
            calc _ ≤ ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
                    if p ∈ HitP then 5 * (r_sub : ℝ) else 0 := Finset.sum_le_sum hper_p
              _ = ((goodCone r r_sub C₂_A2 M_g z i y₀).filter (· ∈ HitP)).card * (5 * (r_sub : ℝ)) := by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              _ ≤ (HitP.card : ℝ) * (5 * (r_sub : ℝ)) :=
                  mul_le_mul_of_nonneg_right
                    (by exact_mod_cast Finset.card_le_card (fun p hp => (Finset.mem_filter.mp hp).2))
                    (by positivity)
          calc _ ≤ (2 * ((coneGrid M_g).card : ℝ)⁻¹) * ((HitP.card : ℝ) * (5 * (r_sub : ℝ))) :=
                mul_le_mul hG_inv hsum_p
                  (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
                    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))
                  (by positivity)
            _ = 2 * ((HitP.card : ℝ) / ((coneGrid M_g).card : ℝ)) * (5 * (r_sub : ℝ)) := by
                rw [div_eq_mul_inv]; ring
            _ ≤ 2 * (111 * (((2 * r_sub + 1 : ℕ) : ℝ) / ((D_i / 2 : ℕ) : ℝ)) ^ 2) * (5 * (r_sub : ℝ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHit_div (by norm_num)) (by positivity)
            _ = _ := by ring
        have hsh_rat := (shellSetPlus_div_shellSet_le hr_sub1 hr_le (z i)).2
        have h2r1 : ((2 * r_sub + 1 : ℕ) : ℝ) ≤ 3 * (r_sub : ℝ) := by
          have : 2 * r_sub + 1 ≤ 3 * r_sub := by omega
          exact_mod_cast this
        have hDi_half_lb : (D_i : ℝ) / 3 ≤ ((D_i / 2 : ℕ) : ℝ) := by
          have : D_i ≤ 3 * (D_i / 2) := by omega
          have hc : (D_i : ℝ) ≤ 3 * ((D_i / 2 : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        have hDi_half_pos : (0 : ℝ) < ((D_i / 2 : ℕ) : ℝ) := by linarith
        have hfrac_sq : (((2 * r_sub + 1 : ℕ) : ℝ) / ((D_i / 2 : ℕ) : ℝ)) ^ 2 ≤
            81 * (r_sub : ℝ) ^ 2 * ((D_i : ℝ) ^ 2)⁻¹ := by
          have hdiv : ((2 * r_sub + 1 : ℕ) : ℝ) / ((D_i / 2 : ℕ) : ℝ) ≤ 9 * (r_sub : ℝ) / (D_i : ℝ) := by
            rw [div_le_div_iff₀ hDi_half_pos hDi_pos]; nlinarith
          calc _ ≤ (9 * (r_sub : ℝ) / (D_i : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hdiv 2
            _ = 81 * (r_sub : ℝ) ^ 2 * ((D_i : ℝ) ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]; ring
        have hDi_inv_sq : (r_sub : ℝ) ^ 2 * ((D_i : ℝ) ^ 2)⁻¹ ≤ ((D_i : ℝ) / (r : ℝ)) ^ (-(2 : ℝ)) := by
          have h1 : ((D_i : ℝ) ^ 2)⁻¹ = (r : ℝ) ^ (-(2 : ℝ)) * ((D_i : ℝ) / (r : ℝ)) ^ (-(2 : ℝ)) := by
            rw [Real.div_rpow hDi_pos.le hr_pos.le, Real.rpow_neg hr_pos.le, Real.rpow_neg hDi_pos.le]
            have hr2 : (r : ℝ) ^ (2 : ℝ) = (r : ℝ) ^ 2 := by norm_cast
            have hD2 : (D_i : ℝ) ^ (2 : ℝ) = (D_i : ℝ) ^ 2 := by norm_cast
            rw [hr2, hD2]; field_simp [hr_pos.ne', hDi_pos.ne']
          rw [h1, ← mul_assoc]
          have hrr : (r_sub : ℝ) ^ 2 * (r : ℝ) ^ (-(2 : ℝ)) ≤ 1 := by
            rw [Real.rpow_neg hr_pos.le, show (r : ℝ) ^ (2 : ℝ) = (r : ℝ) ^ 2 by norm_cast,
              ← div_eq_mul_inv, div_le_one (pow_pos hr_pos 2)]
            exact pow_le_pow_left₀ hr_sub_pos.le (by exact_mod_cast (by omega : r_sub ≤ r)) 2
          calc (r_sub : ℝ) ^ 2 * (r : ℝ) ^ (-(2 : ℝ)) * ((D_i : ℝ) / (r : ℝ)) ^ (-(2 : ℝ))
              ≤ 1 * ((D_i : ℝ) / (r : ℝ)) ^ (-(2 : ℝ)) := mul_le_mul_of_nonneg_right hrr (by positivity)
            _ = ((D_i : ℝ) / (r : ℝ)) ^ (-(2 : ℝ)) := one_mul _
        calc _ ≤ ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
              ∑ _y₀ ∈ shellSetPlus r r_sub (z i),
                (2 * 111 * (((2 * r_sub + 1 : ℕ) : ℝ) / ((D_i / 2 : ℕ) : ℝ)) ^ 2 * (5 * (r_sub : ℝ))) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_y₀) (by positivity)
          _ = (((shellSetPlus r r_sub (z i)).card : ℝ) / ((shellSet r r_sub (z i)).card : ℝ)) *
                (2 * 111 * (((2 * r_sub + 1 : ℕ) : ℝ) / ((D_i / 2 : ℕ) : ℝ)) ^ 2 * (5 * (r_sub : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_eq_div]
          _ ≤ (10 * (K_sh : ℝ) + 23) ^ 3 *
                (2 * 111 * (81 * (r_sub : ℝ) ^ 2 * ((D_i : ℝ) ^ 2)⁻¹) * (5 * (r_sub : ℝ))) :=
              mul_le_mul hsh_rat
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac_sq (by norm_num)) (by positivity))
                (by positivity) (by positivity)
          _ = (2 * 111 * 81 * 5) * (10 * (K_sh : ℝ) + 23) ^ 3 * (r_sub : ℝ) *
                ((r_sub : ℝ) ^ 2 * ((D_i : ℝ) ^ 2)⁻¹) := by ring
          _ ≤ (2 * 111 * 81 * 5) * (10 * (K_sh : ℝ) + 23) ^ 3 * (r_sub : ℝ) *
                ((D_i : ℝ) / (r : ℝ)) ^ (-(2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hDi_inv_sq (by positivity)
          _ ≤ (10 ^ 6 * (10 * (K_sh : ℝ) + 23) ^ 3) * (r_sub : ℝ) * ((D_i : ℝ) / (r : ℝ)) ^ (-(2 : ℝ)) := by
              have hc : (2 * 111 * 81 * 5 : ℝ) ≤ 10 ^ 6 := by norm_num
              have hnn : 0 ≤ (10 * (K_sh : ℝ) + 23) ^ 3 * (r_sub : ℝ) *
                  ((D_i : ℝ) / (r : ℝ)) ^ (-(2 : ℝ)) := by positivity
              nlinarith
      · have hzero :
            (∑ y₀ ∈ shellSetPlus r r_sub (z i),
              ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
              ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
                ((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ)⁻¹ *
                ∑ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
                  ∑ l ∈ Finset.range L_ray,
                    if w_e ∈ closedCube (shiftedRayPt (z i) y₀ M_g T_start s' p v l) r'
                    then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun y₀ hy₀ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun p hp =>
            mul_eq_zero_of_right _ (Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun l hl => by
              rw [if_neg]; intro hmem; exact hex_i ⟨y₀, hy₀, p, hp, v, hv, l, Finset.mem_range.mp hl, hmem⟩))
        rw [hzero, mul_zero]; positivity
    have hdyad := dyadic_patch_power_sum_le hr1 ha1 le_rfl (by linarith) hC₄ le_rfl hgrow w_e
    simp only [add_zero, Real.one_rpow, mul_one] at hdyad
    calc _ ≤ ∑ i ∈ I_hit,
            (10 ^ 6 * (10 * (K_sh : ℝ) + 23) ^ 3) * (r_sub : ℝ) *
              ((supDist w_e (z i) : ℝ) / (r : ℝ)) ^ (-(2 : ℝ)) := Finset.sum_le_sum hper_i
      _ = ((10 ^ 6 * (10 * (K_sh : ℝ) + 23) ^ 3) * (r_sub : ℝ)) *
            ∑ i ∈ I_hit, ((supDist w_e (z i) : ℝ) / (r : ℝ)) ^ (-(2 : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((10 ^ 6 * (10 * (K_sh : ℝ) + 23) ^ 3) * (r_sub : ℝ)) *
            (C₄ * (2 : ℝ) ^ a * (1 - (2 : ℝ) ^ (a - 2))⁻¹) :=
          mul_le_mul_of_nonneg_left hdyad (by positivity)
      _ = _ := by ring
  exact ⟨hpart1, hpart2⟩

end RayGeometryAndCounting

end IsingOrderedGap.AppBTiltFinish
