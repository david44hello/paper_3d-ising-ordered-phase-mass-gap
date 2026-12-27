-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppAB4

/-! Selection of a common regular band for two finite families of weights. -/

private lemma shifted_bad_card_le {n d c : ℕ} (hd : 2 * d ≤ n) (hc : c ≤ d)
    (p : ℕ → Prop) (hp : (((Finset.range n).filter p).card : ℝ) ≤ (n : ℝ) / 64) :
    (((Finset.range (n - d)).filter fun i => p (i + c)).card : ℝ) ≤
      ((n - d : ℕ) : ℝ) / 32 := by
  have hinj : ((Finset.range (n - d)).filter fun i => p (i + c)).card ≤
      ((Finset.range n).filter p).card := by
    refine Finset.card_le_card_of_injOn (fun i => i + c) ?_ ?_
    · intro i hi
      obtain ⟨hi, hpi⟩ := Finset.mem_filter.mp hi
      have hi' := Finset.mem_range.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (show i + c < n by omega), hpi⟩
    · exact fun _ _ _ _ he => Nat.add_right_cancel he
  have hlen : (n : ℝ) ≤ 2 * ((n - d : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 2 * (n - d) by omega)
  exact (Nat.cast_le.mpr hinj).trans (hp.trans (by linarith only [hlen]))

/-- Charge each bad band of a good configuration at most once for a fixed offset. -/
private lemma shifted_bad_mass_le {Ω : Type*} [Fintype Ω] {n d c : ℕ} {S : ℝ}
    {w : Ω → ℝ} {good : Ω → Prop} {bad : ℕ → Ω → Prop}
    (hd : 2 * d ≤ n) (hc : c ≤ d) (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = S)
    (hbad : ∀ ω, good ω →
      (((Finset.range n).filter fun i => bad i ω).card : ℝ) ≤ (n : ℝ) / 64) :
    (∑ i ∈ Finset.range (n - d), ∑ ω, if good ω ∧ bad (i + c) ω then w ω else 0) ≤
      ((n - d : ℕ) : ℝ) * S / 32 := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ ω, ((n - d : ℕ) : ℝ) / 32 * w ω := by
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases hg : good ω
      · simp only [hg, true_and, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (shifted_bad_card_le hd hc (fun j => bad j ω) (hbad ω hg)) (hw ω)
      · simp only [hg, false_and, ite_false, Finset.sum_const_zero]
        exact mul_nonneg (by positivity) (hw ω)
    _ = _ := by rw [← Finset.mul_sum, hsum, div_mul_eq_mul_div]

/-- Bound the total positive deficit from retaining nine tenths of three quarters
of the mass. A good configuration can be lost at either of two shifted bands. -/
theorem band_deficit_le {Ω : Type*} [Fintype Ω] {n d a b : ℕ} {S R : ℝ}
    {w : Ω → ℝ} {good : Ω → Prop} {bad : ℕ → Ω → Prop} {hit f : ℕ → ℝ}
    (hd : 2 * d ≤ n) (ha : a ≤ d) (hb : b ≤ d)
    (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = S) (hS : 0 < S)
    (hgood : 3 / 4 * S ≤ ∑ ω, if good ω then w ω else 0)
    (hbad : ∀ ω, good ω →
      (((Finset.range n).filter fun i => bad i ω).card : ℝ) ≤ (n : ℝ) / 64)
    (hR : 0 ≤ R) (hhit : ∀ i < n - d, 0 ≤ hit i)
    (hcharge : R * (∑ i ∈ Finset.range (n - d), hit i) ≤ ((n - d : ℕ) : ℝ) * S / 64)
    (hf : ∀ i < n - d, 9 / 10 *
      (∑ ω, if good ω ∧ ¬bad (i + a) ω ∧ ¬bad (i + b) ω then w ω else 0) -
        R * hit i ≤ f i) :
    (∑ i ∈ Finset.range (n - d), max 0 (27 / 40 * S - f i)) ≤
      ((n - d : ℕ) : ℝ) * S * (1 / 12) := by
  let loss (j : ℕ) := ∑ ω, if good ω ∧ bad j ω then w ω else 0
  have hnn (j : ℕ) : 0 ≤ loss j :=
    Finset.sum_nonneg fun ω _ => ite_nonneg (hw ω) le_rfl
  calc
    _ ≤ ∑ i ∈ Finset.range (n - d), (9 / 10 * (loss (i + a) + loss (i + b)) +
          R * hit i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      refine max_le (add_nonneg (mul_nonneg (by norm_num) (add_nonneg (hnn _) (hnn _)))
        (mul_nonneg hR (hhit i hi'))) ?_
      have hcover : (∑ ω, if good ω then w ω else 0) ≤
          (∑ ω, if good ω ∧ ¬bad (i + a) ω ∧ ¬bad (i + b) ω then w ω else 0) +
            (loss (i + a) + loss (i + b)) := by
        unfold loss
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ω _ => ?_
        by_cases hg : good ω
        · by_cases h₁ : bad (i + a) ω <;> by_cases h₂ : bad (i + b) ω <;>
            simp [hg, h₁, h₂, hw ω]
        · simp [hg]
      linarith only [hgood.trans hcover, hf i hi']
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
      have hloss (c : ℕ) (hc : c ≤ d) :
          (∑ i ∈ Finset.range (n - d), loss (i + c)) ≤ ((n - d : ℕ) : ℝ) * S / 32 :=
        shifted_bad_mass_le hd hc hw hsum hbad
      have hpos : 0 ≤ ((n - d : ℕ) : ℝ) * S := mul_nonneg (Nat.cast_nonneg _) hS.le
      linarith only [hloss a ha, hloss b hb, hcharge, hpos]

/-- Two families with small total deficits retain at least half of their
respective masses at a common scale. The functions may take signed values. -/
theorem exists_common_scale {h : ℕ} {S₁ S₂ : ℝ} {f₁ f₂ : ℕ → ℝ}
    (hh : 1 ≤ h) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂)
    (h₁ : (∑ i ∈ Finset.range h, max 0 (27 / 40 * S₁ - f₁ i)) ≤ (h : ℝ) * S₁ * (1 / 12))
    (h₂ : (∑ i ∈ Finset.range h, max 0 (27 / 40 * S₂ - f₂ i)) ≤ (h : ℝ) * S₂ * (1 / 12)) :
    ∃ i < h, S₁ / 2 ≤ f₁ i ∧ S₂ / 2 ≤ f₂ i := by
  by_contra hnone
  have hdef {S x : ℝ} (hx : x < S / 2) : 7 / 40 * S ≤ max 0 (27 / 40 * S - x) :=
    le_max_of_le_right (by linarith only [hx])
  -- Multiply each deficit by the other mass to put both on the same scale.
  have hlower : (∑ _i ∈ Finset.range h, 7 / 40 * S₁ * S₂) ≤
      ∑ i ∈ Finset.range h, (max 0 (27 / 40 * S₁ - f₁ i) * S₂ +
        max 0 (27 / 40 * S₂ - f₂ i) * S₁) := by
    refine Finset.sum_le_sum fun i hi => ?_
    by_cases hi₁ : S₁ / 2 ≤ f₁ i
    · have hi₂ : f₂ i < S₂ / 2 :=
        lt_of_not_ge fun hle => hnone ⟨i, Finset.mem_range.mp hi, hi₁, hle⟩
      rw [mul_right_comm]
      exact (mul_le_mul_of_nonneg_right (hdef hi₂) hS₁.le).trans
        (le_add_of_nonneg_left (mul_nonneg (le_max_left _ _) hS₂.le))
    · exact (mul_le_mul_of_nonneg_right (hdef (lt_of_not_ge hi₁)) hS₂.le).trans
        (le_add_of_nonneg_right (mul_nonneg (le_max_left _ _) hS₁.le))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul] at hlower
  have hpos : 0 < (h : ℝ) * S₁ * S₂ := mul_pos (mul_pos (Nat.cast_pos.mpr hh) hS₁) hS₂
  linarith only [hlower, hpos, mul_le_mul_of_nonneg_right h₁ hS₂.le,
    mul_le_mul_of_nonneg_right h₂ hS₁.le]

end IsingOrderedGap.AppAB4
