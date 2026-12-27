-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_B4Family
public import IsingOrderedGap.Proofs.AppA_B4Density

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppAB4

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Test the two shifted bands at the endpoint retained in orientation `t`. -/
def selected (F : FiniteGraph V) (ι : Site → Option V) (z : Site) (m : ℕ → ℕ)
    (ν K R : ℝ) (t : Bool) (a b i : ℕ) : Test V :=
  fun x _ u _ => Eligible F ι z (m (i + a)) (m (i + b)) ν K R (keep t x u)

/-- Integrate the row exceptions and tube hits over all labels and second
components to bound the positive deficit of the retained family mass. -/
theorem family_deficit [LinearOrder V] {F : FiniteGraph V} {rc : RandomCurrentModel F}
    {ι : Site → Option V} {z : Site} (t : Bool) (ρ : Labels V) (G : Test V)
    (m : ℕ → ℕ) (ν K R S : ℝ) (n d a b : ℕ) (p : ℕ → Plan V)
    (hd : 2 * d ≤ n) (ha : a ≤ d) (hb : b ≤ d) (hρ : Family.Nonneg ρ)
    (hsum : S = ∑ x, ∑ y, ∑ u, ∑ v, ρ x y u v * rc.M y v x u)
    (hS : 0 < S)
    (hgood : 3 / 4 * S ≤ ∑ x, ∑ y, ∑ u, ∑ v, ∑ D, if G x y u v D then
      ρ x y u v * rc.compWeight y v D * F.pairDeleted D x u else 0)
    (hbad : ∀ x y u v D, ρ x y u v ≠ 0 → G x y u v D →
      (((Finset.range n).filter fun j =>
        Defect F ι z (m j) ν K R (keep t x u) D).card : ℝ) ≤ (n : ℝ) / 64)
    (hR : 0 ≤ R) (hdensity : ∀ i < n - d, (p i).density = R)
    (hcharge : R * (∑ i ∈ Finset.range (n - d), Family.hitsMass rc ρ (p i)) ≤
      ((n - d : ℕ) : ℝ) * S / 64) :
    (∑ i ∈ Finset.range (n - d), max 0 (27 / 40 * S -
      Family.mass F ρ t (p i) (selected F ι z m ν K R t a b i))) ≤
        ((n - d : ℕ) : ℝ) * S * (1 / 12) := by
  let good : Test V := fun x y u v D => ρ x y u v ≠ 0 ∧ G x y u v D
  let bad (j : ℕ) : Test V := fun x _ u _ D => Defect F ι z (m j) ν K R (keep t x u) D
  refine band_deficit_le (good := Family.TestAt good) (bad := fun j => Family.TestAt (bad j))
    (hit := fun i => Family.hitsMass rc ρ (p i))
    (f := fun i => Family.mass F ρ t (p i) (selected F ι z m ν K R t a b i))
    hd ha hb (Family.weight_nn rc hρ) ((Family.total rc ρ).trans hsum.symm) hS ?_ ?_
    hR (fun i _ => Family.hitsMass_nn rc hρ (p i)) hcharge ?_
  · -- Trimming zero labels preserves all the good mass.
    rw [← Family.restricted rc ρ G] at hgood
    refine hgood.trans_eq (Finset.sum_congr rfl ?_)
    rintro ⟨x, y, u, v, D⟩ _
    by_cases hz : ρ x y u v = 0
    · simp [Family.weight, hz]
    · by_cases hg : G x y u v D <;> simp [Family.TestAt, good, hz, hg]
  · rintro ⟨x, y, u, v, D⟩ ⟨hne, hG⟩
    exact hbad x y u v D hne hG
  · intro i hi
    rw [Family.mass_eq rc, hdensity i hi]
    refine sub_le_sub (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by norm_num)) le_rfl
    intro o _
    split
    · next h =>
        have he : Family.TestAt (selected F ι z m ν K R t a b i) o :=
          eligible_of_not_defect h.2.1 h.2.2
        rw [ite_eq_left he]
    · exact ite_nonneg (Family.weight_nn rc hρ o) le_rfl

end IsingOrderedGap.AppAB4
