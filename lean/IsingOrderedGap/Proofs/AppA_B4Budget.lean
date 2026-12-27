-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_B4Floors
public import IsingOrderedGap.Proofs.AppA_B4GhostLoad
public import IsingOrderedGap.Proofs.AppA_B4Goal
public import IsingOrderedGap.Proofs.AppA_B4OrdinaryLoad

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppAFull

/-- A single base for the two normalized source loads in `Joining`. The
three applications of the mass floor use respectively the square of the
critical pair scale, the product of the exterior rows, and the critical
pair scale times the two-ghost sign factor. -/
theorem exists_load_budget (hA : ∀ r : ℕ, 0 < criticalA r)
    (C C' cI PI P C₁ J₀ G₀ B : ℝ) (hcI : 0 < cI) (hJ₀ : 1 ≤ J₀) (hG₀ : 1 ≤ G₀) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ {β scale scale' : ℝ},
      OrdinaryLoadBounds β scale C → GhostLoadBound β scale' C' →
      ∀ {n d : ℕ}, 1 ≤ n → 2 * d ≤ n →
      ∀ {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]
        (F : FiniteGraph V) (rc : RandomCurrentModel F) (ι : Site → Option V)
        (z : Site) (C₂ r m₀ : ℕ) (H I O : ℝ)
        (π₁ π₂ ν₁ ν₂ α₁ α₂ : V → ℝ) (η : V → V → ℝ),
        60 ≤ C₂ → 20 ≤ r → ((C₂ * r : ℕ) : ℝ) ≤ scale → ((C₂ * r : ℕ) : ℝ) ≤ scale' →
        IsHomogeneousInCube F ι β z (C₂ * r) →
        1 ≤ m₀ → 200 * m₀ ≤ r → 2 ≤ H → (r : ℝ) / m₀ ≤ 2 * H → Real.log H ≤ B * n →
        (∀ v, 0 ≤ π₁ v ∧ 0 ≤ π₂ v ∧ 0 ≤ ν₁ v ∧ 0 ≤ ν₂ v ∧ 0 ≤ α₁ v ∧ 0 ≤ α₂ v) →
        (∀ x y, 0 ≤ η x y) →
        (∑ x : V, π₁ x) = 1 → (∑ x : V, π₂ x) = 1 →
        (∑ u : V, ν₁ u) = 1 → (∑ w : V, ν₂ w) = 1 →
        (∑ x : V, ∑ y : V, η x y) = 1 →
        (∀ v, (π₁ v ≠ 0 → ∃ x ∈ closedCube z m₀, ι x = some v) ∧
              (π₂ v ≠ 0 → ∃ x ∈ closedCube z m₀, ι x = some v)) →
        (∀ x y, η x y ≠ 0 →
          (∃ qx ∈ closedCube z m₀, ι qx = some x) ∧ (∃ qy ∈ closedCube z m₀, ι qy = some y)) →
        (∀ v, (ν₁ v ≠ 0 ∨ ν₂ v ≠ 0) →
          (∃ x ∈ closedCube z (2 * r), ι x = some v) ∧
          (∀ x ∈ closedCube z (r / 4), ι x ≠ some v)) →
        (∀ v, (α₁ v ≠ 0 ∨ α₂ v ≠ 0) → ∀ x ∈ closedCube z (2 * r), ι x ≠ some v) →
        0 < I → 0 < O →
        cI * H ^ (-PI) * criticalA r ^ 2 ≤ I →
        ((1 / 2 : ℝ) * H ^ (-P) * F.pairMeasure (embeddedUniform ι (closedCube z r)) α₁ *
            F.pairMeasure (embeddedUniform ι (closedCube z r)) α₂ ≤ O ∨
         ∃ a b : V, α₁ = (fun v => if v = a then 1 else 0) ∧
           α₂ = (fun v => if v = b then 1 else 0) ∧
           let p := signMatchProb F a b
           let π := fun x => ∑ y, η x y
           0 < p ∧ p < 1 ∧ p * (1 - p) * (H ^ (-P) * criticalA r) ≤ O ∧
           F.pairMeasure π π ≤ J₀ * H ^ C₁ * criticalA r ∧
           (∑ D : Finset V, if b ∉ D then
             compWeightMeasure rc π (fun v => if v = a then 1 else 0) D else 0) ≤
             G₀ * p * (1 - p) * √(F.pairMeasure π π)) →
        Family.load F (fun x y a b => π₁ x * π₂ y * ν₁ a * ν₂ b) (N₀ ι z m₀) (O₀ ι z r) ≤
          W ^ (n - d) * I ∧
        Family.load F (fun x y a b => η x y * α₁ a * α₂ b) (N₀ ι z m₀) (O₀ ι z r) ≤
          W ^ (n - d) * O := by
  obtain ⟨WI, hWI, inner⟩ := exists_pow_sub_mul_of_mass_floor hcI C PI 2 B
  obtain ⟨WO, hWO, outer⟩ := exists_pow_sub_mul_of_mass_floor
    (show (0 : ℝ) < 1 / 2 by norm_num) C P 2 B
  obtain ⟨WG, hWG, ghosts⟩ := exists_pow_sub_mul_of_mass_floor
    zero_lt_one (C' * G₀ * √J₀) P (C₁ / 2 + 2) B
  let W := max WI (max WO WG)
  refine ⟨W, hWI.trans (le_max_left _ _), ?_⟩
  intro β scale scale' hord hghost n d hn hd V _ _ _ F rc ι z C₂ r m₀ H I O
    π₁ π₂ ν₁ ν₂ α₁ α₂ η hC₂ hr hs hs' hf hm hmr hH hrm hlog hnn hη
    sπ₁ sπ₂ sν₁ sν₂ sη pπ pη pν pα hI hO hI_floor hO_floor
  have enlarge {w S b : ℝ} (hw : 1 ≤ w) (hle : w ≤ W) (hS : 0 < S)
      (hb : b ≤ w ^ (n - d) * S) : b ≤ W ^ (n - d) * S :=
    hb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hw) hle _) hS.le)
  obtain ⟨hi, ho⟩ := hord F ι z C₂ r m₀ H hC₂ hr hs hf hm hmr hH hrm
  constructor
  · have shell (v : V) (hv : ν₁ v ≠ 0 ∨ ν₂ v ≠ 0) :
        Within ι z (2 * r) v ∧ ¬ Within ι z (r / 4) v := by
      obtain ⟨hin, hout⟩ := pν v hv
      exact ⟨hin, fun ⟨x, hx, he⟩ => hout x hx he⟩
    refine enlarge hWI (le_max_left _ _) hI
      (inner hn hd hH hlog (sq_nonneg _) hI_floor ?_)
    rw [Real.rpow_two]
    exact hi π₁ π₂ ν₁ ν₂ (fun x => (hnn x).1) (fun y => (hnn y).2.1)
      (fun a => (hnn a).2.2.1) (fun b => (hnn b).2.2.2.1) sπ₁ sπ₂ sν₁ sν₂
      (fun x => (pπ x).1) (fun y => (pπ y).2)
      (fun a ha => shell a (.inl ha)) (fun b hb => shell b (.inr hb))
  rcases hO_floor with hrows | ⟨a, b, rfl, rfl, hp₀, hp₁, hfloor, hpair, htail⟩
  · let μ := embeddedUniform ι (closedCube z r)
    have row (α : V → ℝ) (hα : ∀ v, 0 ≤ α v) : 0 ≤ F.pairMeasure μ α :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
        mul_nonneg (mul_nonneg (embeddedUniform_nonneg _ _ u) (hα v)) (fg_pair_nonneg F u v)
    have h₁ := fun a => (hnn a).2.2.2.2.1
    have h₂ := fun b => (hnn b).2.2.2.2.2
    rw [mul_assoc ((1 / 2 : ℝ) * H ^ (-P))] at hrows
    refine enlarge hWO ((le_max_left _ _).trans (le_max_right _ _)) hO
      (outer hn hd hH hlog (mul_nonneg (row α₁ h₁) (row α₂ h₂)) hrows ?_)
    rw [Real.rpow_two]
    refine ho η α₁ α₂ hη sη pη h₁ h₂ ?_
    intro u hu v he
    exact ⟨Classical.byContradiction fun hv => pα v (.inl hv) u hu he,
      Classical.byContradiction fun hv => pα v (.inr hv) u hu he⟩
  · let p := signMatchProb F a b
    have hunit : 0 ≤ p * (1 - p) * criticalA r :=
      mul_nonneg (mul_nonneg hp₀.le (sub_nonneg.mpr hp₁.le)) (hA r).le
    refine enlarge hWG ((le_max_right _ _).trans (le_max_right _ _)) hO
      (ghosts hn hd hH hlog hunit ?_ ?_)
    · rw [one_mul, mul_left_comm]
      exact hfloor
    · exact hghost F rc ι z C₂ r m₀ H C₁ G₀ J₀ η a b hC₂ hr hs' hf hm hmr hH hrm hη pη
        (zero_le_one.trans hG₀) (zero_le_one.trans hJ₀) hpair htail

end IsingOrderedGap.AppAB4
