-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_B4Assembly
public import IsingOrderedGap.Proofs.AppA_B4Prepared

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppAB4

variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]
variable {F : FiniteGraph V} {ι : Site → Option V} {z : Site}
variable {m₀ r m n N R : ℕ} {ν K R₀ C p q c g : ℝ} {P Q : Plan V}

/-- Join the two prepared cuts at a common scale. The inner cut retains
the near marks and the outer cut retains the exterior marks. -/
theorem Prepared.join (h : Prepared F ι z m₀ r m n N R ν K R₀ C p q c g P Q)
    (rc : RandomCurrentModel F) {π₁ π₂ ν₁ ν₂ α₁ α₂ : V → ℝ} {η : V → V → ℝ}
    {I O : ℝ}
    (hweights : ∀ v, 0 ≤ π₁ v ∧ 0 ≤ π₂ v ∧ 0 ≤ ν₁ v ∧ 0 ≤ ν₂ v ∧ 0 ≤ α₁ v ∧ 0 ≤ α₂ v)
    (hη : ∀ x y, 0 ≤ η x y)
    (sν₁ : ∑ u, ν₁ u = 1) (sν₂ : ∑ w, ν₂ w = 1) (sη : ∑ x, ∑ y, η x y = 1)
    (pπ : ∀ v, (π₁ v ≠ 0 → ∃ x ∈ closedCube z m₀, ι x = some v) ∧
              (π₂ v ≠ 0 → ∃ x ∈ closedCube z m₀, ι x = some v))
    (pη : ∀ x y, η x y ≠ 0 →
      (∃ qx ∈ closedCube z m₀, ι qx = some x) ∧ (∃ qy ∈ closedCube z m₀, ι qy = some y))
    (pν : ∀ v, (ν₁ v ≠ 0 ∨ ν₂ v ≠ 0) →
      (∃ x ∈ closedCube z (2 * r), ι x = some v) ∧
      (∀ x ∈ closedCube z (r / 4), ι x ≠ some v))
    (pα : ∀ v, (α₁ v ≠ 0 ∨ α₂ v ≠ 0) → ∀ x ∈ closedCube z (2 * r), ι x ≠ some v)
    (hI : 0 < I) (hO : 0 < O) (hAr : 0 < criticalA r) (hAR : 0 < criticalA R)
    (hc : 0 < c) (hg : 0 < g)
    (hi : I / 2 ≤ Family.mass F (fun x y a b => π₁ x * π₂ y * ν₁ a * ν₂ b)
      true P (fun x _ _ _ => Eligible F ι z m n ν K R₀ x))
    (ho : O / 2 ≤ Family.mass F (fun x y a b => η x y * α₁ a * α₂ b)
      false Q (fun _ _ a _ => Eligible F ι z R N ν K R₀ a)) :
    (g ^ 2 / 2) / (4 * c * c) * (I * O) / criticalA r ^ 2 ≤
      ∑ x, ∑ y, ∑ a, ∑ b, π₁ x * π₂ y * α₁ a * α₂ b * rc.M x a y b := by
  have factors {s t u : ℝ} (hne : s * t * u ≠ 0) : s ≠ 0 ∧ t ≠ 0 ∧ u ≠ 0 :=
    ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hne),
      right_ne_zero_of_mul (left_ne_zero_of_mul hne), right_ne_zero_of_mul hne⟩
  have near {x y : V} (hne : π₁ x * π₂ y ≠ 0) : Within ι z m₀ x ∧ Within ι z m₀ y :=
    ⟨(pπ x).1 (left_ne_zero_of_mul hne), (pπ y).2 (right_ne_zero_of_mul hne)⟩
  have outside (v : V) (hv : α₁ v ≠ 0 ∨ α₂ v ≠ 0) : ¬ Within ι z (2 * r) v :=
    fun ⟨x, hx, he⟩ => pα v hv x hx he
  refine Plan.weighted_join F AppBB10.exists_randomCurrentModel rc
    (p := P) (q := Q) (U := fun x _ _ _ => Eligible F ι z m n ν K R₀ x)
    (T := fun _ _ a _ => Eligible F ι z R N ν K R₀ a)
    hweights hη sν₁ sν₂ sη hI hO hAr hAR hc hc hg ⟨hi, ho, ?_, ?_, ?_⟩
  · intro x y a b hne
    obtain ⟨hxy, ha, hb⟩ := factors hne
    obtain ⟨hx, hy⟩ := near hxy
    obtain ⟨ha₁, ha₂⟩ := pν a (.inl ha)
    obtain ⟨hb₁, hb₂⟩ := pν b (.inr hb)
    exact h.cut₁ x y a b hx hy ha₁ (fun ⟨u, hu, he⟩ => ha₂ u hu he)
      hb₁ (fun ⟨w, hw, he⟩ => hb₂ w hw he)
  · intro x y a b hne
    obtain ⟨hxy, ha, hb⟩ := factors hne
    obtain ⟨hx, hy⟩ := pη x y hxy
    exact h.cut₂ x y a b hx hy (outside a (.inl ha)) (outside b (.inr hb))
  · intro x y a b hne
    obtain ⟨hxy, ha, hb⟩ := factors hne
    obtain ⟨hx, hy⟩ := near hxy
    exact h.conn x y a b hx hy (outside a (.inl ha)) (outside b (.inr hb))

end IsingOrderedGap.AppAB4
