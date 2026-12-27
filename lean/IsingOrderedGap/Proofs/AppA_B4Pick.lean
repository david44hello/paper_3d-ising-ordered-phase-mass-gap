-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Series
public import IsingOrderedGap.Proofs.AppA_B4ApplyPlan
public import IsingOrderedGap.Proofs.AppA_B4Keep

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppBB10

open IsingOrderedGap.AppAFull

/-! Select a single index for both families, preserving the exact
signed cost of tube hits. -/

variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]
variable {F : FiniteGraph V} {ι : Site → Option V} {z : Site}
variable {m₀ r n d l : ℕ}
variable {β H ν K R₀ A B C C' p q W u g : ℝ}
variable {P Q : ℕ → Plan V}

theorem Series.join (hs : Series F ι z m₀ r n l d ν K R₀ C' p q u g P Q)
    (rc : RandomCurrentModel F)
    (hd : 2 * (d + 1) ≤ n) (hl : l ≤ d)
    (hbands : ∀ j < n, 200 * windowScale m₀ j ≤ r) (hm₀ : 1 ≤ m₀) (hR₀ : 0 ≤ R₀)
    (hf : IsHomogeneousInCube F ι β z (20 * r)) (hscale : ((20 * r : ℕ) : ℝ) ≤ H)
    (hr : RegularAt F ι z m₀ n ν A B C K R₀)
    (ht : Family.HitAt β H C' p q W R₀ (d + 1))
    {π₁ π₂ ν₁ ν₂ α₁ α₂ : V → ℝ} {η : V → V → ℝ} {I O : ℝ}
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
    (hI : 0 < I) (hO : 0 < O) (hA : ∀ j, 0 < criticalA j) (hu : 0 < u) (hg : 0 < g)
    (hIeq : I = ∑ x, ∑ y, ∑ a, ∑ b, π₁ x * π₂ y * ν₁ a * ν₂ b * rc.M y b x a)
    (hOeq : O = ∑ x, ∑ y, ∑ a, ∑ b, η x y * α₁ a * α₂ b * rc.M y b x a)
    (GI GO : Test V)
    (hi : ∀ x y a b D, GI x y a b D → Fit F ι z (windowScale m₀) n ν A B C x D)
    (hgi : 3 / 4 * I ≤ ∑ x, ∑ y, ∑ a, ∑ b, ∑ D, if GI x y a b D then
      π₁ x * π₂ y * ν₁ a * ν₂ b * rc.compWeight y b D * F.pairDeleted D x a else 0)
    (ho : ∀ x y a b D, GO x y a b D → Fit F ι z (windowScale m₀) n ν A B C a D)
    (hgo : 3 / 4 * O ≤ ∑ x, ∑ y, ∑ a, ∑ b, ∑ D, if GO x y a b D then
      η x y * α₁ a * α₂ b * rc.compWeight y b D * F.pairDeleted D x a else 0)
    (hli : Family.load F (fun x y a b => π₁ x * π₂ y * ν₁ a * ν₂ b) (N₀ ι z m₀) (O₀ ι z r) ≤
       W ^ (n - (d+1)) * I)
    (hlo : Family.load F (fun x y a b => η x y * α₁ a * α₂ b) (N₀ ι z m₀) (O₀ ι z r) ≤
       W ^ (n - (d+1)) * O) :
    (g ^ 2 / 2) / (4 * u * u) * (I * O) / criticalA r ^ 2 ≤
      ∑ x, ∑ y, ∑ a, ∑ b, π₁ x * π₂ y * α₁ a * α₂ b * rc.M x a y b := by
  let ρ : Labels V := fun x y a b => π₁ x * π₂ y * ν₁ a * ν₂ b
  let τ : Labels V := fun x y a b => η x y * α₁ a * α₂ b
  have hρ : Family.Nonneg ρ := fun x y a b =>
    mul_nonneg (mul_nonneg (mul_nonneg (hweights x).1 (hweights y).2.1)
      (hweights a).2.2.1) (hweights b).2.2.2.1
  have hτ : Family.Nonneg τ := fun x y a b =>
    mul_nonneg (mul_nonneg (hη x y) (hweights a).2.2.2.2.1) (hweights b).2.2.2.2.2
  have fac {a b c : ℝ} (h : a * b * c ≠ 0) : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 :=
    ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h),right_ne_zero_of_mul (left_ne_zero_of_mul h),
      right_ne_zero_of_mul h⟩
  have si (x y a b) (he : ρ x y a b ≠ 0) : Within ι z m₀ x ∧ Within ι z m₀ y ∧
      ¬ Within ι z (r / 4) a ∧ ¬ Within ι z (r / 4) b := by
    obtain ⟨hxy,ha,hb⟩ := fac he
    exact ⟨(pπ x).1 (left_ne_zero_of_mul hxy),(pπ y).2 (right_ne_zero_of_mul hxy),
      fun ⟨q,hq,hq'⟩ => (pν a (.inl ha)).2 q hq hq',fun ⟨q,hq,hq'⟩ => (pν b (.inr hb)).2 q hq hq'⟩
  have so (x y a b) (he : τ x y a b ≠ 0) : Within ι z m₀ x ∧ Within ι z m₀ y ∧
      ¬ Within ι z (r / 4) a ∧ ¬ Within ι z (r / 4) b := by
    obtain ⟨hxy,ha,hb⟩ := fac he
    have hsub := AppA1Local261GProof.closedCube_mono z (by omega : r / 4 ≤ 2 * r)
    exact ⟨(pη x y hxy).1,(pη x y hxy).2,
      fun ⟨q,hq,hq'⟩ => pα a (.inl ha) q (hsub hq) hq',
      fun ⟨q,hq,hq'⟩ => pα b (.inr hb) q (hsub hq) hq'⟩
  have di := family_deficit_of_progression rc true 1 (1+l) P ρ I GI hd
    (by omega) (by omega) hbands hm₀ hR₀ hf hscale hr ht
    (fun i h => (hs i h).dens₁) (fun i h => by
      rw [Nat.add_assoc]; exact (hs i h).cov₁) hρ hIeq hI hgi hi si hli
  have do' := family_deficit_of_progression rc false (1+d) (1+d-l) Q τ O GO hd
    (by omega) (by omega) hbands hm₀ hR₀ hf hscale hr ht
    (fun i h => (hs i h).dens₂) (fun i h => by
      rw [Nat.add_assoc]; exact (hs i h).cov₂) hτ hOeq hO hgo ho so hlo
  obtain ⟨i,hidx,h₁,h₂⟩ := exists_common_scale (by omega) hI hO di do'
  exact (hs i hidx).join rc hweights hη sν₁ sν₂ sη pπ pη pν pα hI hO (hA _) (hA _) hu hg h₁ h₂

end IsingOrderedGap.AppAB4
