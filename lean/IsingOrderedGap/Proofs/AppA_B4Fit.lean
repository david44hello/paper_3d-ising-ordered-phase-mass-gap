-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_B4Density
public import IsingOrderedGap.Proofs.AppA_B4Family
public import IsingOrderedGap.Proofs.AppA_B4Window

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppAFull

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Reindex the loss sum and retain the row at the chosen end of the first arm.
The original Boolean test gives exactly the same restricted mass. -/
theorem exists_fit_of_good (F : FiniteGraph V) (rc : RandomCurrentModel F)
    (ι : Site → Option V) (z : Site) {H S : ℝ} {r m₀ : ℕ} {I_bands : Finset ℕ}
    {ν₀ C_L B C_var : ℝ} (t : Bool) (ρ : Labels V) (U : V → ℝ)
    (hm₀ : 1 ≤ m₀)
    (hbands : I_bands = (Finset.range I_bands.card).image (windowScale m₀))
    (hH : 2 ≤ H) (hlog : Real.log H ≤ B * I_bands.card) (hA : 0 < criticalA r)
    (hGood : ∃ Good : V → V → V → V → Finset V → Bool,
      (∀ x y a b D, Good x y a b D = true →
        0 < (if t then (F.deleteVertices D).pair x a else U a) ∧
        ∑ m ∈ I_bands, bandLoss F (F.deleteVertices D) ι z m ν₀ ≤
          C_L * (I_bands.card : ℝ) ∧
        ∀ m ∈ I_bands,
          let J := F.deleteVertices D
          let Vm := embeddedUniform ι (bandSet z m)
          let f := Row J x Vm
          let g := Row J a Vm
          0 < f ∧ 0 < g ∧
          |Real.log (f / criticalA r)| + |Real.log (g / U a)| ≤
            C_var * (1 + Real.log H + Real.log (bandLoss F J ι z m ν₀))) ∧
      (3 / 4 : ℝ) * S ≤
        ∑ x, ∑ y, ∑ a, ∑ b, ∑ D, if Good x y a b D = true then
          ρ x y a b * rc.compWeight y b D * F.pairDeleted D x a else 0) :
    ∃ G : Test V,
      (∀ x y a b D, G x y a b D →
        Fit F ι z (windowScale m₀) I_bands.card ν₀ C_L B C_var (keep t x a) D) ∧
      (3 / 4 : ℝ) * S ≤
        ∑ x, ∑ y, ∑ a, ∑ b, ∑ D, if G x y a b D then
          ρ x y a b * rc.compWeight y b D * F.pairDeleted D x a else 0 := by
  obtain ⟨Good, hrows, hmass⟩ := hGood
  let G : Test V := fun x y a b D => Good x y a b D = true
  refine ⟨G, ?_, ?_⟩
  · intro x y a b D hG
    obtain ⟨hpos, hloss, hrow⟩ := hrows x y a b D hG
    refine ⟨if t then criticalA r else U a, H, hH, ?_, hlog, ?_, ?_⟩
    · cases t
      · exact hpos
      · exact hA
    · have hs : StrictMono (windowScale m₀) := fun _ _ hij =>
        Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1 < 2 ^ 18) hij) hm₀
      conv_lhs at hloss => rw [hbands, Finset.sum_image hs.injective.injOn]
      exact hloss
    · intro j hj
      have hm : windowScale m₀ j ∈ I_bands := by
        rw [hbands]
        exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)
      obtain ⟨hf, hg, hfg⟩ := hrow _ hm
      cases t
      · exact ⟨hg, (le_add_of_nonneg_left (abs_nonneg _)).trans hfg⟩
      · exact ⟨hf, (le_add_of_nonneg_right (abs_nonneg _)).trans hfg⟩
  · apply hmass.trans_eq
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun D _ => ?_
    by_cases h : Good x y a b D = true <;> simp [G, h]

/-- The inner and outer good sets in `Joining` give the two inputs for
the family deficit estimate, retaining respectively the near and far mark. -/
theorem exists_fit_both (F : FiniteGraph V) (rc : RandomCurrentModel F)
    (ι : Site → Option V) (z : Site) {H I O : ℝ} {r : ℕ} {I_bands : Finset ℕ} {m₀ : ℕ}
    {π₁ π₂ ν₁ ν₂ α₁ α₂ : V → ℝ} {η : V → V → ℝ} {U₁ : V → ℝ}
    {ν₀ C_L B C_var : ℝ} (hm₀ : 1 ≤ m₀)
    (hbands : I_bands = (Finset.range I_bands.card).image (fun i => (2 ^ 18) ^ i * m₀))
    (hH : 2 ≤ H) (hlog : Real.log H ≤ B * I_bands.card) (hA : ∀ r, 0 < criticalA r)
    (hI : ∃ Good_I : V → V → V → V → Finset V → Bool,
      (∀ x y u w D, Good_I x y u w D = true →
        0 < (F.deleteVertices D).pair x u ∧
        ∑ m ∈ I_bands, bandLoss F (F.deleteVertices D) ι z m ν₀ ≤
          C_L * (I_bands.card : ℝ) ∧
        ∀ m ∈ I_bands,
          let J' := F.deleteVertices D
          let Vm := embeddedUniform ι (bandSet z m)
          let a_m := J'.pairMeasure (fun q => if q = x then 1 else 0) Vm
          let b_m := J'.pairMeasure (fun q => if q = u then 1 else 0) Vm
          0 < a_m ∧ 0 < b_m ∧
          |Real.log (a_m / criticalA r)| + |Real.log (b_m / criticalA r)| ≤
            C_var * (1 + Real.log H + Real.log (bandLoss F J' ι z m ν₀))) ∧
      (3 / 4 : ℝ) * I ≤
        ∑ x : V, ∑ y : V, ∑ u : V, ∑ w : V, ∑ D : Finset V,
          if Good_I x y u w D = true then
            π₁ x * π₂ y * ν₁ u * ν₂ w * rc.compWeight y w D * F.pairDeleted D x u
          else 0)
    (hO : ∃ Good_O : V → V → V → V → Finset V → Bool,
      (∀ x y a b D, Good_O x y a b D = true →
        0 < U₁ a ∧
        ∑ m ∈ I_bands, bandLoss F (F.deleteVertices D) ι z m ν₀ ≤
          C_L * (I_bands.card : ℝ) ∧
        ∀ m ∈ I_bands,
          let J' := F.deleteVertices D
          let Vm := embeddedUniform ι (bandSet z m)
          let a_m := J'.pairMeasure (fun q => if q = x then 1 else 0) Vm
          let b_m := J'.pairMeasure (fun q => if q = a then 1 else 0) Vm
          0 < a_m ∧ 0 < b_m ∧
          |Real.log (a_m / criticalA r)| + |Real.log (b_m / U₁ a)| ≤
            C_var * (1 + Real.log H + Real.log (bandLoss F J' ι z m ν₀))) ∧
      (3 / 4 : ℝ) * O ≤
        ∑ x : V, ∑ y : V, ∑ a : V, ∑ b : V, ∑ D : Finset V,
          if Good_O x y a b D = true then
            η x y * α₁ a * α₂ b * rc.compWeight y b D * F.pairDeleted D x a
          else 0) :
    (∃ G : Test V,
      (∀ x y a b D, G x y a b D →
        Fit F ι z (windowScale m₀) I_bands.card ν₀ C_L B C_var (keep true x a) D) ∧
      (3 / 4 : ℝ) * I ≤
        ∑ x, ∑ y, ∑ a, ∑ b, ∑ D, if G x y a b D then
          π₁ x * π₂ y * ν₁ a * ν₂ b * rc.compWeight y b D * F.pairDeleted D x a else 0) ∧
    (∃ G : Test V,
      (∀ x y a b D, G x y a b D →
        Fit F ι z (windowScale m₀) I_bands.card ν₀ C_L B C_var (keep false x a) D) ∧
      (3 / 4 : ℝ) * O ≤
        ∑ x, ∑ y, ∑ a, ∑ b, ∑ D, if G x y a b D then
          η x y * α₁ a * α₂ b * rc.compWeight y b D * F.pairDeleted D x a else 0) := by
  exact ⟨exists_fit_of_good F rc ι z true
      (fun x y a b => π₁ x * π₂ y * ν₁ a * ν₂ b) (fun _ => criticalA r)
      hm₀ hbands hH hlog (hA r) hI,
    exists_fit_of_good F rc ι z false
      (fun x y a b => η x y * α₁ a * α₂ b) U₁
      hm₀ hbands hH hlog (hA r) hO⟩

end IsingOrderedGap.AppAB4
