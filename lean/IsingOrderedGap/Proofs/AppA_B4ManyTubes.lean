-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Multi

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppBB10

open IsingOrderedGap.AppAFull

/-! Cover each tube by small patches. Only one patch per tube needs to
be visited, so the larger protective blocks may overlap within a tube. -/

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

private theorem arm_many_cover (W : Law V) (hw : Positive W) (S : Finset V) (k l : V)
    (T : I → Finset V) (A : I → Finset Site) (B : I → Site → Finset V)
    (h : ∀ i, T i ⊆ (A i).biUnion (B i)) :
    arm W S k l (fun D => ∀ i, ¬ Disjoint D (T i)) ≤
      ∑ x ∈ Fintype.piFinset A, arm W S k l (fun D => ∀ i, ¬ Disjoint D (B i (x i))) := by
  simp only [arm]
  rw [Finset.sum_comm (s := Fintype.piFinset A)]
  refine Finset.sum_le_sum fun D _ => ?_
  have hn (x : I → Site) (_ : x ∈ Fintype.piFinset A) :
      0 ≤ @ite ℝ (∀ i, ¬ Disjoint D (B i (x i))) (Classical.propDecidable _) (W S k l D) 0 := by split; exact hw _ _ _ _; exact le_rfl
  by_cases hh : ∀ i, ¬ Disjoint D (T i)
  · have he (i : I) : ∃ x ∈ A i, ¬ Disjoint D (B i x) := by
      obtain ⟨a,ha,ha'⟩ := Finset.not_disjoint_iff.mp (hh i)
      obtain ⟨x,hx,hx'⟩ := Finset.mem_biUnion.mp (h i ha')
      exact ⟨x,hx,Finset.not_disjoint_iff.mpr ⟨a,ha,hx'⟩⟩
    choose x hx hx' using he
    rw [ite_eq_left hh]
    have hh' := Finset.single_le_sum hn (Fintype.mem_piFinset.mpr hx)
    rw [ite_eq_left hx'] at hh'
    exact hh'
  · rw [ite_eq_right hh]
    exact Finset.sum_nonneg hn

variable [LinearOrder V] {β H c C p : ℝ}

theorem CollapsedConnectBound.tubes (h : CollapsedConnectBound.{0} β H c C p)
    (F : FiniteGraph V) (S N O : Finset V) (k l : V)
    (hk : k ∈ N) (hl : l ∈ O) (hno : Disjoint N O)
    (hz : ∀ x ∈ N, ∀ y ∈ O, F.J x y = 0)
    (ι : Site → Option V) (T : I → Finset V) (A : I → Finset Site) (R b : I → ℕ)
    (hcov : ∀ i, T i ⊆ (A i).biUnion (fun x => embeddedFinset ι (closedCube x (b i))))
    (hR : ∀ i, 1 ≤ b i ∧ b i < R i)
    (hf : ∀ i, ∀ x ∈ A i, IsHomogeneousInCube F ι β x (20 * R i))
    (hscale : ∀ i, ((20 * R i : ℕ) : ℝ) ≤ H)
    (hdis : ∀ i j, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j,
      Disjoint (embeddedFinset ι (closedCube x (R i))) (embeddedFinset ι (closedCube y (R j))))
    (hs : ∀ i, ∀ x ∈ A i, Disjoint (embeddedFinset ι (closedCube x (R i))) (N ∪ O))
    {q : ℝ} (hC : 0 ≤ C)
    (hprice : ∀ i, ((A i).card : ℝ) * (C * ((b i : ℝ) / R i) ^ p) ≤ q) :
    arm (activeW F) S k l (fun D => ∀ i, ¬ Disjoint D (T i)) ≤
      q ^ Fintype.card I * sources F N O k l := by
  let B := fun i x => embeddedFinset ι (closedCube x (b i))
  let price (i : I) := C * ((b i : ℝ) / R i) ^ p
  refine (arm_many_cover _ (activeW_nonneg F exists_randomCurrentModel) S k l T A B hcov).trans ?_
  calc
    _ ≤ ∑ _x ∈ Fintype.piFinset A, (∏ i, price i) * sources F N O k l := by
      refine Finset.sum_le_sum fun x hx => ?_
      have hx' := Fintype.mem_piFinset.mp hx
      exact h.multi F S N O k l hk hl hno hz ι x R b hR (fun i => hf i _ (hx' i))
        hscale (fun i j hij => hdis i j hij _ (hx' i) _ (hx' j)) (fun i => hs i _ (hx' i))
    _ = (∏ i, ((A i).card : ℝ) * price i) * sources F N O k l := by
      rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset, Nat.cast_prod,
        ← mul_assoc, ← Finset.prod_mul_distrib]
    _ ≤ _ := by
      rw [← Finset.card_univ, ← Finset.prod_const]
      exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀
        (fun i _ => by dsimp [price]; positivity) fun i _ => hprice i) (sources_nn _ _ _ _ _)

/-- The extra factor when the first component is exposed first. A
second source already removed from the graph contributes no mass. -/
noncomputable def available (F : FiniteGraph V) (i j k l : V) : ℝ :=
  arm (activeW F) univ i j (fun D => k ∉ D ∧ l ∉ D)

lemma two_many_bound (F : FiniteGraph V) (i j k l : V) (e : Event V)
    {P : ℝ} (ha : ∀ S, arm (activeW F) S k l e ≤ P) :
    two (activeW F) univ i j k l (all V) e ≤ available F i j k l * P := by
  rw [two_expand,available,arm,Finset.sum_mul]
  refine Finset.sum_le_sum fun D _ => ?_
  rw [ite_eq_left (show all V D from trivial)]
  by_cases hd : k ∉ D ∧ l ∉ D
  · rw [ite_eq_left hd]
    exact mul_le_mul_of_nonneg_left (ha _) (activeW_nonneg F exists_randomCurrentModel _ _ _ _)
  · rw [ite_eq_right hd,zero_mul]
    have he : ¬ (k ∈ (univ \ D : Finset V) ∧ l ∈ (univ \ D : Finset V)) := by simpa using hd
    simp only [arm,activeW,ite_eq_right he,ite_self,Finset.sum_const_zero,mul_zero,le_refl]

end IsingOrderedGap.AppAB4
