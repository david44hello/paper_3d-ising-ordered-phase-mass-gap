-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_CapacityChain
public import IsingOrderedGap.Proofs.AppA_A6GhostBounds
import all IsingOrderedGap.Proofs.AppA_A6GhostBounds

/-!
# Appendix B.2 — Product density for the two independent spin copies

In the joint loss estimate of LowTemp, Lemma 3.14, each centre contributes a
nonnegative test on both copies. The log-odds bound separates one such test
from all remaining tests at a cost of `exp C` for each copy.
-/

@[expose] public section

open scoped Classical
open MeasureTheory IsingOrderedGap.AppAFull

namespace IsingOrderedGap.AppBB10

private def restriction (Λ S : Finset Site) (σ : Λ → Bool) : S → Bool :=
  fun x => extend Λ σ x.val

private lemma restriction_iff (Λ S : Finset Site) (σ : Λ → Bool)
    (τ : Site → Bool) (a : S → Bool) (ha : ∀ x : S, τ x.val = a x) :
    (∀ x ∈ S, extend Λ σ x = τ x) ↔ restriction Λ S σ = a := by
  constructor
  · intro h
    exact funext fun x => (h x.val x.property).trans (ha x)
  · intro h x hx
    exact (congrFun h ⟨x, hx⟩).trans (ha ⟨x, hx⟩).symm

/-- Paste the two prescribed assignments into a single configuration for the
log-odds bound, then identify all three masses as finite Gibbs means. -/
private lemma assignment_le (β : ℝ) (Λ B D : Finset Site) (hB : B ⊆ Λ) (hD : D ⊆ Λ)
    (hd : Disjoint B D) {C : ℝ}
    (hsep : ∀ τ, |logOdds (couplingLaw (coupling β) Λ 0 : Measure _) B D τ| ≤ C)
    (a : B → Bool) (b : D → Bool) :
    let J := fun u v : Λ => coupling β u.val v.val
    gibbsMean J 0 (fun σ =>
      if (restriction Λ B σ, restriction Λ D σ) = (a, b) then 1 else 0) ≤
    Real.exp C * (gibbsMean J 0 (fun σ => if restriction Λ B σ = a then 1 else 0) *
      gibbsMean J 0 (fun σ => if restriction Λ D σ = b then 1 else 0)) := by
  let τ : Site → Bool := fun x => if hx : x ∈ B then a ⟨x, hx⟩ else extend D b x
  have ha : ∀ x : B, τ x.val = a x := fun x => by simp [τ, x.property]
  have hb : ∀ x : D, τ x.val = b x := by
    intro x
    have hx : x.val ∉ B := fun h => Finset.disjoint_left.mp hd h x.property
    simp [τ, hx, extend, x.property]
  have hunion (σ : Λ → Bool) :
      (∀ x ∈ B ∪ D, extend Λ σ x = τ x) ↔
        (restriction Λ B σ, restriction Λ D σ) = (a, b) := by
    rw [Finset.forall_mem_union, restriction_iff Λ B σ τ a ha,
      restriction_iff Λ D σ τ b hb, Prod.mk.injEq]
  obtain ⟨eB, pB⟩ := assignmentMass_couplingLaw_eq_local (coupling β) Λ B τ hB
  obtain ⟨eD, pD⟩ := assignmentMass_couplingLaw_eq_local (coupling β) Λ D τ hD
  obtain ⟨eBD, pBD⟩ := assignmentMass_couplingLaw_eq_local (coupling β) Λ (B ∪ D) τ
    (Finset.union_subset hB hD)
  have hlog := (abs_le.mp (hsep τ)).2
  unfold logOdds at hlog
  have h := (div_le_iff₀ (mul_pos pB pD)).mp
    ((Real.log_le_iff_le_exp (div_pos pBD (mul_pos pB pD))).mp hlog)
  rw [eBD, eB, eD] at h
  simpa only [hunion, restriction_iff Λ B _ τ a ha, restriction_iff Λ D _ τ b hb,
    Pi.zero_def] using h

/-- Group a Gibbs mean by the values of a finite observable. -/
private lemma mean_partition {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α]
    [DecidableEq α] (J : V → V → ℝ) (X : (V → Bool) → α) (F : α → ℝ) :
    gibbsMean J 0 (fun σ => F (X σ)) =
      ∑ a, F a * gibbsMean J 0 (fun σ => if X σ = a then 1 else 0) := by
  simp_rw [← gibbsMean_const_mul]
  rw [← gibbsMean_sum]
  congr 1
  funext σ
  simp [mul_ite]

private lemma factors_through {Λ : Finset Site} (S : Finset Site)
    (F : (Λ → Bool) → ℝ) (hF : ∀ σ, 0 ≤ F σ)
    (hlocal : ∀ σ τ, (∀ v : Λ, v.val ∈ S → σ v = τ v) → F σ = F τ) :
    ∃ f : (S → Bool) → ℝ, (∀ a, 0 ≤ f a) ∧ F = fun σ => f (restriction Λ S σ) := by
  refine ⟨fun a => F (fun v => extend S a v.val), fun _ => hF _, ?_⟩
  funext σ
  apply hlocal
  intro v hv
  simp [extend, hv, restriction, v.property]

/-- Sum the assignment bound against the two nonnegative local observables. -/
private lemma one_copy_split (β : ℝ) (Λ B D : Finset Site) (hB : B ⊆ Λ) (hD : D ⊆ Λ)
    (hd : Disjoint B D) {C : ℝ}
    (hsep : ∀ τ, |logOdds (couplingLaw (coupling β) Λ 0 : Measure _) B D τ| ≤ C)
    (F G : (Λ → Bool) → ℝ) (hF : ∀ σ, 0 ≤ F σ) (hG : ∀ σ, 0 ≤ G σ)
    (hFloc : ∀ σ τ, (∀ v : Λ, v.val ∈ B → σ v = τ v) → F σ = F τ)
    (hGloc : ∀ σ τ, (∀ v : Λ, v.val ∈ D → σ v = τ v) → G σ = G τ) :
    let J := fun u v : Λ => coupling β u.val v.val
    gibbsMean J 0 (fun σ => F σ * G σ) ≤
      Real.exp C * (gibbsMean J 0 F * gibbsMean J 0 G) := by
  intro J
  obtain ⟨f, hf, rfl⟩ := factors_through B F hF hFloc
  obtain ⟨g, hg, rfl⟩ := factors_through D G hG hGloc
  rw [mean_partition J (fun σ => (restriction Λ B σ, restriction Λ D σ))
        (fun z => f z.1 * g z.2),
      mean_partition J (restriction Λ B) f, mean_partition J (restriction Λ D) g,
      Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  exact (mul_le_mul_of_nonneg_left (assignment_le β Λ B D hB hD hd hsep a b)
    (mul_nonneg (hf a) (hg b))).trans_eq (by ring)

private lemma iterated_mean {V : Type*} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (F : (V → Bool) × (V → Bool) → ℝ) :
    twoCopyMean J 0 F = gibbsMean J 0 (fun σ => gibbsMean J 0 (fun τ => F (σ, τ))) := by
  unfold twoCopyMean gibbsMean
  rw [Fintype.sum_prod_type]
  simp only [← mul_div_assoc, ← Finset.sum_div, div_div, Finset.mul_sum, mul_assoc]

private lemma mean_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) {F : (V → Bool) → ℝ} (hF : ∀ σ, 0 ≤ F σ) :
    0 ≤ gibbsMean J 0 F :=
  (gibbsMean_const J 0 0).symm.trans_le (gibbsMean_mono J 0 hF)

/-- Split the second copy with the first held fixed. Averaging out that
copy preserves locality, so the same bound applies to the first copy. -/
private lemma two_copy_split (β : ℝ) (Λ B D : Finset Site) (hB : B ⊆ Λ) (hD : D ⊆ Λ)
    (hd : Disjoint B D) {C : ℝ}
    (hsep : ∀ τ, |logOdds (couplingLaw (coupling β) Λ 0 : Measure _) B D τ| ≤ C)
    (F G : (Λ → Bool) × (Λ → Bool) → ℝ) (hF : ∀ p, 0 ≤ F p) (hG : ∀ p, 0 ≤ G p)
    (hFloc : ∀ p q, (∀ v : Λ, v.val ∈ B → p.1 v = q.1 v ∧ p.2 v = q.2 v) → F p = F q)
    (hGloc : ∀ p q, (∀ v : Λ, v.val ∈ D → p.1 v = q.1 v ∧ p.2 v = q.2 v) → G p = G q) :
    let J := fun u v : Λ => coupling β u.val v.val
    twoCopyMean J 0 (fun p => F p * G p) ≤
      Real.exp (2 * C) * (twoCopyMean J 0 F * twoCopyMean J 0 G) := by
  intro J
  let f := fun σ => gibbsMean J 0 (fun τ => F (σ, τ))
  let g := fun σ => gibbsMean J 0 (fun τ => G (σ, τ))
  have hsecond (σ : Λ → Bool) :
      gibbsMean J 0 (fun τ => F (σ, τ) * G (σ, τ)) ≤ Real.exp C * (f σ * g σ) :=
    one_copy_split β Λ B D hB hD hd hsep (fun τ => F (σ, τ)) (fun τ => G (σ, τ))
      (fun _ => hF _) (fun _ => hG _)
      (fun _ _ h => hFloc _ _ fun v hv => ⟨rfl, h v hv⟩)
      (fun _ _ h => hGloc _ _ fun v hv => ⟨rfl, h v hv⟩)
  have hfirst := one_copy_split β Λ B D hB hD hd hsep f g
    (fun _ => mean_nonneg J fun _ => hF _) (fun _ => mean_nonneg J fun _ => hG _)
    (fun _ _ h => congrArg (gibbsMean J 0) (funext fun τ =>
      hFloc (_, τ) (_, τ) fun v hv => ⟨h v hv, rfl⟩))
    (fun _ _ h => congrArg (gibbsMean J 0) (funext fun τ =>
      hGloc (_, τ) (_, τ) fun v hv => ⟨h v hv, rfl⟩))
  rw [iterated_mean, iterated_mean J F, iterated_mean J G, two_mul, Real.exp_add, mul_assoc]
  refine (gibbsMean_mono J 0 hsecond).trans ?_
  rw [gibbsMean_const_mul]
  exact mul_le_mul_of_nonneg_left hfirst (Real.exp_pos _).le

/-- Finite product density bound for separated regions in the zero-field
homogeneous box. Each factor can use both spin copies on its own region.
At each insertion the other factors depend only on the union of their regions. -/
theorem separated_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ℝ) (Λ : Finset Site) (B : ι → Finset Site)
    (hB : ∀ i, B i ⊆ Λ) (hdisj : Pairwise (fun i j => Disjoint (B i) (B j)))
    {C : ℝ} (hC : 0 ≤ C)
    (hsep : ∀ i, ∀ D : Finset Site, D ⊆ (Finset.univ.erase i).biUnion B →
      ∀ τ, |logOdds (couplingLaw (coupling β) Λ 0 : Measure _) (B i) D τ| ≤ C)
    (f : ι → (Λ → Bool) × (Λ → Bool) → ℝ) (hf : ∀ i p, 0 ≤ f i p)
    (hloc : ∀ i p q, (∀ v : Λ, v.val ∈ B i → p.1 v = q.1 v ∧ p.2 v = q.2 v) →
      f i p = f i q) :
    let J : Λ → Λ → ℝ := fun a b => coupling β a.val b.val
    twoCopyMean J 0 (fun p => ∏ i, f i p) ≤
      Real.exp (2 * C * (Fintype.card ι : ℝ)) * ∏ i, twoCopyMean J 0 (f i) := by
  intro J
  have hcost : 1 ≤ Real.exp (2 * C) := Real.one_le_exp (mul_nonneg zero_le_two hC)
  have hprod (s : Finset ι) :
      twoCopyMean J 0 (fun p => ∏ i ∈ s, f i p) ≤
        Real.exp (2 * C * (s.card : ℝ)) * ∏ i ∈ s, twoCopyMean J 0 (f i) := by
    induction s using Finset.induction_on with
    | empty => simp [iterated_mean, gibbsMean_const]
    | @insert i s hi ih =>
      let D := s.biUnion B
      have hD : D ⊆ Λ := Finset.biUnion_subset.mpr fun j _ => hB j
      have hne : ∀ j ∈ s, i ≠ j := fun j hj hij => hi (hij.symm ▸ hj)
      have hd : Disjoint (B i) D := by
        refine Finset.disjoint_left.mpr fun x hx hxD => ?_
        obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hxD
        exact Finset.disjoint_left.mp (hdisj (hne j hj)) hx hxj
      have hrest : D ⊆ (Finset.univ.erase i).biUnion B :=
        Finset.biUnion_subset_biUnion_of_subset_left B fun j hj =>
          Finset.mem_erase.mpr ⟨(hne j hj).symm, Finset.mem_univ j⟩
      have hsplit := two_copy_split β Λ (B i) D (hB i) hD hd (hsep i D hrest)
        (f i) (fun p => ∏ j ∈ s, f j p) (hf i)
        (fun p => Finset.prod_nonneg fun j _ => hf j p) (hloc i)
        (fun p q hpq => Finset.prod_congr rfl fun j hj =>
          hloc j p q fun v hv => hpq v (Finset.mem_biUnion.mpr ⟨j, hj, hv⟩))
      have hmean : 0 ≤ twoCopyMean J 0 (f i) := by
        rw [iterated_mean]
        exact mean_nonneg J fun _ => mean_nonneg J fun _ => hf i _
      simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
        Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add]
      refine hsplit.trans ?_
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih hmean)
        (zero_le_one.trans hcost)).trans_eq (by ring)
  simpa only [Finset.card_univ] using hprod Finset.univ

end IsingOrderedGap.AppBB10
