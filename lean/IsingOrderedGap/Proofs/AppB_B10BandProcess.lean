-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Order.Fin.Basic
public import IsingOrderedGap.Proofs.AppB_B10Kernel
public import IsingOrderedGap.Proofs.AppB_B10Process

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppBB10

/-! One transition per band. In a reverse history we erase off C and put
C back into the state after each transition. -/

namespace Path
variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
noncomputable section

def restore (P : Kernel (Finset V) n) (C : Finset V) : Kernel (Finset V) n :=
  fun i S T => ∑ U, if U ∪ C = T then P i (S \ C) U else 0

lemma restore_apply (P : Kernel (Finset V) n) (C : Finset V)
    (i : Fin n) (S : Finset V) (f : Finset V → ℝ) :
    (∑ T, restore P C i S T * f T) = ∑ U, P i (S \ C) U * f (U ∪ C) := by
  simp only [restore, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

lemma restore_markov (P : Kernel (Finset V) n) (hp : Markov P) (C : Finset V) :
    Markov (restore P C) := by
  refine ⟨fun i S T => Finset.sum_nonneg fun U _ => ite_nonneg (hp.1 i _ U) le_rfl, ?_⟩
  intro i S
  simpa only [mul_one, hp.2] using restore_apply P C i S (fun _ => 1)

lemma restore_subset {P : Kernel (Finset V) n} {C : Finset V}
    {i : Fin n} {S T : Finset V} (h : restore P C i S T ≠ 0) : C ⊆ T := by
  by_contra ht
  apply h
  refine Finset.sum_eq_zero fun U _ => ite_eq_right fun he => ht ?_
  exact he ▸ Finset.subset_union_right

omit [Fintype V] in
lemma shrinking {P : Kernel (Finset V) n} {start : Finset V}
    (hP : ∀ i S T, P i S T ≠ 0 → T ⊆ S)
    (a : History (Finset V) n) (ha : 0 < weight P start a) : Antitone a := by
  have hn : ∀ i : Fin n, P i (a i.castSucc) (a i.succ) ≠ 0 := by
    intro i h
    have hz := Finset.prod_eq_zero (f := fun j : Fin n => P j (a j.castSucc) (a j.succ))
      (Finset.mem_univ i) h
    simp [weight, hz] at ha
  exact Fin.antitone_iff_succ_le.mpr fun i => hP i _ _ (hn i)

variable {W : Finset V → V → V → Finset V → ℝ}
    {Ψ : V → V → Finset V → ℝ} {Z : Finset V → ℝ}

def bands (W : Finset V → V → V → Finset V → ℝ) (E : Fin n → Finset V)
    (t : Fin n → ℝ) : Kernel (Finset V) n := fun i => bandKernel W (E i) (t i)

lemma bands_commute (h : VacantCut W Ψ Z) (E : Fin n → Finset V)
    (t : Fin n → ℝ) (x y : V) (C : Finset V) (i : Fin n) (S T : Finset V) :
    bands W E t i S T * W T x y C = W S x y C * Real.exp (-(((C ∩ E i).card : ℝ) / t i)) *
      restore (bands W E t) C i S T := by
  have he := bandKernel_duality h (E i) (t i) x y C (fun U => if U = T then 1 else 0) S
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at he
  exact he

lemma bands_shrink (E : Fin n → Finset V) (t : Fin n → ℝ)
    (a : History (Finset V) n) (ha : 0 < weight (bands W E t) Finset.univ a) : Antitone a :=
  shrinking (fun i _ _ h => by
    by_contra hne
    exact h (bandKernel_eq_zero_of_not_subset W (E i) (t i) hne)) a ha

/-- Evolution of one marked component on the complement of the first. -/
lemma restore_weight (h : VacantCut W Ψ Z) (hnorm : ∀ S g, g ∈ S → ∑ R, W S g g R = 1)
    (E : Fin n → Finset V) (t : Fin n → ℝ) (C : Finset V)
    (x y : V) (B : Finset V) (i : Fin n) (S : Finset V) :
    (∑ T, restore (bands W E t) C i S T * W (T \ C) x y B) =
      W (S \ C) x y B * Real.exp (-(((B ∩ E i).card : ℝ) / t i)) := by
  rw [restore_apply (bands W E t) C i S (fun T => W (T \ C) x y B)]
  refine Eq.trans ?_ (bandKernel_weight h hnorm (E i) (t i) x y B (S \ C))
  refine Finset.sum_congr rfl fun U _ => ?_
  by_cases hu : U ⊆ S \ C
  · have he : (U ∪ C) \ C = U := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun hz => hz.1.resolve_right hz.2, fun hz => ⟨Or.inl hz,(Finset.mem_sdiff.mp (hu hz)).2⟩⟩
    rw [he]; rfl
  · simp only [bands, bandKernel_eq_zero_of_not_subset W (E i) (t i) hu, zero_mul]

end
end Path

end IsingOrderedGap.AppBB10
