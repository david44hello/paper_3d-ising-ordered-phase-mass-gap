-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B6Switch

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB6

open IsingOrderedGap.AppAFull
open IsingOrderedGap.RandomCurrentMeet
open IsingOrderedGap.AppBB3Collapsed

section TwoCurrentModel

variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]

/-- The two-copy identity determines all component weights on the edge graph. -/
lemma rc_compWeight_eq_edge (F : FiniteGraph V) (rc : RandomCurrentModel F) :
    rc.compWeight = compWeightEdge F := by
  -- As in `RandomCurrentModel.compWeight_unique`, test against the indicator
  -- that all zero coordinates lie in T. Only subsets of T contribute.
  classical
  funext i j S
  refine Finset.strongInductionOn
    (p := fun T : Finset V =>
      rc.compWeight i j T = compWeightEdge F i j T) S ?_
  intro T ih

  let f : (V → ℝ) → ℝ := fun q =>
    if ∀ v : V, q v = 0 → v ∈ T then 1 else 0

  have hf (q : V → ℝ) : 0 ≤ f q := by
    dsimp only [f]
    split
    · exact zero_le_one
    · exact le_rfl

  have he (q : V → ℝ) : f (-q) = f q := by
    simp [f, neg_eq_zero]

  let g (D : Finset V)
      (p : (V → Bool) × (V → Bool)) : ℝ :=
    f (fun v =>
      if v ∈ D then 0
      else (spin (p.1 v) + spin (p.2 v)) / 2)

  let K (D : Finset V) : ℝ :=
    let J := (F.deleteVertices D).J
    (∑ p : (V → Bool) × (V → Bool),
      weight J (fun _ => 0) p.1 *
      weight J (fun _ => 0) p.2 * g D p) /
    (partitionFn J (fun _ => 0) *
      partitionFn J (fun _ => 0))

  have hsum :
      (∑ D : Finset V, rc.compWeight i j D * K D) =
      ∑ D : Finset V, compWeightEdge F i j D * K D := by
    exact Eq.trans
      (Eq.symm (rc.switching_two_copy i j f hf he))
      (compWeightEdge_switching_two_copy F i j f)

  have hoff (D : Finset V) (hD : ¬ D ⊆ T) :
      K D = 0 := by
    obtain ⟨v, hvD, hvT⟩ := Finset.not_subset.mp hD
    have hg (p : (V → Bool) × (V → Bool)) :
        g D p = 0 := by
      dsimp only [g, f]
      apply ite_eq_right
      intro hall
      exact hvT (hall v (by simp [hvD]))
    simp [K, hg]

  have hdiag : 0 < K T := by
    let u : V → Bool := fun _ => true
    have hg : g T (u, u) = 1 := by
      dsimp only [g, f]
      apply ite_eq_left
      intro v hv
      by_contra hvT
      rw [ite_eq_right hvT] at hv
      change ((1 : ℝ) + 1) / 2 = 0 at hv
      have hu : (0 : ℝ) < 1 + 1 :=
        add_pos zero_lt_one zero_lt_one
      exact (div_pos hu zero_lt_two).ne' hv

    dsimp only [K]
    refine div_pos ?_
      (mul_pos (partitionFn_pos _ _) (partitionFn_pos _ _))
    refine Finset.sum_pos' ?_ ?_
    · intro p _
      exact mul_nonneg
        (mul_nonneg (weight_pos _ _ _).le
          (weight_pos _ _ _).le)
        (hf _)
    · refine ⟨(u, u), Finset.mem_univ _, ?_⟩
      rw [hg, mul_one]
      exact mul_pos (weight_pos _ _ _) (weight_pos _ _ _)

  have hz :
      (∑ D : Finset V,
        (rc.compWeight i j D - compWeightEdge F i j D) *
          K D) = 0 := by
    simpa only [sub_mul, Finset.sum_sub_distrib]
      using sub_eq_zero.mpr hsum

  rw [Finset.sum_eq_single_of_mem T
    (Finset.mem_univ T)] at hz
  · exact sub_eq_zero.mp
      ((mul_eq_zero.mp hz).resolve_right hdiag.ne')
  · intro D _ hne
    by_cases hDT : D ⊆ T
    · rw [ih D
        (Finset.ssubset_iff_subset_ne.mpr ⟨hDT, hne⟩),
        sub_self, zero_mul]
    · rw [hoff D hDT, mul_zero]

end TwoCurrentModel
end IsingOrderedGap.AppAB6
