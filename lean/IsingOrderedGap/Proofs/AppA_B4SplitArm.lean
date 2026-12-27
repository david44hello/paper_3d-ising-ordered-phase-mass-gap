-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppAB6 IsingOrderedGap.AppBB10

/-!
The lower comparisons used in pointwise joining (Hot, Section 7) hold at
constant one. GKS makes the ratio of the complementary partition sum to the
full partition sum increase under prior deletion. Hence any prescribed
component disjoint from that deletion gains weight. No separation scale
or density estimate is needed for this direction of LowTemp (A.3).
-/

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### Monotonicity of the vacancy ratio -/

-- Multiplying by a ferromagnetic Boltzmann factor increases the mass
-- even for a signed function whose spin moments are all nonnegative.
private lemma tilt_mass {f : (V → Bool) → ℝ} (hf : SpinPositive f)
    {ι : Type} (s : Finset ι) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (a : ι → V → ℕ) :
    SpinPositive (fun σ => f σ * Real.exp (∑ i ∈ s, c i * spinProd (a i) σ)) ∧
    ∑ σ, f σ ≤ ∑ σ, f σ * Real.exp (∑ i ∈ s, c i * spinProd (a i) σ) := by
  induction s using Finset.induction_on with
  | empty => simp [hf]
  | insert i s hi ih =>
    let g (σ : V → Bool) := f σ * Real.exp (∑ j ∈ s, c j * spinProd (a j) σ)
    have hg : SpinPositive g := ih.1
    have hg0 : 0 ≤ ∑ σ, g σ := by simpa [spinProd] using hg 0
    simp only [Finset.sum_insert hi, add_comm (c i * _), Real.exp_add, ← mul_assoc]
    refine ⟨hg.mul_exp (hc i) (a i), ih.2.trans ?_⟩
    change ∑ σ, g σ ≤ ∑ σ, g σ * Real.exp (c i * spinProd (a i) σ)
    calc
      _ ≤ Real.cosh (c i) * ∑ σ, g σ +
          Real.sinh (c i) * ∑ σ, g σ * spinProd (a i) σ :=
        le_add_of_le_of_nonneg (le_mul_of_one_le_left hg0 (Real.one_le_cosh _))
          (mul_nonneg (Real.sinh_nonneg_iff.mpr (hc i)) (hg _))
      _ = _ := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rcases spinProd_eq_or (a i) σ with h | h
        · rw [h, mul_one, mul_one, ← Real.cosh_add_sinh]
          ring
        · rw [h, mul_neg_one, mul_neg_one, ← Real.cosh_sub_sinh]
          ring

private lemma tilt_weight_mass {f : (V → Bool) → ℝ} (hf : SpinPositive f)
    {K : V → V → ℝ} (hK : ∀ u v, 0 ≤ K u v) :
    ∑ σ, f σ ≤ ∑ σ, f σ * weight K 0 σ := by
  simp only [weight_eq_exp_sum]
  refine (tilt_mass hf Finset.univ _ (fun i => ?_) _).2
  rcases i with p | v
  · exact div_nonneg (hK _ _) zero_le_two
  · exact le_rfl

omit [DecidableEq V] in
private lemma weight_add_zero (J K : V → V → ℝ) (σ : V → Bool) :
    weight (J + K) 0 σ = weight J 0 σ * weight K 0 σ := by
  simp only [weight, interaction, Pi.add_apply, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, add_mul, Finset.sum_add_distrib, mul_add, Real.exp_add]

private lemma partition_mono {J L : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v)
    (hJL : ∀ u v, J u v ≤ L u v) : partitionFn J 0 ≤ partitionFn L 0 := by
  have hf : SpinPositive (weight J 0) :=
    sum_weight_mul_spinProd_nonneg J hJ 0 (fun _ => le_rfl)
  have hK : ∀ u v, 0 ≤ (L - J) u v := fun u v => sub_nonneg.mpr (hJL u v)
  simpa only [partitionFn, ← weight_add_zero, add_sub_cancel] using tilt_weight_mass hf hK

-- GKS II applied to the difference of the two normalized Gibbs laws,
-- with denominators cleared. Tilt both by the smaller increment first.
private lemma partition_ratio_anti {J L K M : V → V → ℝ}
    (hJ : ∀ u v, 0 ≤ J u v) (hJL : ∀ u v, J u v ≤ L u v)
    (hK : ∀ u v, 0 ≤ K u v) (hKM : ∀ u v, K u v ≤ M u v) :
    partitionFn L 0 / partitionFn (L + M) 0 ≤ partitionFn J 0 / partitionFn (J + K) 0 := by
  let f (σ : V → Bool) :=
    weight L 0 σ * partitionFn J 0 - weight J 0 σ * partitionFn L 0
  have hf : SpinPositive f := by
    intro e
    have h := gibbsMean_spinProd_mono J L hJ hJL 0 0 (fun _ => le_rfl) (fun _ => le_rfl) e
    rw [gibbsMean, gibbsMean, div_le_div_iff₀ (partitionFn_pos _ _) (partitionFn_pos _ _)] at h
    simp only [f, sub_mul, mul_right_comm _ (partitionFn _ _) (spinProd e _),
      Finset.sum_sub_distrib, ← Finset.sum_mul, sub_nonneg]
    exact h
  have hs : ∑ σ, f σ = 0 := by
    simp only [f, Finset.sum_sub_distrib, ← Finset.sum_mul]
    unfold partitionFn
    exact sub_eq_zero.mpr (mul_comm _ _)
  have ht := tilt_weight_mass hf hK
  rw [hs] at ht
  simp only [f, sub_mul, mul_right_comm _ (partitionFn _ _) (weight K 0 _),
    ← weight_add_zero, Finset.sum_sub_distrib, ← Finset.sum_mul, sub_nonneg] at ht
  rw [div_le_div_iff₀ (partitionFn_pos _ _) (partitionFn_pos _ _), mul_comm, mul_comm (partitionFn J 0)]
  refine le_trans ht (mul_le_mul_of_nonneg_right (partition_mono ?_ ?_) (partitionFn_pos _ _).le)
  · exact fun u v => add_nonneg ((hJ u v).trans (hJL u v)) (hK u v)
  · exact fun u v => add_le_add le_rfl (hKM u v)

/-- Strengthening the couplings decreases the relative vacuum weight of
deleting a fixed set. Both partition sums use the same ambient spin space. -/
theorem currentZ_deleted_ratio_anti {G F : FiniteGraph V} (h : G.IsSubgraph F)
    (D : Finset V) :
    currentZ (F.deleteVertices D) / currentZ F ≤ currentZ (G.deleteVertices D) / currentZ G := by
  let K (H : FiniteGraph V) (u v : V) := if u ∈ D ∨ v ∈ D then H.J u v else 0
  have hadd (H : FiniteGraph V) : (H.deleteVertices D).J + K H = H.J := by
    funext u v
    simp only [FiniteGraph.deleteVertices, Pi.add_apply, K]
    split <;> simp
  have hdel : (G.deleteVertices D).IsSubgraph (F.deleteVertices D) := by
    intro u v
    simp only [FiniteGraph.deleteVertices]
    split
    · exact le_rfl
    · exact h u v
  have hK : ∀ u v, 0 ≤ K G u v := fun u v => ite_nonneg (G.nonneg u v) le_rfl
  have hKF : ∀ u v, K G u v ≤ K F u v := by
    intro u v
    unfold K
    split
    · exact h u v
    · exact le_rfl
  have hr := partition_ratio_anti (G.deleteVertices D).nonneg hdel hK hKF
  rw [hadd, hadd] at hr
  have h2 : (2 : ℝ) ^ (-(Fintype.card V : ℤ)) ≠ 0 := by positivity
  simp only [currentZ, mul_div_mul_left _ _ h2]
  exact hr

variable (F : FiniteGraph V)

private lemma activeZ_erase (S D : Finset V) :
    activeZ F (S \ D) = currentZ ((F.deleteVertices (Finset.univ \ S)).deleteVertices D) := by
  have hJ : (F.deleteVertices (Finset.univ \ (S \ D))).J =
      ((F.deleteVertices (Finset.univ \ S)).deleteVertices D).J := by
    funext u v
    by_cases hu : u ∈ D <;> by_cases hv : v ∈ D <;>
      simp [FiniteGraph.deleteVertices, hu, hv]
  unfold activeZ currentZ
  rw [hJ]

/-- Shrinking the active set increases its complementary partition ratio.
The deleted set may even contain vertices already absent from either graph. -/
theorem activeZ_ratio_anti {T S : Finset V} (hTS : T ⊆ S) (D : Finset V) :
    activeZ F (S \ D) / activeZ F S ≤ activeZ F (T \ D) / activeZ F T := by
  rw [activeZ_erase, activeZ_erase]
  apply currentZ_deleted_ratio_anti
  intro u v
  simp only [FiniteGraph.deleteVertices]
  split
  · exact (F.deleteVertices (Finset.univ \ S)).nonneg u v
  · rename_i h
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_or, not_not] at h
    simp [hTS h.1, hTS h.2]

/-! ### Prescribed components -/

variable [LinearOrder V]

private lemma active_pos : Positive (activeW F) := by
  intro S x y C
  rw [(activeW_vacantCut F).weight]
  exact ite_nonneg (div_nonneg (mul_nonneg (Ψ_pair_nonneg F x y C)
    (sq_nonneg _)) (sq_nonneg _)) le_rfl

/-- Pointwise monotonicity for any component missed by a prior deletion. -/
theorem activeW_le_sdiff (S : Finset V) (x u : V) {R C : Finset V}
    (hRC : Disjoint R C) :
    activeW F S x u C ≤ activeW F (S \ R) x u C := by
  by_cases hw : activeW F S x u C = 0
  · rw [hw]
    exact active_pos F _ _ _ _
  have hs := (activeW_vacantCut F).support hw
  have ht : x ∈ C ∧ u ∈ C ∧ C ⊆ S \ R :=
    ⟨hs.1, hs.2.1, fun _ hz => Finset.mem_sdiff.mpr
      ⟨hs.2.2 hz, fun hr => Finset.disjoint_left.mp hRC hr hz⟩⟩
  rw [(activeW_vacantCut F).weight, (activeW_vacantCut F).weight,
    ite_eq_left hs, ite_eq_left ht, mul_div_assoc, mul_div_assoc, ← div_pow, ← div_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (div_nonneg (activeZ_pos F _).le (activeZ_pos F _).le)
    (activeZ_ratio_anti F (show S \ R ⊆ S from Finset.sdiff_subset) C) 2)
    (Ψ_pair_nonneg F x u C)

/-- The independent product is a lower bound for two disjoint arms. -/
theorem activeW_mul_le_joint (S : Finset V) (x u y v : V) {C D : Finset V}
    (hCD : Disjoint C D) :
    activeW F S x u C * activeW F S y v D ≤ joint (activeW F) S x u y v C D :=
  mul_le_mul_of_nonneg_left (activeW_le_sdiff F S y v hCD) (active_pos F _ _ _ _)

/-- Sum the two-arm comparison over any two events forcing disjointness.
In particular, the active set may already have lost an arbitrary component. -/
theorem arm_mul_arm_le_two (S : Finset V) (x u y v : V) (P Q : Event V)
    (hpq : ∀ C D, P C → Q D → Disjoint C D) :
    arm (activeW F) S x u P * arm (activeW F) S y v Q ≤
      two (activeW F) S x u y v P Q := by
  rw [arm, arm, Finset.sum_mul_sum, two]
  refine Finset.sum_le_sum fun C _ => Finset.sum_le_sum fun D _ => ?_
  by_cases hp : P C
  · by_cases hq : Q D
    · rw [ite_eq_left hp, ite_eq_left hq, ite_eq_left (And.intro hp hq)]
      exact activeW_mul_le_joint F S x u y v (hpq C D hp hq)
    · simp [hq]
  · simp [hp]

/-- Deleting outside the union of a prescribed pair increases the pair's
weight. The second component sees the same two deletions in either order. -/
theorem joint_le_sdiff (S : Finset V) (x u y v : V) {R C D : Finset V}
    (hR : Disjoint R (C ∪ D)) :
    joint (activeW F) S x u y v C D ≤ joint (activeW F) (S \ R) x u y v C D := by
  obtain ⟨hRC, hRD⟩ := Finset.disjoint_union_right.mp hR
  have hswap : (S \ R) \ C = (S \ C) \ R := by
    ext z
    simp only [Finset.mem_sdiff, and_right_comm]
  unfold joint
  rw [hswap]
  exact mul_le_mul (activeW_le_sdiff F S x u hRC) (activeW_le_sdiff F (S \ C) y v hRD)
    (active_pos F _ _ _ _) (active_pos F _ _ _ _)

/-- Lower factorization for four arms with disjoint inner and outer unions.
Internal overlaps are allowed here, since their joint weights vanish. -/
theorem joint_mul_le_four (S : Finset V) (x y a b u v u' v' : V)
    {C D C' D' : Finset V} (hsep : Disjoint (C ∪ D) (C' ∪ D')) :
    joint (activeW F) S x u y v C D * joint (activeW F) S a u' b v' C' D' ≤
      joint (activeW F) S x u y v C D * joint (activeW F) ((S \ C) \ D) a u' b v' C' D' := by
  have hdel : (S \ C) \ D = S \ (C ∪ D) := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
  rw [hdel]
  exact mul_le_mul_of_nonneg_left (joint_le_sdiff F S a u' b v' hsep)
    (joint_nn (active_pos F) _ _ _ _ _ _ _)

/-- The separation premise of the recombination step, with factor one,
from confinement to two disjoint regions. -/
theorem activeW_separate_pairs (S : Finset V) (x y a b u v u' v' : V)
    {A B : Finset V} (hAB : Disjoint A B) {P Q P' Q' : Event V}
    (hP : ∀ C, P C → C ⊆ A) (hQ : ∀ D, Q D → D ⊆ A)
    (hP' : ∀ C', P' C' → C' ⊆ B) (hQ' : ∀ D', Q' D' → D' ⊆ B) :
    ∀ C D C' D', P C → Q D → P' C' → Q' D' →
      1 * (joint (activeW F) S x u y v C D * joint (activeW F) S a u' b v' C' D') ≤
        joint (activeW F) S x u y v C D * joint (activeW F) ((S \ C) \ D) a u' b v' C' D' := by
  intro C D C' D' hc hd hc' hd'
  rw [one_mul]
  exact joint_mul_le_four F S x y a b u v u' v' (hAB.mono
    (Finset.union_subset (hP C hc) (hQ D hd)) (Finset.union_subset (hP' C' hc') (hQ' D' hd')))

end IsingOrderedGap.AppAB4
