-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_CapacityChain
public import IsingOrderedGap.Proofs.AppB_B10Separated
public import IsingOrderedGap.Proofs.AppB_B10Match
public import IsingOrderedGap.Proofs.AppB_B10Stack
import all IsingOrderedGap.Proofs.AppB_B3Collapsed

/-!
# Appendix B.2 — Offending bands

LowTemp v4, Lemma 3.19. Give each band one inactive choice of weight one.
Expanding the product sums over the active bands and their witnesses together.
Each term uses a single joint exponential moment for the marked component.
-/

@[expose] public section

open scoped Classical
open MeasureTheory IsingOrderedGap.AppAFull

namespace IsingOrderedGap.AppBB10

section Counting

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → Type*} [∀ i, Fintype (T i)]

private lemma sum_exp_choices (c : ∀ i, T i → ℝ)
    (hc : ∀ i, (∑ t, Real.exp (c i t)) ≤ 2) :
    (∑ f : ∀ i, T i, Real.exp (∑ i, c i (f i))) ≤ Real.exp (Fintype.card ι : ℝ) := by
  simp_rw [Real.exp_sum]
  rw [← Fintype.prod_sum (fun i t => Real.exp (c i t))]
  calc
    _ ≤ ∏ _i : ι, Real.exp 1 := by
      refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ =>
        (Real.exp_pos _).le) (fun i _ => (hc i).trans ?_)
      simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul, mul_one]

/-- Each configuration chooses one term per index. The sum over all such choices
costs at most `exp n`, while the marked moment costs `2 * exp (A * n)`. -/
private theorem weighted_witness_tail {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (bad : Ω → Finset ι) (c : ∀ i, T i → ℝ) (X : ∀ i, T i → Ω → ℝ)
    {A B : ℝ} (hn : 1 ≤ Fintype.card ι) (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hw : ∀ d, 0 ≤ w d) (hc : ∀ i, (∑ t, Real.exp (c i t)) ≤ 2)
    (hhit : ∀ d i, ∃ t, (if i ∈ bad d then 8 * (B + 2 + 1 + A + 1) else 0) ≤
      c i t + X i t d)
    (hmom : ∀ f : ∀ i, T i, (∑ d, w d * Real.exp (∑ i, X i (f i) d)) ≤
      Real.exp (Real.log 2 + A * (Fintype.card ι : ℝ))) :
    (∑ d, if Fintype.card ι ≤ 8 * (bad d).card then w d else 0) ≤
      Real.exp (-((B + 2) * (Fintype.card ι : ℝ))) := by
  let n : ℝ := Fintype.card ι
  let R := B + 2 + 1 + A + 1
  have hR : 0 ≤ R := by unfold R; linarith only [hA, hB]
  let term (f : ∀ i, T i) (d : Ω) :=
    Real.exp (∑ i, c i (f i)) * (w d * Real.exp (∑ i, X i (f i) d))
  have hterm (d f) : 0 ≤ term f d :=
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (hw d) (Real.exp_pos _).le)
  apply le_of_mul_le_mul_right _ (Real.exp_pos (R * n))
  calc
    _ ≤ ∑ d, ∑ f, term f d := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun d _ => ?_
      split_ifs with hd
      · choose f hf using hhit d
        refine le_trans ?_ (Finset.single_le_sum (fun g _ => hterm d g) (Finset.mem_univ f))
        unfold term
        rw [mul_left_comm, ← Real.exp_add, ← Finset.sum_add_distrib]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hw d)
        have hcard : n ≤ 8 * ((bad d).card : ℝ) := by unfold n; exact_mod_cast hd
        calc
          _ ≤ R * (8 * ((bad d).card : ℝ)) := mul_le_mul_of_nonneg_left hcard hR
          _ = ∑ i, if i ∈ bad d then 8 * R else 0 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul]
            ring
          _ ≤ _ := Finset.sum_le_sum fun i _ => hf i
      · rw [zero_mul]
        exact Finset.sum_nonneg fun f _ => hterm d f
    _ ≤ (∑ f : ∀ i, T i, Real.exp (∑ i, c i (f i))) * Real.exp (Real.log 2 + A * n) := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_le_sum fun f _ => ?_
      unfold term
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hmom f) (Real.exp_pos _).le
    _ ≤ Real.exp n * Real.exp (Real.log 2 + A * n) :=
      mul_le_mul_of_nonneg_right (sum_exp_choices c hc) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have h₁ : 1 ≤ n := by unfold n; exact_mod_cast hn
      unfold R
      linarith only [Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2), h₁]

end Counting

private lemma twoCopyMean_one {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V) :
    twoCopyMean F.J 0 (fun _ => 1) = 1 := by
  unfold twoCopyMean
  simp only [mul_one, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
  exact div_self (mul_pos (partitionFn_pos F.J 0) (partitionFn_pos F.J 0)).ne'

variable {ι : Type*} [Fintype ι] {T : ι → Type*}

/-- A witness is a local test whose deletion loss reaches its own threshold.
The choice sets may be empty, and the matrices need not be diagonal. -/
noncomputable def offendingBands {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V)
    (choices : ∀ i, Finset (T i)) (mat : ∀ i, T i → V → V → ℝ)
    (H : ∀ i, T i → ℝ) (D : Finset V) : Finset ι :=
  Finset.univ.filter fun i => ∃ t ∈ choices i,
    H i t ≤ ∑ u : V, ∑ v : V, mat i t u v * (F.pair u v - F.pairDeleted D u v)

/-- The marked law of a finite graph. An inactive band keeps its region but has
zero matrix and zero exponent. Thus every assignment uses the original separation
estimate, including when the number of active bands varies. -/
theorem separated_witness_tail [DecidableEq ι] {β : ℝ} {Λ : Finset Site}
    (F : FiniteGraph Λ) (rc : RandomCurrentModel F) (x y : Λ)
    (choices : ∀ i, Finset (T i)) (mat : ∀ i, T i → Λ → Λ → ℝ)
    (H : ∀ i, T i → ℝ) (S : ι → Finset Site) {C_sep L s₀ B : ℝ}
    (hJ : F.J = fun a b => coupling β a.val b.val)
    (hS : ∀ i, S i ⊆ Λ) (hdisj : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hC : 0 ≤ C_sep)
    (hsep : ∀ i, ∀ D : Finset Site, D ⊆ (Finset.univ.erase i).biUnion S →
      ∀ τ, |logOdds (couplingLaw (coupling β) Λ 0 : Measure _) (S i) D τ| ≤ C_sep)
    (hsupp : ∀ i, ∀ t ∈ choices i, ∀ u v, mat i t u v ≠ 0 → u.val ∈ S i ∧ v.val ∈ S i)
    (hband : ∀ i, ∀ t ∈ choices i, twoCopyMean F.J 0 (fun p =>
      Real.exp (s₀ * ∑ u : Λ, ∑ v : Λ, mat i t u v *
        (F.pair u v - 2 * pqP p.1 p.2 u * pqP p.1 p.2 v))) ≤ Real.exp L)
    (hs : 0 ≤ s₀) (hL : 0 ≤ L) (hn : 1 ≤ Fintype.card ι) (hB : 1 ≤ B)
    (hcost : ∀ i, (∑ t ∈ choices i, Real.exp (-s₀ * H i t)) ≤
      Real.exp (-8 * (B + 2 + 1 + 2 * C_sep + L + 1))) :
    (∑ D : Finset Λ, if Fintype.card ι ≤ 8 * (offendingBands F choices mat H D).card
      then rc.compWeight x y D else 0) ≤ Real.exp (-((B + 2) * (Fintype.card ι : ℝ))) := by
  let R := B + 2 + 1 + (2 * C_sep + L) + 1
  let c (i : ι) (t : Option ↥(choices i)) :=
    t.elim 0 (fun a => 8 * R + -s₀ * H i a.val)
  let N (i : ι) (t : Option ↥(choices i)) : Λ → Λ → ℝ :=
    t.elim 0 (fun a => mat i a.val)
  let X (i : ι) (t : Option ↥(choices i)) (D : Finset Λ) :=
    s₀ * ∑ u : Λ, ∑ v : Λ, N i t u v * (F.pair u v - F.pairDeleted D u v)
  refine weighted_witness_tail (rc.compWeight x y) (offendingBands F choices mat H) c X
    (A := 2 * C_sep + L) hn (by positivity) hB (rc.compWeight_nonneg x y) ?_ ?_ ?_
  · intro i
    rw [Fintype.sum_option]
    change Real.exp 0 + (∑ t : choices i, Real.exp (8 * R + -s₀ * H i t.val)) ≤ 2
    rw [Real.exp_zero, Finset.sum_coe_sort (choices i) (fun t => Real.exp (8 * R + -s₀ * H i t))]
    simp_rw [Real.exp_add, ← Finset.mul_sum]
    refine le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hcost i)
      (Real.exp_pos _).le)) ?_
    rw [← Real.exp_add, show 8 * R + -8 * (B + 2 + 1 + 2 * C_sep + L + 1) = 0 by
      unfold R; ring, Real.exp_zero, one_add_one_eq_two]
  · intro D i
    split_ifs with hi
    · obtain ⟨t, ht, htH⟩ := (Finset.mem_filter.mp hi).2
      refine ⟨some ⟨t, ht⟩, ?_⟩
      change 8 * R ≤ 8 * R + -s₀ * H i t + s₀ * ∑ u : Λ, ∑ v : Λ,
        mat i t u v * (F.pair u v - F.pairDeleted D u v)
      rw [add_assoc, neg_mul, ← sub_eq_neg_add]
      exact le_add_of_nonneg_right (sub_nonneg.mpr (mul_le_mul_of_nonneg_left htH hs))
    · exact ⟨none, by simp [c, X, N, Option.elim]⟩
  · intro f
    simp only [X, ← Finset.mul_sum]
    refine separated_exp_bound_family F rc x y (fun i => N i (f i)) S
      hJ hS hdisj hC hsep ?_ ?_
    · intro i
      cases f i with
      | none => simp [N, Option.elim]
      | some t => exact hsupp i t.val t.property
    · intro i
      cases f i with
      | none => simpa [N, Option.elim, twoCopyMean_one] using Real.one_le_exp hL
      | some t => exact hband i t.val t.property

/-! ### Realizing the marked law

The finite edge switching identity holds for all test functions. Its constant
and quadratic tests give the two other identities required by the graph API.
This keeps the box tail independent of any assumption of existence of a model.
-/

section Current

open IsingOrderedGap.AppAB6

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Expand the two copies, using that the single spin at `a` has zero mean.
We will take `f` to be either the constant one or a single spin. -/
private lemma mixed_mean (F : FiniteGraph V) (a : V) (f g : (V → Bool) → ℝ) :
    2 * twoCopyMean F.J 0 (fun p => pqQ p.1 p.2 a * ((f p.1 + f p.2) / 2) *
        (g p.1 - g p.2)) =
      F.cov (fun σ => spin (σ a) * f σ) g +
        F.expect (fun σ => spin (σ a) * g σ) * F.expect f := by
  let x (σ : V → Bool) := spin (σ a)
  let e (u v : (V → Bool) → ℝ) (p : (V → Bool) × (V → Bool)) := u p.1 * v p.2
  have hp (u v) : twoCopyMean F.J 0 (e u v) = F.expect u * F.expect v := by
    unfold twoCopyMean FiniteGraph.expect gibbsMean
    rw [div_mul_div_comm, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine congrArg (· / _) (Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_)
    exact mul_mul_mul_comm _ _ _ _
  have hadd (u v) : twoCopyMean F.J 0 (u + v) =
      twoCopyMean F.J 0 u + twoCopyMean F.J 0 v := by
    simp only [twoCopyMean, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]
  have hsub (u v) : twoCopyMean F.J 0 (u - v) =
      twoCopyMean F.J 0 u - twoCopyMean F.J 0 v := by
    simp only [twoCopyMean, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_div]
  have hx : F.expect x = 0 := spinMean_zero_field F.J a
  have h1 : F.expect 1 = 1 := gibbsMean_const F.J 0 1
  calc
    _ = (1 / 2 : ℝ) * twoCopyMean F.J 0
        (e (x * f * g) 1 + e 1 (x * f * g) - e (x * f) g - e g (x * f) +
          e (x * g) f + e f (x * g) - e x (f * g) - e (f * g) x) := by
      unfold twoCopyMean
      rw [← mul_div_assoc, ← mul_div_assoc, Finset.mul_sum, Finset.mul_sum]
      refine congrArg (· / _) (Finset.sum_congr rfl fun p _ => ?_)
      simp only [Pi.sub_apply, Pi.add_apply, e, Pi.mul_apply, Pi.one_apply, pqQ, x]
      ring
    _ = _ := by
      simp only [hadd, hsub, hp, h1, hx, mul_one, zero_mul, mul_zero, one_mul, sub_zero]
      change _ = F.expect (x * f * g) - F.expect (x * f) * F.expect g +
        F.expect (x * g) * F.expect f
      ring

private lemma mean_marks (F : FiniteGraph V) (x y : V) :
    2 * twoCopyMean F.J 0 (fun p => pqQ p.1 p.2 x * pqQ p.1 p.2 y) = F.pair x y := by
  have h := mixed_mean F x (fun _ => 1) (fun σ => spin (σ y))
  have h1 : F.expect (fun _ => 1) = 1 := gibbsMean_const F.J 0 1
  have hx : F.expect (fun σ => spin (σ x)) = 0 := spinMean_zero_field F.J x
  have heq : F.cov (fun σ => spin (σ x)) (fun σ => spin (σ y)) = F.pair x y := by
    change F.pair x y - F.expect (fun σ => spin (σ x)) * _ = F.pair x y
    rw [hx, zero_mul, sub_zero]
  have ht (p : (V → Bool) × (V → Bool)) :
      pqQ p.1 p.2 x * ((1 + 1) / 2) * (spin (p.1 y) - spin (p.2 y)) =
        2 * (pqQ p.1 p.2 x * pqQ p.1 p.2 y) := by unfold pqQ; ring
  simp only [ht, h1, mul_one, heq] at h
  have hscale (u) : twoCopyMean F.J 0 (fun p => 2 * u p) = 2 * twoCopyMean F.J 0 u := by
    unfold twoCopyMean
    simp only [mul_left_comm _ (2 : ℝ), ← Finset.mul_sum, ← mul_div_assoc]
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
  rw [← hscale, two_mul (F.pair x y)]
  exact h

private lemma mean_cov (F : FiniteGraph V) (a a' b b' : V) :
    F.cov (fun σ => spin (σ a) * spin (σ a')) (fun σ => spin (σ b) * spin (σ b')) =
      2 * twoCopyMean F.J 0 (fun p => pqQ p.1 p.2 a * pqQ p.1 p.2 b *
        (2 * pqP p.1 p.2 a' * pqP p.1 p.2 b')) +
      2 * twoCopyMean F.J 0 (fun p => pqQ p.1 p.2 a * pqQ p.1 p.2 b' *
        (2 * pqP p.1 p.2 a' * pqP p.1 p.2 b)) := by
  have h := mixed_mean F a (fun σ => spin (σ a')) (fun σ => spin (σ b) * spin (σ b'))
  have ha' : F.expect (fun σ => spin (σ a')) = 0 := spinMean_zero_field F.J a'
  rw [ha', mul_zero, add_zero] at h
  rw [← h, ← mul_add]
  unfold twoCopyMean
  rw [← add_div, ← Finset.sum_add_distrib]
  refine congrArg (fun r => 2 * (r / _)) (Finset.sum_congr rfl fun p _ => ?_)
  unfold pqQ pqP
  ring

/-- The canonical edge weights realize the marked component law. -/
theorem exists_randomCurrentModel (F : FiniteGraph V) : Nonempty (RandomCurrentModel F) := by
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have switch (x y : V) (f : (V → ℝ) → ℝ) :
      2 * twoCopyMean F.J 0 (fun p => pqQ p.1 p.2 x * pqQ p.1 p.2 y * f (pqP p.1 p.2)) =
        ∑ D : Finset V, compWeightEdge F x y D *
          twoCopyMean (F.deleteVertices D).J 0 (fun p => f (pqPDeleted D p.1 p.2)) :=
    compWeightEdge_switching_two_copy F x y f
  have quad (x y u v : V) :
      (∑ D : Finset V, compWeightEdge F x y D * F.pairDeleted D u v) =
        2 * twoCopyMean F.J 0 (fun p => pqQ p.1 p.2 x * pqQ p.1 p.2 y *
          (2 * pqP p.1 p.2 u * pqP p.1 p.2 v)) := by
    simp_rw [← twoCopyMean_deleted_quad_eq]
    exact (switch x y (fun z => 2 * z u * z v)).symm
  refine ⟨compWeightEdge F, ?_, ?_, ?_, fun x y f _ _ => switch x y f⟩
  · intro x y D
    rw [compWeightEdge_eq_Ψ_pair]
    split_ifs
    · exact div_nonneg (mul_nonneg (Ψ_pair_nonneg F x y D) (sq_nonneg _)) (sq_nonneg _)
    · exact le_rfl
  · intro x y
    simpa only [twoCopyMean_one, mul_one, mean_marks] using (switch x y (fun _ => 1)).symm
  · intro a a' b b'
    rw [quad, quad]
    exact mean_cov F a a' b b'

end Current

namespace Stack

variable {M k K : ℕ} (s : Stack M k K)
    (choices : ∀ i, Finset (T i)) (mat : ∀ i, T i → cube M → cube M → ℝ)
    (H : ∀ i, T i → ℝ)

/-- Offending bands for a component given in lattice coordinates. -/
noncomputable def offending (C : Finset Site) : Finset ι :=
  offendingBands s.F choices mat H (C.subtype (· ∈ cube M))

theorem mem_offending (C : Finset Site) (i : ι) :
    i ∈ s.offending choices mat H C ↔ ∃ t ∈ choices i,
      H i t ≤ ∑ u : cube M, ∑ v : cube M, mat i t u v *
        (s.F.pair u v - s.F.pairDeleted (C.subtype (· ∈ cube M)) u v) := by
  simp only [offending, offendingBands, Finset.mem_filter, Finset.mem_univ, true_and]

/-- LowTemp v4, Lemma 3.19, the exceptional mass for the potential estimate.
The separation hypothesis uses the actual coupling of the stack graph. -/
theorem offending_tail [DecidableEq ι] (S : ι → Finset Site) {C_sep L s₀ B : ℝ}
    (hS : ∀ i, S i ⊆ cube M) (hdisj : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hC : 0 ≤ C_sep)
    (hsep : ∀ i, ∀ D : Finset Site, D ⊆ (Finset.univ.erase i).biUnion S →
      ∀ τ, |logOdds (couplingLaw (coupling (max s.β 0)) (cube M) 0 : Measure _)
        (S i) D τ| ≤ C_sep)
    (hsupp : ∀ i, ∀ t ∈ choices i, ∀ u v, mat i t u v ≠ 0 → u.val ∈ S i ∧ v.val ∈ S i)
    (hband : ∀ i, ∀ t ∈ choices i, twoCopyMean s.F.J 0 (fun p =>
      Real.exp (s₀ * ∑ u : cube M, ∑ v : cube M, mat i t u v *
        (s.F.pair u v - 2 * pqP p.1 p.2 u * pqP p.1 p.2 v))) ≤ Real.exp L)
    (hs : 0 ≤ s₀) (hL : 0 ≤ L) (hn : 1 ≤ Fintype.card ι) (hB : 1 ≤ B)
    (hcost : ∀ i, (∑ t ∈ choices i, Real.exp (-s₀ * H i t)) ≤
      Real.exp (-8 * (B + 2 + 1 + 2 * C_sep + L + 1))) :
    (∑ C ∈ (cube M).powerset,
      if Fintype.card ι ≤ 8 * (s.offending choices mat H C).card then s.W C else 0) ≤
      Real.exp (-((B + 2) * (Fintype.card ι : ℝ))) := by
  obtain ⟨rc⟩ := exists_randomCurrentModel s.F
  have hJ : s.F.J = fun a b => coupling (max s.β 0) a.val b.val := by
    funext a b
    exact AppBB3Collapsed.boxSubFiniteGraph_const_eq M _ (le_max_right _ _) a b
  have heq := sum_compWeight_subtype M s.β s.h0 s.hx rc (fun D w =>
    if Fintype.card ι ≤ 8 * (offendingBands s.F choices mat H D).card then w else 0)
  exact heq.symm.trans_le (separated_witness_tail s.F rc ⟨0, s.h0⟩ ⟨s.x, s.hx⟩
    choices mat H S hJ hS hdisj hC hsep hsupp hband hs hL hn hB hcost)

end Stack

end IsingOrderedGap.AppBB10
