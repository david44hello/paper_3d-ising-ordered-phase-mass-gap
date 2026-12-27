-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppBB10

/-! Pointwise joining (Hot, lines 2689–2744). An exposure evaluates the
remaining arms on the graph left after deleting the exposed component. -/

variable {V : Type} [Fintype V] [DecidableEq V]
    {W : Law V} {Ψ : V → V → Finset V → ℝ} {Z : Finset V → ℝ}

noncomputable section

def exposeArm (W : Law V) (x u : V) (P : Event V) (f : Finset V → ℝ) (S : Finset V) : ℝ :=
  ∑ C, if P C then W S x u C * f (S \ C) else 0

def exposePair (W : Law V) (x u y v : V) (P Q : Event V) (f : Finset V → ℝ)
    (S : Finset V) : ℝ :=
  exposeArm W x u P (exposeArm W y v Q f) S

lemma exposePair_expand (W : Law V) (S : Finset V) (x u y v : V) (P Q : Event V)
    (f : Finset V → ℝ) :
    exposePair W x u y v P Q f S =
      ∑ C, ∑ D, if P C ∧ Q D then joint W S x u y v C D * f ((S \ C) \ D) else 0 := by
  unfold exposePair exposeArm
  refine Finset.sum_congr rfl fun C _ => ?_
  by_cases hp : P C
  · simp only [hp, true_and, ite_true, Finset.mul_sum, mul_ite, mul_zero, joint, mul_assoc]
  · simp only [hp, false_and, ite_false, Finset.sum_const_zero]

lemma arm_eq_exposeArm (W : Law V) (x u : V) (P : Event V) :
    (fun S => arm W S x u P) = exposeArm W x u P (fun _ => 1) := by
  funext S
  simp only [exposeArm, arm, mul_one]

lemma two_eq_exposeArm (W : Law V) (x u y v : V) (P Q : Event V) :
    (fun S => two W S x u y v P Q) =
      exposeArm W x u P (exposeArm W y v Q (fun _ => 1)) := by
  funext S
  rw [two_expand]
  simp only [exposeArm, arm, mul_one]

/-- Swap adjacent exposures with any observable of the remaining graph. -/
lemma exposeArm_comm (cut : VacantCut W Ψ Z) (x u y v : V) (P Q : Event V)
    (f : Finset V → ℝ) :
    exposeArm W x u P (exposeArm W y v Q f) =
      exposeArm W y v Q (exposeArm W x u P f) := by
  funext S
  change exposePair W x u y v P Q f S = exposePair W y v x u Q P f S
  rw [exposePair_expand, exposePair_expand, Finset.sum_comm]
  refine Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun C _ => ?_
  have hdel : (S \ C) \ D = (S \ D) \ C := by
    ext z
    simp only [Finset.mem_sdiff, and_right_comm]
  by_cases hp : P C <;> simp [hp, joint, cut.swap S x u y v C D, hdel]

/-- Expose the two second-tip components before the restricted first arm. -/
lemma exposeArm_two (cut : VacantCut W Ψ Z) (S : Finset V) (x a y v b v' : V)
    (R Q Q' : Event V) :
    exposeArm W x a R (fun T => two W T y v b v' Q Q') S =
      exposePair W y v b v' Q Q' (fun T => arm W T x a R) S := by
  unfold exposePair
  rw [two_eq_exposeArm, arm_eq_exposeArm, exposeArm_comm cut x a y v,
    exposeArm_comm cut x a b v']

/-- Reorder the four components from inner/outer pairs to second/first tips. -/
lemma exposePair_two (cut : VacantCut W Ψ Z) (S : Finset V) (x y a b u v u' v' : V)
    (P Q P' Q' : Event V) :
    exposePair W x u y v P Q (fun T => two W T a u' b v' P' Q') S =
      exposePair W y v b v' Q Q' (fun T => two W T x u a u' P P') S := by
  unfold exposePair
  rw [two_eq_exposeArm, two_eq_exposeArm, exposeArm_comm cut x u y v,
    exposeArm_comm cut a u' b v', exposeArm_comm cut x u b v']

/-- Sum the separation inequality over the two independently restricted pairs. -/
lemma separate_pairs (S : Finset V) (x y a b u v u' v' : V) (P Q P' Q' : Event V)
    (e : ℝ)
    (hsep : ∀ C D C' D', P C → Q D → P' C' → Q' D' →
      e * (joint W S x u y v C D * joint W S a u' b v' C' D') ≤
        joint W S x u y v C D * joint W ((S \ C) \ D) a u' b v' C' D') :
    e * (two W S x u y v P Q * two W S a u' b v' P' Q') ≤
      exposePair W x u y v P Q (fun T => two W T a u' b v' P' Q') S := by
  rw [exposePair_expand, two, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun C _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun D _ => ?_
  by_cases h : P C ∧ Q D
  · rw [ite_eq_left h, ite_eq_left h]
    simp only [two, Finset.mul_sum]
    refine Finset.sum_le_sum fun C' _ => Finset.sum_le_sum fun D' _ => ?_
    by_cases h' : P' C' ∧ Q' D'
    · rw [ite_eq_left h', ite_eq_left h']
      exact hsep C D C' D' h.1 h.2 h'.1 h'.2
    · simp only [ite_eq_right h', mul_zero, le_refl]
  · simp only [ite_eq_right h, zero_mul, mul_zero, le_refl]

/-- Integrate a comparison on the support of the exposed pair. -/
lemma exposePair_mul_le (hw : Positive W) (S : Finset V) (y v b v' : V) (Q Q' : Event V)
    (f g : Finset V → ℝ) (c : ℝ)
    (h : ∀ D D', Q D → Q' D' → joint W S y v b v' D D' ≠ 0 →
      c * f ((S \ D) \ D') ≤ g ((S \ D) \ D')) :
    c * exposePair W y v b v' Q Q' f S ≤ exposePair W y v b v' Q Q' g S := by
  simp only [exposePair_expand, Finset.mul_sum]
  refine Finset.sum_le_sum fun D _ => Finset.sum_le_sum fun D' _ => ?_
  by_cases hq : Q D ∧ Q' D'
  · rw [ite_eq_left hq, ite_eq_left hq, mul_left_comm]
    by_cases hj : joint W S y v b v' D D' = 0
    · simp only [hj, zero_mul, le_refl]
    exact mul_le_mul_of_nonneg_left (h D D' hq.1 hq.2 hj) (joint_nn hw _ _ _ _ _ _ _)
  · simp only [ite_eq_right hq, mul_zero, le_refl]

/-- Use the second bridge on the support of the restricted arm, then include
the nonnegative terms outside its event. -/
lemma exposeArm_mul_le_two (hw : Positive W) (S : Finset V) (x a y b : V) (R : Event V)
    (f : Finset V → ℝ) (d : ℝ)
    (h : ∀ C, R C → W S x a C ≠ 0 → d * f (S \ C) ≤ arm W (S \ C) y b (all V)) :
    d * exposeArm W x a R f S ≤ two W S x a y b (all V) (all V) := by
  rw [two_expand, exposeArm, Finset.mul_sum]
  refine Finset.sum_le_sum fun C _ => ?_
  rw [ite_eq_left (show all V C from trivial)]
  by_cases hr : R C
  · rw [ite_eq_left hr, mul_left_comm]
    by_cases hz : W S x a C = 0
    · simp only [hz, zero_mul, le_refl]
    exact mul_le_mul_of_nonneg_left (h C hr hz) (hw _ _ _ _)
  · rw [ite_eq_right hr, mul_zero]
    exact mul_nonneg (hw _ _ _ _) (arm_nn hw _ _ _ _)

/-- Pointwise recombination after reversing the first bridge. -/
theorem recombine (cut : VacantCut W Ψ Z) (hw : Positive W) (S : Finset V)
    (x y a b u v u' v' : V) (P Q P' Q' R : Event V) (c d e : ℝ)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (_he : 0 ≤ e)
    (h₂ : ∀ C, R C → W S x a C ≠ 0 →
      d * two W (S \ C) y v b v' Q Q' ≤ arm W (S \ C) y b (all V))
    (h₁ : ∀ D D', Q D → Q' D' → joint W S y v b v' D D' ≠ 0 →
      c * two W ((S \ D) \ D') x u a u' P P' ≤ arm W ((S \ D) \ D') x a R)
    (hsep : ∀ C D C' D', P C → Q D → P' C' → Q' D' →
      e * (joint W S x u y v C D * joint W S a u' b v' C' D') ≤
        joint W S x u y v C D * joint W ((S \ C) \ D) a u' b v' C' D') :
    c * d * e * (two W S x u y v P Q * two W S a u' b v' P' Q') ≤
      two W S x a y b (all V) (all V) := by
  have hs := separate_pairs S x y a b u v u' v' P Q P' Q' e hsep
  rw [exposePair_two cut] at hs
  have hfirst := exposePair_mul_le hw S y v b v' Q Q'
    (fun T => two W T x u a u' P P') (fun T => arm W T x a R) c h₁
  have hsecond := exposeArm_mul_le_two hw S x a y b R (fun T => two W T y v b v' Q Q') d h₂
  rw [exposeArm_two cut] at hsecond
  rw [mul_assoc (c * d), mul_comm c d, mul_assoc d]
  exact (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hs hc).trans hfirst) hd).trans hsecond

end

end IsingOrderedGap.AppAB4
