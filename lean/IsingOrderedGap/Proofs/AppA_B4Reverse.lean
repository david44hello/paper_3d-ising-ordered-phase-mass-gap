-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppBB10

/-! Reverse erasure in the joining argument (Hot, proof of Proposition 7.4).
Expose two marked components before the vacuum components meeting Y.
The terminal test sees both marked components restored. -/

variable {V : Type} [Fintype V] [DecidableEq V]
    {W : Law V} {Ψ : V → V → Finset V → ℝ} {Z : Finset V → ℝ}

/-- Erase the vacuum components meeting Y, skipping sites already erased. -/
noncomputable def fixedSweep (W : Law V) (Y : Finset V) (f : Finset V → ℝ)
    (S : Finset V) : ℝ :=
  sweep W (Y.toList.map (fun g => (g, 0))) f S

/-- Test whether all of X survives the erasure at Y. -/
noncomputable def intact (W : Law V) (S X Y : Finset V) : ℝ :=
  fixedSweep W Y (fun T => if X ⊆ T then 1 else 0) S

theorem fixedSweep_sum {ι : Type} [Fintype ι] (W : Law V) (Y : Finset V)
    (f : ι → Finset V → ℝ) (S : Finset V) :
    fixedSweep W Y (fun T => ∑ i, f i T) S = ∑ i, fixedSweep W Y (f i) S := by
  simpa only [fixedSweep, historySweep_one_eq_sweep] using
    historySweep_sum W id (fun _ _ _ => 1) (Y.toList.map (fun g => (g, 0))) f S

theorem fixedSweep_const_mul (W : Law V) (Y : Finset V) (c : ℝ)
    (f : Finset V → ℝ) (S : Finset V) :
    fixedSweep W Y (fun T => c * f T) S = c * fixedSweep W Y f S := by
  unfold fixedSweep
  induction Y.toList generalizing S with
  | nil => rfl
  | cons g l ih =>
    rw [List.map_cons, sweep_cons, funext ih, step_const_mul, sweep_cons]

private theorem fixedSweep_zero (W : Law V) (Y S : Finset V) :
    fixedSweep W Y (fun _ => 0) S = 0 := by
  simpa only [zero_mul] using fixedSweep_const_mul W Y 0 (fun _ => 1) S

/-- A terminal observable only needs to be specified on subsets of S. -/
theorem fixedSweep_congr (W : Law V) (Y S : Finset V) {f k : Finset V → ℝ}
    (h : ∀ T, T ⊆ S → f T = k T) : fixedSweep W Y f S = fixedSweep W Y k S := by
  unfold fixedSweep
  induction Y.toList generalizing S with
  | nil => exact h S (Finset.Subset.refl _)
  | cons g l ih =>
    have hr (R : Finset V) := ih (S := S \ R) fun T ht => h T (ht.trans Finset.sdiff_subset)
    simp only [List.map_cons, sweep_cons, step, hr, ih S h]

theorem fixedSweep_mono (hw : Positive W) (Y S : Finset V) {f k : Finset V → ℝ}
    (h : ∀ T, T ⊆ S → f T ≤ k T) : fixedSweep W Y f S ≤ fixedSweep W Y k S := by
  unfold fixedSweep
  induction Y.toList generalizing S with
  | nil => exact h S (Finset.Subset.refl _)
  | cons g l ih =>
    simp only [List.map_cons, sweep_cons, step, zero_mul, zero_add, sub_zero, one_mul]
    split
    · exact Finset.sum_le_sum fun R _ => mul_le_mul_of_nonneg_left
        (ih (S := S \ R) fun T ht => h T (ht.trans Finset.sdiff_subset)) (hw S g g R)
    · exact ih S h

omit [Fintype V] in
private theorem noRing_avoid (Y C : Finset V) :
    noRing (Y.toList.map (fun g => (g, 0))) C = if avoid Y C then 1 else 0 := by
  rw [noRing_fixed]
  have h : (∃ g ∈ Y.toList, g ∈ C) ↔ ¬ avoid Y C := by
    simp [avoid, Finset.disjoint_right]
  simp only [h, ite_not]

/-- At each flag the marked component survives exactly when it misses that site. -/
private theorem sweep_weight (cut : VacantCut W Ψ Z) (hn : Normalized W)
    (l : List V) (x a : V) (C S : Finset V) :
    sweep W (l.map (fun g => (g, 0))) (fun T => W T x a C) S =
      W S x a C * noRing (l.map (fun g => (g, 0))) C := by
  induction l generalizing S with
  | nil => simp [sweep, noRing]
  | cons g l ih =>
    let q := noRing (l.map (fun g => (g, 0))) C
    have hq (U : Finset V) : step W g 0 (fun _ => q) U = q :=
      sweep_const hn [(g, 0)] q U
    rw [List.map_cons, sweep_cons, funext ih, step_commute cut g 0 x a C (fun _ => q),
      hq, noRing_cons, mul_assoc]

/-- The swept unrestricted arm is the arm restricted to miss Y. -/
theorem fixedSweep_arm (cut : VacantCut W Ψ Z) (hn : Normalized W)
    (S Y : Finset V) (x a : V) :
    fixedSweep W Y (fun T => arm W T x a (all V)) S = arm W S x a (avoid Y) := by
  simp only [arm_all]
  rw [fixedSweep_sum W Y (fun C T => W T x a C)]
  simp only [fixedSweep, sweep_weight cut hn, noRing_avoid, mul_ite, mul_one, mul_zero, arm]

private theorem fixedSweep_commute (cut : VacantCut W Ψ Z) (S Y : Finset V)
    (x u : V) (C : Finset V) (hC : Disjoint C Y) (f : Finset V → ℝ) :
    fixedSweep W Y (fun T => W T x u C * f T) S =
      W S x u C * fixedSweep W Y (fun T => f (T ∪ C)) (S \ C) := by
  unfold fixedSweep
  rw [sweep_commute cut, noRing_avoid, ite_eq_left (show avoid Y C from hC), mul_one]

/-- Expose C and D in order. After commuting C, the second weight sees the
surviving set with C removed, while the terminal test still sees C. -/
theorem fixedSweep_joint (cut : VacantCut W Ψ Z) (S Y : Finset V)
    (x u a v : V) (C D : Finset V) (hC : Disjoint C Y) (hD : Disjoint D Y)
    (f : Finset V → ℝ) :
    fixedSweep W Y (fun T => joint W T x u a v C D * f T) S =
      joint W S x u a v C D *
        fixedSweep W Y (fun T => f (T ∪ (C ∪ D))) ((S \ C) \ D) := by
  have hrest :
      fixedSweep W Y (fun T => W ((T ∪ C) \ C) a v D * f (T ∪ C)) (S \ C) =
        fixedSweep W Y (fun T => W T a v D * f (T ∪ C)) (S \ C) := by
    refine fixedSweep_congr W Y _ fun T hT => ?_
    have he : (T ∪ C) \ C = T := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun h => h.1.resolve_right h.2,
        fun hz => ⟨Or.inl hz, (Finset.mem_sdiff.mp (hT hz)).2⟩⟩
    rw [he]
  simp only [joint, mul_assoc]
  rw [fixedSweep_commute cut S Y x u C hC (fun T => W (T \ C) a v D * f T), hrest,
    fixedSweep_commute cut (S \ C) Y a v D hD (fun T => f (T ∪ C))]
  simp only [Finset.union_assoc, Finset.union_comm D C]

/-- Sum the reverse identity over the two simultaneous restrictions. -/
theorem fixedSweep_two (cut : VacantCut W Ψ Z) (S Y : Finset V)
    (x u a v : V) (P Q : Event V) (hP : ∀ C, P C → Disjoint C Y)
    (hQ : ∀ D, Q D → Disjoint D Y) (f : Finset V → ℝ) :
    fixedSweep W Y (fun T => two W T x u a v P Q * f T) S =
      ∑ C, ∑ D, if P C ∧ Q D then
        joint W S x u a v C D *
          fixedSweep W Y (fun T => f (T ∪ (C ∪ D))) ((S \ C) \ D)
      else 0 := by
  unfold two
  simp only [Finset.sum_mul]
  rw [fixedSweep_sum W Y (fun C T => ∑ D,
    (if P C ∧ Q D then joint W T x u a v C D else 0) * f T)]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [fixedSweep_sum W Y (fun D T =>
    (if P C ∧ Q D then joint W T x u a v C D else 0) * f T)]
  refine Finset.sum_congr rfl fun D _ => ?_
  by_cases h : P C ∧ Q D
  · simp only [h]
    exact fixedSweep_joint cut S Y x u a v C D (hP C h.1) (hQ D h.2) f
  · simp only [h, ite_false, zero_mul, fixedSweep_zero]

/-- On the complementary graph, only the part of X outside the two
restored components still needs to survive. -/
theorem reverse_erasure (cut : VacantCut W Ψ Z) (S X Y : Finset V)
    (x u a v : V) (P Q : Event V) (hP : ∀ C, P C → Disjoint C Y)
    (hQ : ∀ D, Q D → Disjoint D Y) :
    fixedSweep W Y (fun T => if X ⊆ T then two W T x u a v P Q else 0) S =
      ∑ C, ∑ D, if P C ∧ Q D then
        joint W S x u a v C D * intact W ((S \ C) \ D) (X \ (C ∪ D)) Y
      else 0 := by
  have restore (T R : Finset V) : X ⊆ T ∪ R ↔ X \ R ⊆ T := by
    constructor
    · intro h z hz
      obtain ⟨hx, hr⟩ := Finset.mem_sdiff.mp hz
      exact (Finset.mem_union.mp (h hx)).resolve_right hr
    · intro h z hz
      by_cases hr : z ∈ R
      · exact Finset.mem_union_right _ hr
      · exact Finset.mem_union_left _ (h (Finset.mem_sdiff.mpr ⟨hz, hr⟩))
  simpa only [mul_ite, mul_one, mul_zero, restore, intact] using
    fixedSweep_two cut S Y x u a v P Q hP hQ (fun T => if X ⊆ T then 1 else 0)

/-- Half of the restricted two-component weight is retained. Only
nonzero joint weights require a survival estimate. -/
theorem reverse_half (cut : VacantCut W Ψ Z) (hw : Positive W) (S X Y : Finset V)
    (x u a v : V) (P Q : Event V) (hP : ∀ C, P C → Disjoint C Y)
    (hQ : ∀ D, Q D → Disjoint D Y)
    (hkeep : ∀ C D, P C → Q D → joint W S x u a v C D ≠ 0 →
      1 / 2 ≤ intact W ((S \ C) \ D) (X \ (C ∪ D)) Y) :
    1 / 2 * two W S x u a v P Q ≤
      fixedSweep W Y (fun T => if X ⊆ T then two W T x u a v P Q else 0) S := by
  rw [reverse_erasure cut S X Y x u a v P Q hP hQ]
  simp only [two, Finset.mul_sum]
  refine Finset.sum_le_sum fun C _ => Finset.sum_le_sum fun D _ => ?_
  by_cases h : P C ∧ Q D
  · rw [ite_eq_left h, ite_eq_left h, mul_comm]
    by_cases hj : joint W S x u a v C D = 0
    · simp only [hj, zero_mul, le_refl]
    exact mul_le_mul_of_nonneg_left
      (hkeep C D h.1 h.2 hj)
      (joint_nn hw S x u a v C D)
  · simp only [h, ite_false, mul_zero, le_refl]

/-- Apply the bridge bound on each surviving graph containing X, then
reverse the erasure of the components meeting Y (Hot, lines 2715–2734). -/
theorem reverse_bridge (cut : VacantCut W Ψ Z) (hw : Positive W) (hn : Normalized W)
    (S X Y : Finset V) (x a u v : V) (P Q : Event V) (c : ℝ) (hc : 0 ≤ c)
    (hP : ∀ C, P C → Disjoint C Y) (hQ : ∀ D, Q D → Disjoint D Y)
    (hkeep : ∀ C D, P C → Q D → joint W S x u a v C D ≠ 0 →
      1 / 2 ≤ intact W ((S \ C) \ D) (X \ (C ∪ D)) Y)
    (hbridge : ∀ T, T ⊆ S → X ⊆ T → c * two W T x u a v P Q ≤ arm W T x a (all V)) :
    (c / 2) * two W S x u a v P Q ≤ arm W S x a (avoid Y) := by
  calc
    _ = c * (1 / 2 * two W S x u a v P Q) := by ring
    _ ≤ c * fixedSweep W Y (fun T => if X ⊆ T then two W T x u a v P Q else 0) S :=
      mul_le_mul_of_nonneg_left (reverse_half cut hw S X Y x u a v P Q hP hQ hkeep) hc
    _ = fixedSweep W Y (fun T => c * (if X ⊆ T then two W T x u a v P Q else 0)) S :=
      (fixedSweep_const_mul W Y c _ S).symm
    _ ≤ fixedSweep W Y (fun T => arm W T x a (all V)) S := by
      refine fixedSweep_mono hw Y S fun T ht => ?_
      by_cases hx : X ⊆ T
      · rw [ite_eq_left hx]
        exact hbridge T ht hx
      · rw [ite_eq_right hx, mul_zero]
        exact arm_nn hw T x a (all V)
    _ = _ := fixedSweep_arm cut hn S Y x a

end IsingOrderedGap.AppAB4
