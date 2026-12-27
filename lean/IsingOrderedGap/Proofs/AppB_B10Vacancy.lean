-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_CapacityChain

/-!
# Vacuum clocks and reverse exposure (LowTemp 166 v4, Lemma 3.15)

The active set is the set of surviving vertices. A ring at an active site
removes its whole vacuum component. The vacant-cut identity allows the marked
component to be exposed first. Only clocks on that component must stay silent.
-/

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppBB10

variable {V : Type} [DecidableEq V]
    {W : Finset V → V → V → Finset V → ℝ}
    {Ψ : V → V → Finset V → ℝ} {Z : Finset V → ℝ}

/-- The internal weight is independent of the ambient active set. -/
structure VacantCut (W : Finset V → V → V → Finset V → ℝ)
    (Ψ : V → V → Finset V → ℝ) (Z : Finset V → ℝ) : Prop where
  Z_pos (S : Finset V) : 0 < Z S
  weight (S : Finset V) (x y : V) (C : Finset V) :
    W S x y C = if x ∈ C ∧ y ∈ C ∧ C ⊆ S then
      Ψ x y C * Z (S \ C) ^ 2 / Z S ^ 2 else 0

theorem VacantCut.support (cut : VacantCut W Ψ Z) {S C : Finset V} {x y : V}
    (hw : W S x y C ≠ 0) : x ∈ C ∧ y ∈ C ∧ C ⊆ S := by
  by_contra h
  exact hw ((cut.weight S x y C).trans (ite_eq_right h))

private theorem swap_support {S R C : Finset V} {a b x y : V}
    (hR : a ∈ R ∧ b ∈ R ∧ R ⊆ S) (hC : x ∈ C ∧ y ∈ C ∧ C ⊆ S \ R) :
    (x ∈ C ∧ y ∈ C ∧ C ⊆ S) ∧ (a ∈ R ∧ b ∈ R ∧ R ⊆ S \ C) := by
  refine ⟨⟨hC.1, hC.2.1, hC.2.2.trans Finset.sdiff_subset⟩, hR.1, hR.2.1, ?_⟩
  exact fun _ hv => Finset.mem_sdiff.mpr
    ⟨hR.2.2 hv, fun hc => (Finset.mem_sdiff.mp (hC.2.2 hc)).2 hv⟩

private theorem erase_comm (S R C : Finset V) : (S \ R) \ C = (S \ C) \ R := by
  ext v
  simp only [Finset.mem_sdiff, and_right_comm]

/-- Exposing either component first gives the same joint weight. Overlapping
components and all failures of support give zero in both orders. -/
theorem VacantCut.swap (cut : VacantCut W Ψ Z) (S : Finset V) (a b x y : V)
    (R C : Finset V) :
    W S a b R * W (S \ R) x y C = W S x y C * W (S \ C) a b R := by
  by_cases h : (a ∈ R ∧ b ∈ R ∧ R ⊆ S) ∧ (x ∈ C ∧ y ∈ C ∧ C ⊆ S \ R)
  · obtain ⟨hc, hr⟩ := swap_support h.1 h.2
    simp only [cut.weight, ite_eq_left h.1, ite_eq_left h.2, ite_eq_left hc, ite_eq_left hr,
      erase_comm S R C]
    have hZ := cut.Z_pos S
    have hR := cut.Z_pos (S \ R)
    have hC := cut.Z_pos (S \ C)
    field_simp
  · have hl : W S a b R * W (S \ R) x y C = 0 := by
      by_contra hn
      exact h ⟨cut.support (left_ne_zero_of_mul hn), cut.support (right_ne_zero_of_mul hn)⟩
    rw [hl]
    symm
    by_contra hn
    exact h (swap_support (cut.support (left_ne_zero_of_mul hn))
      (cut.support (right_ne_zero_of_mul hn)))

private theorem VacantCut.restore (cut : VacantCut W Ψ Z) (x y : V)
    (C : Finset V) (f : Finset V → ℝ) (S : Finset V) :
    W S x y C * f ((S \ C) ∪ C) = W S x y C * f S := by
  by_cases hw : W S x y C = 0
  · simp only [hw, zero_mul]
  rw [Finset.sdiff_union_of_subset (cut.support hw).2.2]

variable [Fintype V]

/-- A single flag with no-ring probability p. An inactive site does nothing. -/
noncomputable def step (W : Finset V → V → V → Finset V → ℝ) (g : V) (p : ℝ)
    (f : Finset V → ℝ) (S : Finset V) : ℝ :=
  if g ∈ S then p * f S + (1 - p) * ∑ R, W S g g R * f (S \ R) else f S

/-- One step, with a terminal observable of the complement of the marked cluster. -/
theorem step_commute_sdiff (cut : VacantCut W Ψ Z) (g : V) (p : ℝ) (x y : V)
    (C : Finset V) (f : Finset V → ℝ) (S : Finset V) :
    step W g p (fun T => W T x y C * f (T \ C)) S =
      W S x y C * (if g ∈ C then p else 1) * step W g p f (S \ C) := by
  have hsum : (∑ R, W S g g R * (W (S \ R) x y C * f ((S \ R) \ C))) =
      W S x y C * ∑ R, W (S \ C) g g R * f ((S \ C) \ R) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [← mul_assoc, cut.swap, mul_assoc, erase_comm S R C]
  unfold step
  rw [hsum]
  by_cases hw : W S x y C = 0
  · simp [hw]
  by_cases hg : g ∈ C
  · have hs := (cut.support hw).2.2 hg
    have hz (R : Finset V) : W (S \ C) g g R = 0 := by
      by_contra hn
      have hr := cut.support hn
      exact (Finset.mem_sdiff.mp (hr.2.2 hr.1)).2 hg
    simp [hg, hs, hz, mul_comm, mul_assoc]
  · by_cases hs : g ∈ S <;> simp [hg, hs]
    ring

/-- Move a fixed marked component through one flag and restore it when
evaluating the terminal observable on the surviving graph. -/
theorem step_commute (cut : VacantCut W Ψ Z) (g : V) (p : ℝ) (x y : V)
    (C : Finset V) (f : Finset V → ℝ) (S : Finset V) :
    step W g p (fun T => W T x y C * f T) S =
      W S x y C * (if g ∈ C then p else 1) *
        step W g p (fun T => f (T ∪ C)) (S \ C) := by
  simpa only [cut.restore x y C f] using
    step_commute_sdiff cut g p x y C (fun T => f (T ∪ C)) S

theorem step_const_mul (W : Finset V → V → V → Finset V → ℝ)
    (g : V) (p c : ℝ) (f : Finset V → ℝ) (S : Finset V) :
    step W g p (fun T => c * f T) S = c * step W g p f S := by
  have hsum : (∑ R, W S g g R * (c * f (S \ R))) =
      c * ∑ R, W S g g R * f (S \ R) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [step, hsum]
  split
  · ring
  · rfl

theorem step_sum {ι : Type} (W : Finset V → V → V → Finset V → ℝ)
    (g : V) (p : ℝ) (s : Finset ι) (f : ι → Finset V → ℝ) (S : Finset V) :
    step W g p (fun T => ∑ i ∈ s, f i T) S = ∑ i ∈ s, step W g p (f i) S := by
  by_cases hg : g ∈ S
  · simp only [step, ite_eq_left hg, Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_comm
  · simp only [step, ite_eq_right hg]

/-- The only normalization needed is for the two vacuum currents at an active site. -/
theorem step_one (hnorm : ∀ S g, g ∈ S → ∑ R, W S g g R = 1)
    (g : V) (p : ℝ) (S : Finset V) : step W g p (fun _ => 1) S = 1 := by
  by_cases hg : g ∈ S
  · simp only [step, ite_eq_left hg, mul_one, hnorm S g hg]
    ring
  · simp only [step, ite_eq_right hg]

omit [Fintype V] in
/-- Nonnegativity of a cluster weight follows from that of its internal weight. -/
theorem VacantCut.nonneg (cut : VacantCut W Ψ Z) (S : Finset V) {x y : V}
    {C : Finset V} (hΨ : 0 ≤ Ψ x y C) : 0 ≤ W S x y C := by
  rw [cut.weight]
  split
  · exact div_nonneg (mul_nonneg hΨ (sq_nonneg _)) (sq_nonneg _)
  · exact le_rfl

/-- For probabilities only the diagonal entries of W are used by the transition. -/
theorem step_nonneg (hw : ∀ S g R, 0 ≤ W S g g R) (g : V) (p : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) {f : Finset V → ℝ} (hf : ∀ T, 0 ≤ f T) (S : Finset V) :
    0 ≤ step W g p f S := by
  unfold step
  split
  · exact add_nonneg (mul_nonneg hp.1 (hf S)) (mul_nonneg (sub_nonneg.mpr hp.2)
      (Finset.sum_nonneg fun R _ => mul_nonneg (hw S g R) (hf _)))
  · exact hf S

/-- The probability condition on the vacuum weights is also necessary.
When p is zero, testing the surviving set recovers each weight. -/
theorem step_nonneg_iff (cut : VacantCut W Ψ Z) :
    (∀ g p, 0 ≤ p ∧ p ≤ 1 → ∀ f : Finset V → ℝ, (∀ T, 0 ≤ f T) →
      ∀ S, 0 ≤ step W g p f S) ↔ ∀ S g R, 0 ≤ W S g g R := by
  refine ⟨?_, fun hw g p hp _ hf => step_nonneg hw g p hp hf⟩
  intro h S g R
  by_cases hw : W S g g R = 0
  · exact hw.ge
  have hr := cut.support hw
  have hg := hr.2.2 hr.1
  let f := fun T : Finset V => if S \ T = R then (1 : ℝ) else 0
  have hf : ∀ T, 0 ≤ f T := fun _ => ite_nonneg zero_le_one le_rfl
  have heq (Q : Finset V) : W S g g Q * f (S \ Q) =
      if Q = R then W S g g Q else 0 := by
    by_cases hq : W S g g Q = 0
    · simp [hq]
    simp [f, Finset.sdiff_sdiff_eq_self (cut.support hq).2.2]
  simpa only [step, ite_eq_left hg, zero_mul, zero_add, sub_zero, one_mul, heq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h g 0 ⟨le_rfl, zero_le_one⟩ f hf S

/-- Sweep clocks in list order. A site can occur more than once. -/
noncomputable def sweep (W : Finset V → V → V → Finset V → ℝ)
    (l : List (V × ℝ)) (f : Finset V → ℝ) : Finset V → ℝ :=
  l.foldr (fun a F => step W a.1 a.2 F) f

/-- Joint no-ring factor for the clocks on C, with multiplicity. -/
noncomputable def noRing (l : List (V × ℝ)) (C : Finset V) : ℝ :=
  (l.map (fun a => if a.1 ∈ C then a.2 else 1)).prod

theorem sweep_cons (W : Finset V → V → V → Finset V → ℝ) (a : V × ℝ)
    (l : List (V × ℝ)) (f : Finset V → ℝ) :
    sweep W (a :: l) f = step W a.1 a.2 (sweep W l f) := rfl

omit [Fintype V] in
theorem noRing_cons (a : V × ℝ) (l : List (V × ℝ)) (C : Finset V) :
    noRing (a :: l) C = (if a.1 ∈ C then a.2 else 1) * noRing l C := by
  simp only [noRing, List.map_cons, List.prod_cons]

theorem sweep_one (hnorm : ∀ S g, g ∈ S → ∑ R, W S g g R = 1)
    (l : List (V × ℝ)) (S : Finset V) : sweep W l (fun _ => 1) S = 1 := by
  induction l generalizing S with
  | nil => rfl
  | cons a l ih =>
    rw [sweep_cons, funext ih, step_one hnorm]

theorem sweep_nonneg (hw : ∀ S g R, 0 ≤ W S g g R)
    (l : List (V × ℝ)) (hp : ∀ a ∈ l, 0 ≤ a.2 ∧ a.2 ≤ 1)
    {f : Finset V → ℝ} (hf : ∀ T, 0 ≤ f T) (S : Finset V) :
    0 ≤ sweep W l f S := by
  induction l generalizing S with
  | nil => exact hf S
  | cons a l ih =>
    rw [sweep_cons]
    exact step_nonneg hw a.1 a.2 (hp a List.mem_cons_self)
      (ih (fun b hb => hp b (List.mem_cons_of_mem a hb))) S

section History

variable {ι : Type}

/-- A factor H j S T can observe the active sets immediately before and after
clock j, including an unchanged pair of states when the clock is inactive. -/
noncomputable def historySweep (W : Finset V → V → V → Finset V → ℝ)
    (clock : ι → V × ℝ) (H : ι → Finset V → Finset V → ℝ)
    (l : List ι) (f : Finset V → ℝ) : Finset V → ℝ :=
  l.foldr (fun j F S =>
    step W (clock j).1 (clock j).2 (fun T => H j S T * F T) S) f

theorem historySweep_cons (W : Finset V → V → V → Finset V → ℝ)
    (clock : ι → V × ℝ) (H : ι → Finset V → Finset V → ℝ)
    (j : ι) (l : List ι) (f : Finset V → ℝ) (S : Finset V) :
    historySweep W clock H (j :: l) f S =
      step W (clock j).1 (clock j).2
        (fun T => H j S T * historySweep W clock H l f T) S := rfl

theorem historySweep_sum {α : Type} [Fintype α]
    (W : Finset V → V → V → Finset V → ℝ) (clock : ι → V × ℝ)
    (H : ι → Finset V → Finset V → ℝ) (l : List ι)
    (f : α → Finset V → ℝ) (S : Finset V) :
    historySweep W clock H l (fun T => ∑ i, f i T) S =
      ∑ i, historySweep W clock H l (f i) S := by
  induction l generalizing S with
  | nil => rfl
  | cons j l ih =>
    simp only [historySweep_cons, ih, Finset.mul_sum]
    exact step_sum W (clock j).1 (clock j).2 Finset.univ
      (fun i T => H j S T * historySweep W clock H l (f i) T) S

/-- Reverse exposure retaining the entire sequence of transition factors.
The reverse process runs on the complement, but both arguments of each
factor see the surviving marked component. -/
theorem historySweep_commute (cut : VacantCut W Ψ Z) (clock : ι → V × ℝ)
    (H : ι → Finset V → Finset V → ℝ) (l : List ι) (x y : V)
    (C : Finset V) (f : Finset V → ℝ) (S : Finset V) :
    historySweep W clock H l (fun T => W T x y C * f T) S =
      W S x y C * noRing (l.map clock) C *
        historySweep W clock (fun j T U => H j (T ∪ C) (U ∪ C)) l
          (fun T => f (T ∪ C)) (S \ C) := by
  induction l generalizing S with
  | nil =>
    simp only [historySweep, List.foldr_nil, noRing, List.map_nil, List.prod_nil, mul_one]
    exact (cut.restore x y C f S).symm
  | cons j l ih =>
    let F := historySweep W clock (fun i T U => H i (T ∪ C) (U ∪ C)) l
      (fun T => f (T ∪ C))
    let q := noRing (l.map clock) C
    -- Apply the tail identity at each possible successor T.
    have htail : (fun T => H j S T *
          historySweep W clock H l (fun U => W U x y C * f U) T) =
        fun T => q * (W T x y C * (H j S ((T \ C) ∪ C) * F (T \ C))) := by
      funext T
      rw [ih T]
      by_cases hw : W T x y C = 0
      · simp only [hw, zero_mul, mul_zero]
      rw [Finset.sdiff_union_of_subset (cut.support hw).2.2]
      change H j S T * (W T x y C * q * F (T \ C)) = _
      ring
    simp only [historySweep_cons, List.map_cons, noRing_cons]
    rw [htail, step_const_mul, step_commute_sdiff cut (clock j).1 (clock j).2 x y C
      (fun T => H j S (T ∪ C) * F T)]
    by_cases hw : W S x y C = 0
    · simp only [hw, zero_mul, mul_zero]
    rw [Finset.sdiff_union_of_subset (cut.support hw).2.2]
    dsimp only [F, q]
    ring

/-- Sum the reverse identity over the marked component. The terminal test
can depend jointly on that component and the final surviving set. -/
theorem historySweep_erase (cut : VacantCut W Ψ Z) (clock : ι → V × ℝ)
    (H : ι → Finset V → Finset V → ℝ) (l : List ι) (x y : V)
    (f : Finset V → Finset V → ℝ) (S : Finset V) :
    historySweep W clock H l (fun T => ∑ C, W T x y C * f C T) S =
      ∑ C, W S x y C * noRing (l.map clock) C *
        historySweep W clock (fun j T U => H j (T ∪ C) (U ∪ C)) l
          (fun T => f C (T ∪ C)) (S \ C) := by
  rw [historySweep_sum W clock H l (fun C T => W T x y C * f C T)]
  exact Finset.sum_congr rfl fun C _ => historySweep_commute cut clock H l x y C (f C) S

end History

theorem historySweep_one_eq_sweep (W : Finset V → V → V → Finset V → ℝ)
    (l : List (V × ℝ)) (f : Finset V → ℝ) :
    historySweep W id (fun _ _ _ => 1) l f = sweep W l f := by
  simp only [historySweep, sweep, id_eq, one_mul]

/-- The fold of plain clocks, with its product of no-ring factors. -/
theorem sweep_commute (cut : VacantCut W Ψ Z) (l : List (V × ℝ)) (x y : V)
    (C : Finset V) (f : Finset V → ℝ) (S : Finset V) :
    sweep W l (fun T => W T x y C * f T) S =
      W S x y C * noRing l C * sweep W l (fun T => f (T ∪ C)) (S \ C) := by
  simpa only [historySweep_one_eq_sweep, List.map_id] using
    historySweep_commute cut id (fun _ _ _ => 1) l x y C f S

theorem sweep_const (hnorm : ∀ S g, g ∈ S → ∑ R, W S g g R = 1)
    (l : List (V × ℝ)) (c : ℝ) (S : Finset V) : sweep W l (fun _ => c) S = c := by
  induction l generalizing S with
  | nil => rfl
  | cons a l ih =>
    rw [sweep_cons, funext ih]
    simpa only [mul_one, step_one hnorm] using step_const_mul W a.1 a.2 c (fun _ => 1) S

/-- The finite erasure identity for any component weight h, including
arbitrary visit indicators. Neither positivity nor a nonzero tilt is needed. -/
theorem sweep_erase (cut : VacantCut W Ψ Z)
    (hnorm : ∀ S g, g ∈ S → ∑ R, W S g g R = 1)
    (l : List (V × ℝ)) (x y : V) (h : Finset V → ℝ) (S : Finset V) :
    sweep W l (fun T => ∑ C, W T x y C * h C) S =
      ∑ C, W S x y C * h C * noRing l C := by
  simpa only [historySweep_one_eq_sweep, List.map_id, sweep_const hnorm, mul_right_comm] using
    historySweep_erase cut id (fun _ _ _ => 1) l x y (fun C _ => h C) S

omit [Fintype V] in
/-- Independent rate-one clocks at individual exposure times give the
exponential tilt. Repeated sites contribute once for each exposure. -/
theorem noRing_exp (l : List (V × ℝ)) (C : Finset V) :
    noRing (l.map (fun a => (a.1, Real.exp (-a.2)))) C =
      Real.exp (-(l.map (fun a => if a.1 ∈ C then a.2 else 0)).sum) := by
  induction l with
  | nil => simp [noRing]
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, noRing_cons, ih, List.sum_cons, neg_add, Real.exp_add]
    by_cases h : a.1 ∈ C <;> simp [h]

section Bands

variable {ι : Type}

/-- In each band j, every site is exposed for time 1 / t j. -/
noncomputable def bandClocks (E : ι → Finset V) (t : ι → ℝ) (js : List ι) :
    List (V × ℝ) :=
  js.flatMap fun j => (E j).toList.map fun g => (g, Real.exp (-(t j)⁻¹))

omit [DecidableEq V] [Fintype V] in
theorem bandClocks_prob (E : ι → Finset V) (t : ι → ℝ) (js : List ι)
    (ht : ∀ j ∈ js, 0 ≤ t j) :
    ∀ a ∈ bandClocks E t js, 0 ≤ a.2 ∧ a.2 ≤ 1 := by
  intro a ha
  obtain ⟨j, hj, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp ha
  exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (inv_nonneg.mpr (ht j hj)))⟩

private theorem sum_map_toList (A : Finset ι) (f : ι → ℝ) :
    (A.toList.map f).sum = ∑ j ∈ A, f j := by
  change (Multiset.map f (A.toList : Multiset ι)).sum = (A.val.map f).sum
  rw [Finset.coe_toList]

omit [Fintype V] in
theorem noRing_band (E C : Finset V) (t : ℝ) :
    noRing (E.toList.map (fun g => (g, Real.exp (-t⁻¹)))) C =
      Real.exp (-((C ∩ E).card / t : ℝ)) := by
  have h := noRing_exp (E.toList.map (fun g => (g, t⁻¹))) C
  simp only [List.map_map, Function.comp_def, sum_map_toList] at h
  rw [Finset.sum_ite_mem E C (fun _ => t⁻¹), Finset.inter_comm E C, Finset.sum_const,
    nsmul_eq_mul] at h
  simpa only [div_eq_mul_inv] using h

omit [Fintype V] in
theorem noRing_bandClocks (E : ι → Finset V) (t : ι → ℝ) (js : List ι) (C : Finset V) :
    noRing (bandClocks E t js) C =
      Real.exp (-(js.map (fun j => ((C ∩ E j).card : ℝ) / t j)).sum) := by
  have happend (l r : List (V × ℝ)) :
      noRing (l ++ r) C = noRing l C * noRing r C := by
    simp only [noRing, List.map_append, List.prod_append]
  induction js with
  | nil => simp [noRing, bandClocks]
  | cons j js ih =>
    rw [show bandClocks E t (j :: js) =
      ((E j).toList.map fun g => (g, Real.exp (-(t j)⁻¹))) ++ bandClocks E t js from rfl]
    rw [happend, noRing_band, ih, List.map_cons, List.sum_cons, neg_add, Real.exp_add]

omit [Fintype V] in
/-- The cost used in (3.9). Sites in more than one band keep separate clocks. -/
theorem noRing_bandClocks_finset (E : ι → Finset V) (t : ι → ℝ) (A : Finset ι)
    (C : Finset V) :
    noRing (bandClocks E t A.toList) C =
      Real.exp (-(∑ j ∈ A, ((C ∩ E j).card : ℝ) / t j)) := by
  rw [noRing_bandClocks, sum_map_toList]

/-- LowTemp (3.9) with any weight of the marked component. -/
theorem sweep_erase_bands (cut : VacantCut W Ψ Z)
    (hnorm : ∀ S g, g ∈ S → ∑ R, W S g g R = 1)
    (E : ι → Finset V) (t : ι → ℝ) (A : Finset ι)
    (x y : V) (h : Finset V → ℝ) (S : Finset V) :
    sweep W (bandClocks E t A.toList) (fun T => ∑ C, W T x y C * h C) S =
      ∑ C, W S x y C * h C * Real.exp (-(∑ j ∈ A, ((C ∩ E j).card : ℝ) / t j)) := by
  rw [sweep_erase cut hnorm]
  simp only [noRing_bandClocks_finset]

end Bands

omit [Fintype V] in
theorem noRing_fixed (l : List V) (C : Finset V) :
    noRing (l.map (fun g => (g, (0 : ℝ)))) C =
      if ∃ g ∈ l, g ∈ C then 0 else 1 := by
  induction l with
  | nil => simp [noRing]
  | cons g l ih =>
    rw [List.map_cons, noRing_cons, ih]
    by_cases h : g ∈ C <;> simp [h]

/-- For a fixed list of flags, the loss is exactly the weight of clusters
hitting their union, even for coincident marks or missing rows. -/
theorem sweep_fixed_loss (cut : VacantCut W Ψ Z)
    (hnorm : ∀ S g, g ∈ S → ∑ R, W S g g R = 1)
    (l : List V) (x y : V) (S : Finset V) :
    (∑ C, W S x y C) -
      sweep W (l.map (fun g => (g, 0))) (fun T => ∑ C, W T x y C) S =
      ∑ C, if ∃ g ∈ l, g ∈ C then W S x y C else 0 := by
  have h := sweep_erase cut hnorm (l.map (fun g => (g, 0))) x y (fun _ => 1) S
  simp only [mul_one] at h
  rw [h, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [noRing_fixed]
  split <;> simp

/-! ### Pointwise reverse exposure

Record a surviving set at each clock. The forward and reverse laws use the
same finite sample space. The observation function is the identity forward
and restores the marked component in the reverse experiment. -/

abbrev ClockPath (V : Type) := List ((V × ℝ) × Finset V)

/-- All sequences of post-clock observations, including paths of zero mass. -/
noncomputable def clockPaths : List (V × ℝ) → Finset (ClockPath V)
  | [] => {[]}
  | a :: l => ((Finset.univ : Finset (Finset V)) ×ˢ clockPaths l).image
      (fun b => (a, b.1) :: b.2)

theorem clockPaths_map {l : List (V × ℝ)} {r : ClockPath V}
    (hr : r ∈ clockPaths l) : r.map Prod.fst = l := by
  induction l generalizing r with
  | nil =>
    simp only [clockPaths, Finset.mem_singleton] at hr
    rw [hr, List.map_nil]
  | cons a l ih =>
    rw [clockPaths] at hr
    obtain ⟨⟨T, t⟩, ht, rfl⟩ := Finset.mem_image.mp hr
    exact congrArg (List.cons a) (ih (Finset.mem_product.mp ht).2)

/-- Last observation, with initial state S for the empty path. -/
def clockPathEnd (r : ClockPath V) (S : Finset V) : Finset V :=
  r.foldl (fun _ a => a.2) S

noncomputable def clockPathMass (W : Finset V → V → V → Finset V → ℝ)
    (obs : Finset V → Finset V) (r : ClockPath V) (S : Finset V) : ℝ :=
  historySweep W Prod.fst (fun a _ T => if obs T = a.2 then 1 else 0) r (fun _ => 1) S

theorem clockPathMass_cons (W : Finset V → V → V → Finset V → ℝ)
    (obs : Finset V → Finset V) (a : (V × ℝ) × Finset V) (r : ClockPath V)
    (S : Finset V) :
    clockPathMass W obs (a :: r) S = step W a.1.1 a.1.2
      (fun T => (if obs T = a.2 then 1 else 0) * clockPathMass W obs r T) S := rfl

theorem clockPathMass_nonneg (hw : ∀ S g R, 0 ≤ W S g g R)
    {l : List (V × ℝ)} (hp : ∀ a ∈ l, 0 ≤ a.2 ∧ a.2 ≤ 1)
    (obs : Finset V → Finset V) {r : ClockPath V} (hr : r ∈ clockPaths l)
    (S : Finset V) : 0 ≤ clockPathMass W obs r S := by
  rw [← clockPaths_map hr] at hp
  clear hr
  induction r generalizing S with
  | nil => exact zero_le_one
  | cons a r ih =>
    rw [clockPathMass_cons]
    refine step_nonneg hw _ _ (hp a.1 List.mem_cons_self) (fun T => ?_) S
    exact mul_nonneg (ite_nonneg zero_le_one le_rfl)
      (ih (fun b hb => hp b (List.mem_cons_of_mem _ hb)) T)

/-- Normalization holds for any observation function, including when many
underlying states have the same observation. -/
theorem clockPathMass_total (hnorm : ∀ S g, g ∈ S → ∑ R, W S g g R = 1)
    (obs : Finset V → Finset V) (l : List (V × ℝ)) (S : Finset V) :
    ∑ r ∈ clockPaths l, clockPathMass W obs r S = 1 := by
  induction l generalizing S with
  | nil =>
    rw [clockPaths, Finset.sum_singleton]
    rfl
  | cons a l ih =>
    have head (B : Finset V) :
        (∑ r ∈ clockPaths l, clockPathMass W obs ((a, B) :: r) S) =
          step W a.1 a.2 (fun T => if obs T = B then 1 else 0) S := by
      simp only [clockPathMass_cons]
      rw [← step_sum W a.1 a.2 (clockPaths l)
        (fun r T => (if obs T = B then 1 else 0) * clockPathMass W obs r T)]
      simp only [← Finset.mul_sum, ih, mul_one]
    rw [clockPaths, Finset.sum_image, Finset.sum_product]
    · simp only [head]
      rw [← step_sum W a.1 a.2 Finset.univ (fun B T => if obs T = B then 1 else 0)]
      simp [step_one hnorm]
    · rintro ⟨B, r⟩ _ ⟨D, t⟩ _ heq
      simpa using heq

private theorem clockPath_end_test (W : Finset V → V → V → Finset V → ℝ)
    (r : ClockPath V) (f : Finset V → ℝ) (S : Finset V) :
    historySweep W Prod.fst (fun a _ T => if T = a.2 then 1 else 0) r f S =
      clockPathMass W id r S * f (clockPathEnd r S) := by
  induction r generalizing S with
  | nil => exact (one_mul _).symm
  | cons a r ih =>
    have heq : (fun T => (if T = a.2 then 1 else 0) *
        historySweep W Prod.fst (fun b _ U => if U = b.2 then 1 else 0) r f T) =
        fun T => f (clockPathEnd r a.2) *
          ((if id T = a.2 then 1 else 0) * clockPathMass W id r T) := by
      funext T
      rw [ih T]
      by_cases h : T = a.2 <;> simp [h, mul_comm]
    rw [historySweep_cons, clockPathMass_cons, heq, step_const_mul, mul_comm]
    rfl

/-- Pointwise reverse law on the same history space, before imposing any
visits. The factorization holds even for zero-mass histories. -/
theorem clockPathMass_reverse (cut : VacantCut W Ψ Z) {l : List (V × ℝ)}
    {r : ClockPath V} (hr : r ∈ clockPaths l) (x y : V) (C S : Finset V) :
    clockPathMass W id r S * W (clockPathEnd r S) x y C =
      W S x y C * noRing l C * clockPathMass W (fun T => T ∪ C) r (S \ C) := by
  have h := historySweep_commute cut Prod.fst
    (fun a _ T => if T = a.2 then 1 else 0) r x y C (fun _ => 1) S
  simp only [mul_one, clockPath_end_test, clockPaths_map hr] at h
  exact h

end IsingOrderedGap.AppBB10
