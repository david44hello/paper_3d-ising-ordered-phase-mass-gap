-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Orient
public import IsingOrderedGap.Proofs.AppA_B4Select
public import IsingOrderedGap.Proofs.AppA_B4Traffic

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppBB10

open IsingOrderedGap.AppAFull

/-! All four labels and the component of the second arm form one
sample. Its law is the one in the two original exclusion estimates.
No lower bound for any individual label is used. -/

abbrev Labels (V : Type) := V → V → V → V → ℝ
abbrev Outcome (V : Type) := V × V × V × V × Finset V
abbrev Test (V : Type) := V → V → V → V → Finset V → Prop

namespace Family

variable {V : Type} [Fintype V] [DecidableEq V] {F : FiniteGraph V}

def TestAt (e : Test V) (o : Outcome V) : Prop :=
  e o.1 o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2

noncomputable def weight (rc : RandomCurrentModel F) (ρ : Labels V) (o : Outcome V) : ℝ :=
  ρ o.1 o.2.1 o.2.2.1 o.2.2.2.1 *
    piece F rc o.1 o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2

def Nonneg (ρ : Labels V) : Prop := ∀ x y a b, 0 ≤ ρ x y a b

variable {ρ : Labels V} (rc : RandomCurrentModel F)

lemma weight_nn (hρ : Nonneg ρ) (o : Outcome V) : 0 ≤ weight rc ρ o :=
  mul_nonneg (hρ _ _ _ _) (piece_nn _ _ _ _ _ _ _)

lemma total (ρ : Labels V) :
    (∑ o, weight rc ρ o) = ∑ x, ∑ y, ∑ a, ∑ b, ρ x y a b * rc.M y b x a := by
  simp only [Fintype.sum_prod_type, weight, piece, RandomCurrentModel.M, Finset.mul_sum]

private lemma branches {p q : Prop} {dp : Decidable p} {dq : Decidable q}
    {a b : ℝ} (he : p ↔ q) (hab : a = b) :
    @ite ℝ p dp a 0 = @ite ℝ q dq b 0 := by
  letI := dp
  letI := dq
  by_cases hp : p
  · rw [ite_eq_left hp,ite_eq_left (he.mp hp),hab]
  · rw [ite_eq_right hp,ite_eq_right (mt he.mpr hp)]

lemma restricted (ρ : Labels V) (e : Test V) :
    (∑ o, if TestAt e o then weight rc ρ o else 0) =
      ∑ x, ∑ y, ∑ a, ∑ b, ∑ D, if e x y a b D then
        ρ x y a b * rc.compWeight y b D * F.pairDeleted D x a else 0 := by
  simp only [Fintype.sum_prod_type, weight, piece, TestAt, mul_assoc]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => branches Iff.rfl rfl

variable [LinearOrder V]

noncomputable def mass (F : FiniteGraph V) (ρ : Labels V) (t : Bool) (p : Plan V)
    (e : Test V) : ℝ :=
  ∑ x, ∑ y, ∑ a, ∑ b, ρ x y a b *
    p.retained (activeW F) univ (keep t x a) (keep t y b) (keep (!t) x a)
      (keep (!t) y b) (e x y a b)

def meets (T : Finset V) (o : Outcome V) := ¬ Disjoint o.2.2.2.2 T

noncomputable def hitsMass (rc : RandomCurrentModel F) (ρ : Labels V) (p : Plan V) :=
  ∑ u, p.μ u * ∑ o, if meets (p.tube u) o then weight rc ρ o else 0

omit [LinearOrder V] in
lemma hitsMass_nn (hρ : Nonneg ρ) (p : Plan V) : 0 ≤ hitsMass rc ρ p :=
  Finset.sum_nonneg fun u _ => mul_nonneg (p.μ_nn u) (Finset.sum_nonneg fun o _ =>
    ite_nonneg (weight_nn rc hρ o) le_rfl)

omit [LinearOrder V] [DecidableEq V] in
private lemma commute_five (f : V → V → V → V → V → ℝ) :
    (∑ x, ∑ y, ∑ a, ∑ b, ∑ u, f x y a b u) = ∑ u, ∑ x, ∑ y, ∑ a, ∑ b, f x y a b u := by
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma move_factor {p : Prop} {dp : Decidable p} (r a : ℝ) :
    r * (@ite ℝ p dp a 0) = @ite ℝ p dp (r * a) 0 := by
  letI := dp
  split <;> simp

private lemma factor {p q : Prop} {dp : Decidable p} {dq : Decidable q}
    {a b r : ℝ} (he : p ↔ q) (hab : a = r * b) :
    @ite ℝ p dp a 0 = r * @ite ℝ q dq b 0 :=
  (branches (dp := dp) (dq := dq) he hab).trans (move_factor r b).symm

private lemma two_factors {p q : Prop} {dp : Decidable p} {dq : Decidable q}
    {a b r t : ℝ} (he : p ↔ q) (hab : a = r * t * b) :
    @ite ℝ p dp a 0 = r * (t * @ite ℝ q dq b 0) :=
  (factor he hab).trans (mul_assoc _ _ _)

lemma mass_eq (ρ : Labels V) (t : Bool) (p : Plan V) (e : Test V) :
    mass F ρ t p e =
      9 / 10 * (∑ o, if TestAt e o then weight rc ρ o else 0) -
        p.density * hitsMass rc ρ p := by
  have hpair := fun x y a b E => two_oriented F rc t x y a b E
  simp only [mass, Plan.retained, hpair, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · simp only [Fintype.sum_prod_type, TestAt, weight, Finset.mul_sum, mul_ite, mul_zero]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by refine factor Iff.rfl ?_; ring
  · simp only [hitsMass,Fintype.sum_prod_type,weight,meets,Finset.mul_sum,mul_ite,mul_zero]
    rw [commute_five]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by refine two_factors Iff.rfl ?_; ring

noncomputable def load (F : FiniteGraph V) (ρ : Labels V) (N O : Finset V) :=
  ∑ x, ∑ y, ∑ a, ∑ b, ρ x y a b * (available F x a y b * sources F N O y b)

/-- Expose the first arm. The second arm is bounded in any residual
graph. In the ghost case the retained availability factor is essential. -/
lemma visits_le (hρ : Nonneg ρ) {I : Type} [Fintype I]
    (T : I → Finset V) (N O : Finset V) {q : ℝ}
    (h : ∀ x y a b, ρ x y a b ≠ 0 → ∀ S,
      arm (activeW F) S y b (fun D => ∀ i, ¬ Disjoint D (T i)) ≤
        q ^ Fintype.card I * sources F N O y b) :
    (∑ o, if ∀ i, meets (T i) o then weight rc ρ o else 0) ≤
      load F ρ N O * q ^ Fintype.card I := by
  simp only [Fintype.sum_prod_type,weight,meets,load,Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  by_cases hzero : ρ x y a b = 0
  · simp [hzero]
  have hh := two_many_bound F x a y b _ (h x y a b hzero)
  rw [two_event F rc] at hh
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hh (hρ x y a b)).trans_eq (by ring))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  simp only [mul_ite,mul_zero]
  exact branches Iff.rfl rfl

end Family
end IsingOrderedGap.AppAB4
