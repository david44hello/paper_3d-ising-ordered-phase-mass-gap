-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Channels

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppBB10

/-! Joining at a fixed common band. A single pair of cut plans is used
on the entire family of labels. The choice of bridge regions may depend
on the four tips and the retained marks. -/

namespace Plan
variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]
variable (F : FiniteGraph V) (hrc : ∀ J : FiniteGraph V, Nonempty (RandomCurrentModel J))

/-- A second tip on the reserved tube has zero restricted mass. In
particular no two-channel geometry is needed for these tips. -/
lemma tip_eq_zero_of_mem (p : Plan V) (S : Finset V) (x y u v : V)
    (hv : v ∈ p.tube u) : p.tip (activeW F) S x y u v = 0 := by
  unfold tip two
  refine Finset.sum_eq_zero fun C _ => Finset.sum_eq_zero fun D _ => ?_
  split
  · rename_i hD
    have hz : activeW F (S \ C) y v D = 0 := by
      by_contra hn
      exact Finset.disjoint_right.mp hD.2.2 hv ((activeW_vacantCut F).support hn).2.1
    exact mul_eq_zero_of_right _ hz
  · rfl

/-- After cutting, the bridges connect vertices in disjoint shells.
The variable m in this section denotes the critical pair unit at the cut. -/
def Connections (p q : Plan V) (x y a b : V) (m g : ℝ) : Prop :=
  ∃ A B : Finset V, Disjoint A B ∧
    (∀ C, p.P C → C ⊆ A) ∧ (∀ C, p.Q C → C ⊆ A) ∧
    (∀ C, q.P C → C ⊆ B) ∧ (∀ C, q.Q C → C ⊆ B) ∧
    ∀ u v u' v', p.μ u * p.ν v * q.μ u' * q.ν v' ≠ 0 →
      v ∉ p.tube u → v' ∉ q.tube u' → ∃ X Y, Channels (activeW F) p q x y a b u v u' v' X Y (g / m) (g / m)

include hrc in
theorem integrate_tips (rc : RandomCurrentModel F) {p q : Plan V}
    {x y a b : V} {m g : ℝ} (hm : 0 < m) (hg : 0 < g)
    (h : Connections F p q x y a b m g) :
    (g ^ 2 / 2) / m ^ 2 * (p.tips (activeW F) Finset.univ x y *
      q.tips (activeW F) Finset.univ a b) ≤ rc.M x a y b := by
  obtain ⟨A,B,hsep,hp,hp',hq,hq',hconn⟩ := h
  rw [← mul_assoc]
  refine average_four_tips (pushI := p.tip (activeW F) Finset.univ x y)
    (pushO := q.tip (activeW F) Finset.univ a b)
    p.μ_nn p.ν_nn q.μ_nn q.ν_nn p.μ_one p.ν_one q.μ_one q.ν_one ?_
  intro u v r t hne
  have hn : 0 ≤ rc.M x a y b :=
    (two_nn (activeW_nonneg F hrc) _ _ _ _ _ _ _).trans_eq (two_full F hrc rc x a y b)
  by_cases hv : v ∈ p.tube u
  · rw [tip_eq_zero_of_mem F p _ _ _ _ _ hv, mul_zero, zero_mul]
    exact hn
  by_cases ht : t ∈ q.tube r
  · rw [tip_eq_zero_of_mem F q _ _ _ _ _ ht, mul_zero]
    exact hn
  obtain ⟨X,Y,hXY⟩ := hconn u v r t hne hv ht
  have hjoin := fixed_tips F hrc (by positivity) (by positivity) hsep hp hp' hq hq' hXY
  rw [two_full F hrc rc] at hjoin
  refine le_trans (le_of_eq ?_) hjoin
  ring

/-- Local input to the weighted joining step. Both mass inequalities
include the cost of encounters with the reserved tubes. In the outer
family the retained endpoints are a,b, so its cuts are oriented from
those endpoints towards the lattice. -/
structure CutBand (π₁ π₂ ν₁ ν₂ α₁ α₂ : V → ℝ) (η : V → V → ℝ)
    (I O A m c d g : ℝ) (p q : Plan V)
    (U T : V → V → V → V → Event V) : Prop where
  inner_mass : I / 2 ≤ ∑ x, ∑ y, ∑ u, ∑ w, π₁ x * π₂ y * ν₁ u * ν₂ w *
    p.retained (activeW F) Finset.univ x y u w (U x y u w)
  outer_mass : O / 2 ≤ ∑ x, ∑ y, ∑ a, ∑ b, η x y * α₁ a * α₂ b *
    q.retained (activeW F) Finset.univ a b x y (T x y a b)
  inner_cut : ∀ x y u w, π₁ x * π₂ y * ν₁ u * ν₂ w ≠ 0 →
    p.CutAt (activeW F) Finset.univ x y u w (U x y u w) (c * (A / m) ^ 2)
  outer_cut : ∀ x y a b, η x y * α₁ a * α₂ b ≠ 0 →
    q.CutAt (activeW F) Finset.univ a b x y (T x y a b) d
  join : ∀ x y a b, π₁ x * π₂ y * α₁ a * α₂ b ≠ 0 → Connections F p q x y a b m g

include hrc in
theorem weighted_join (rc : RandomCurrentModel F)
    {π₁ π₂ ν₁ ν₂ α₁ α₂ : V → ℝ} {η : V → V → ℝ}
    {I O A m c d g : ℝ} {p q : Plan V} {U T : V → V → V → V → Event V}
    (hweights : ∀ v, 0 ≤ π₁ v ∧ 0 ≤ π₂ v ∧ 0 ≤ ν₁ v ∧ 0 ≤ ν₂ v ∧
      0 ≤ α₁ v ∧ 0 ≤ α₂ v)
    (hη : ∀ x y, 0 ≤ η x y)
    (sν₁ : ∑ u, ν₁ u = 1) (sν₂ : ∑ w, ν₂ w = 1) (sη : ∑ x, ∑ y, η x y = 1)
    (hI : 0 < I) (hO : 0 < O) (hA : 0 < A) (hm : 0 < m)
    (hc : 0 < c) (hd : 0 < d) (hg : 0 < g)
    (h : CutBand F π₁ π₂ ν₁ ν₂ α₁ α₂ η I O A m c d g p q U T) :
    (g ^ 2 / 2) / (4 * c * d) * (I * O) / A ^ 2 ≤
      ∑ x, ∑ y, ∑ a, ∑ b, π₁ x * π₂ y * α₁ a * α₂ b * rc.M x a y b := by
  have hw : Positive (activeW F) := activeW_nonneg F hrc
  have hn : Normalized (activeW F) := activeW_vacuum_sum F hrc
  have cut := activeW_vacantCut F
  refine integrate_cut_inequalities (iTip := p.tips (activeW F) Finset.univ)
    (oTip := q.tips (activeW F) Finset.univ) (J := fun x y a b => rc.M x a y b)
    (iMass := fun x y u w => p.retained (activeW F) Finset.univ x y u w (U x y u w))
    (oMass := fun x y a b => q.retained (activeW F) Finset.univ a b x y (T x y a b))
    hweights hη sν₁ sν₂ sη hI hO hA hm hc hd (by positivity) h.inner_mass h.outer_mass ?_ ?_ ?_
  · exact fun x y u w hnz => p.cut_bound cut hw hn (h.inner_cut x y u w hnz)
  · exact fun x y a b hnz => q.cut_bound cut hw hn (h.outer_cut x y a b hnz)
  · exact fun x y a b hnz => integrate_tips F hrc rc hm hg (h.join x y a b hnz)

end Plan

end IsingOrderedGap.AppAB4
