-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_B10Stack
public import IsingOrderedGap.Proofs.AppB_B10Subgraph

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppBB10

open IsingOrderedGap.AppBFull

namespace Stack
variable {M k K : ℕ} (s : Stack M k K)
noncomputable section

/-- Terminal pair and loss tests in the product estimate. -/
def terminal (ν : ℝ) (J : FiniteGraph (cube M)) : BandReadings (Band k K) :=
  let emb : Site → Option (cube M) := fun z => if h : z ∈ cube M then some ⟨z,h⟩ else none
  let wt (Q : Finset Site) : cube M → ℝ := fun w => uniformWeight Q w.val
  { before := fun _ => 0
    inner := fun j => bandLoss s.F J emb (s.y j.1) (s.radius j / 64) ν
    outer := fun j => bandLoss s.F J emb (s.y j.1) (64 * s.radius j) ν
    after := fun _ => 0
    finalPair := fun j =>
      J.pairMeasure (wt (bandSet (s.y j.1) (s.radius j / 64)))
        (wt (bandSet (s.y j.1) (64 * s.radius j))) / criticalA (s.radius j) }

/-- This is the premise provided by the product of local pair bounds in B.3. -/
def ProductTest (ν m δ D : ℝ) : Prop :=
  ∀ (K_sub : BoxEdge M → ℝ) (hK_nn : ∀ e, 0 ≤ K_sub e),
    (∀ e, K_sub e ≤ max s.β 0) →
    let J_box := boxSubFiniteGraph M K_sub hK_nn
    let J_edge := boxSubEdgeGraph M K_sub hK_nn
    let goodBands := (s.terminal ν J_box).good m δ
    (1 / 32 : ℝ) * ((k * K : ℕ) : ℝ) ≤ (goodBands.card : ℝ) →
    let v₀ : cube M := ⟨0, s.h0⟩
    let vx : cube M := ⟨s.x, s.hx⟩
    let A : Finset (cube M) := if v₀ = vx then ∅ else {v₀, vx}
    let B_sub (i : Fin k) : Finset (cube M) := boxSubCube M (s.y i) s.ρ
    J_edge.twoCurrentEventWeight A
      (fun n₁ n₂ => ∀ i : Fin k, ∃ b ∈ B_sub i,
        J_edge.connectedIn Finset.univ n₁ n₂ v₀ b) /
      ((2 : ℝ) ^ (-(2 * Fintype.card (cube M) : ℤ)) *
        J_edge.partFnOn Finset.univ Finset.univ (fun _ => true) ^ 2) ≤
        Real.exp (-((D + 2) * ((k * K : ℕ) : ℝ)))

abbrev ClockTrace (k K : ℕ) := Trace (Finset Site) (Band k K)


/-- A history whose endpoint was erased has zero marked weight.
Otherwise the surviving edge couplings give the actual marked law, and
isolating deleted vertices can only decrease the zero-extended loss. -/
def TerminalRealized (ν : ℝ) (T : ClockTrace k K) : Prop :=
  ∀ a ∈ T.sample, (∀ C ∈ (cube M).powerset, T.marked a C = 0) ∨
    ∃ (J : BoxEdge M → ℝ) (hJ : ∀ e, 0 ≤ J e), (∀ e, J e ≤ max s.β 0) ∧
      (∀ C ∈ (cube M).powerset, T.marked a C = subWeight s.h0 s.hx J hJ C) ∧
      let t := s.terminal ν (boxSubFiniteGraph M J hJ)
      ∀ j : Band k K, t.inner j ≤ (T.readings a).inner j ∧
        t.outer j ≤ (T.readings a).outer j ∧ t.finalPair j = (T.readings a).finalPair j

lemma product_apply (ν m δ D : ℝ) (T : ClockTrace k K) (ht : s.TerminalRealized ν T)
    (hp : s.ProductTest ν m δ D) (a : T.Ω) (ha : a ∈ T.sample)
    (hgood : Fintype.card (Band k K) ≤ 32 * ((T.readings a).good m δ).card) :
    T.visitMass (cube M).powerset s.visit a ≤
      Real.exp (-((D + 2) * (Fintype.card (Band k K) : ℝ))) := by
  have hn : Fintype.card (Band k K) = k * K := by simp [Band]
  rw [hn] at hgood ⊢
  rcases ht a ha with hz | ⟨J,hJ,hsub,hw,hcomp⟩
  · apply le_trans _ (Real.exp_pos _).le
    unfold Trace.visitMass
    exact le_of_eq (Finset.sum_eq_zero fun C hC => by rw [hz C hC]; simp)
  let t := s.terminal ν (boxSubFiniteGraph M J hJ)
  have hsubgood : (T.readings a).good m δ ⊆ t.good m δ := by
    intro j hj
    obtain ⟨hj,h₁,h₂,h₃⟩ := Finset.mem_filter.mp hj
    obtain ⟨hinner,houter,hfinal⟩ := hcomp j
    exact Finset.mem_filter.mpr ⟨hj, hinner.trans h₁, houter.trans h₂, hfinal.trans_lt h₃⟩
  have hcount : (1 / 32 : ℝ) * ((k * K : ℕ) : ℝ) ≤ ((t.good m δ).card : ℝ) := by
    have hnat := hgood.trans (Nat.mul_le_mul_left 32 (Finset.card_le_card hsubgood))
    have hr : ((k * K : ℕ) : ℝ) ≤ 32 * ((t.good m δ).card : ℝ) := by exact_mod_cast hnat
    linarith
  have heq : T.visitMass (cube M).powerset s.visit a =
      ∑ C ∈ (cube M).powerset, if ∀ i : Fin k, (C ∩ closedCube (s.y i) s.ρ).Nonempty
      then subWeight s.h0 s.hx J hJ C else 0 := by
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [hw C hC]
    unfold visit
    split_ifs <;> rfl
  rw [heq, subWeight_visit]
  exact hp J hJ hsub hcount

/-- Source estimates supplied to the clock argument. They contain no cube
visit restrictions. The center, mark radius and band scales are fixed in s. -/
def Histories (ν m δ D : ℝ) (cost : Band k K → Finset Site → ℝ) : Prop :=
  ∃ (base : Finset Site → ℝ) (H L : ℝ), 0 ≤ H ∧ 0 < L ∧ 32 * (H + 16 * L) ≤ m ∧
    (∑ C ∈ (cube M).powerset, if H * (Fintype.card (Band k K) : ℝ) < base C then s.W C else 0) ≤
      Real.exp (-((D + 4) * (Fintype.card (Band k K) : ℝ))) ∧
    ∀ A : Finset (Band k K), Fintype.card (Band k K) ≤ 8 * A.card →
      ∃ T : ClockTrace k K, T.Bounds (cube M).powerset s.W cost base A D m δ L ∧
        s.TerminalRealized ν T

lemma visited_volume (ν m δ B a : ℝ) (cost : Band k K → Finset Site → ℝ)
    (hB : 1 ≤ B) (hδ : 0 < δ) (hk : 1 ≤ k) (hK : 1 ≤ K)
    (hc : ∀ j, ∀ C ∈ (cube M).powerset, 0 ≤ cost j C)
    (hc1 : ∀ C ∈ (cube M).powerset, ∀ j ∈ s.volFail a C, cost j C ≤ 1)
    (hh : s.Histories ν m δ (B + 5) cost)
    (hp : s.ProductTest ν m δ (B + 5)) :
    (∑ C ∈ (cube M).powerset,
      if s.visit C ∧ k * K ≤ 8 * (s.volFail a C).card then s.W C else 0) ≤
      Real.exp (-((B + 2) * ((k * K : ℕ) : ℝ))) := by
  obtain ⟨base,H,L,hH,hL,hm,hbase,hall⟩ := hh
  have hn : Fintype.card (Band k K) = k * K := by simp [Band]
  have hpos : 1 ≤ Fintype.card (Band k K) := hn.symm ▸ Nat.mul_pos hk hK
  rw [← hn]
  refine volume_failures (cube M).powerset s.W s.visit (s.volFail a) cost B
    (fun C _ => s.W_nonneg C) hc1 ?_
  intro A hA
  obtain ⟨T,hT,ht⟩ := hall A hA
  exact T.cost_tilt (cube M).powerset s.W s.visit cost base A (B + 5) H L m δ hpos hA
    (by linarith) hH hL hm hδ (fun C _ => s.W_nonneg C) hc hbase hT
    (s.product_apply ν m δ (B + 5) T ht hp)

end
end Stack

end IsingOrderedGap.AppBB10
