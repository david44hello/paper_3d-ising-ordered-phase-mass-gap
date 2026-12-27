-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Protected

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppBB10

variable {V : Type} [Fintype V] [DecidableEq V]
variable {W : Law V} {Ψ : V → V → Finset V → ℝ} {Z : Finset V → ℝ}

/-- The cost and projection used after the first component is fixed.
The loss function is allowed to depend on that component and its tip. -/
def SecondTest (W : Law V) (S T : Finset V) (k l : V) (G : ℝ) (ν : V → ℝ)
    (good confined : Event V) : Prop :=
  ∃ (L : ℝ) (loss : Finset V → ℝ), 0 < L ∧ (∀ U, 0 ≤ loss U) ∧
    (∀ D, good D → Disjoint D T → W S k l D ≠ 0 →
      (∑ R, eraseProb W T (S \ D) R * loss (R ∪ D)) ≤ L) ∧
    (∀ U, eraseProb W T S U ≠ 0 → loss U ≤ 2 * L →
      arm W U k l (all V) ≤ G * ∑ v, ν v * arm W U k v confined)

/-- At a fixed first tip the second arm is cut without touching the
reserved set. The second test need hold only on contributing components. -/
theorem second_cut_at (cut : VacantCut W Ψ Z) (hw : Positive W) (hn : Normalized W)
    (S T : Finset V) (i u k l : V) (G : ℝ) (hG : 0 ≤ G) (ν : V → ℝ)
    (hν : ∀ v, 0 ≤ ν v) (good P Q : Event V)
    (h : ∀ C, P C → W S i u C ≠ 0 → SecondTest W (S \ C) T k l G ν good Q) :
    two W S i u k l P (fun D => good D ∧ Disjoint D T) ≤
      2 * G * ∑ v, ν v * two W S i u k v P (fun D => Q D ∧ Disjoint D T) := by
  simp only [two_expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun C _ => ?_
  by_cases hc : P C
  · by_cases hz : W S i u C = 0
    · simp [hz, hc]
    obtain ⟨L,loss,hL,hlo,hcst,hproj⟩ := h C hc hz
    have hh := protected_projection cut hw hn (S \ C) T k l G L hG hL ν hν good Q
      loss hlo hcst hproj
    rw [ite_eq_left hc]
    refine (mul_le_mul_of_nonneg_left hh (hw S i u C)).trans_eq ?_
    simp only [Finset.mul_sum, hc, ite_true]
    exact Finset.sum_congr rfl fun v _ => by ring
  · simp [hc]

noncomputable def tipMass (W : Law V) (S : Finset V) (i k : V)
    (P Q : Event V) (T : V → Finset V) (μ ν : V → ℝ) : ℝ :=
  ∑ u, ∑ v, μ u * ν v * two W S i u k v P (fun D => Q D ∧ Disjoint D (T u))

theorem second_cut (cut : VacantCut W Ψ Z) (hw : Positive W) (hn : Normalized W)
    (S : Finset V) (T : V → Finset V) (i k l : V) (G : ℝ) (hG : 0 ≤ G) (μ ν : V → ℝ)
    (hμ : ∀ u, 0 ≤ μ u) (hν : ∀ v, 0 ≤ ν v) (good P Q : Event V)
    (h : ∀ u, μ u ≠ 0 → ∀ C, P C → W S i u C ≠ 0 → SecondTest W (S \ C) (T u) k l G ν good Q) :
    (∑ u, μ u * two W S i u k l P (fun D => good D ∧ Disjoint D (T u))) ≤
      2 * G * tipMass W S i k P Q T μ ν := by
  unfold tipMass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  by_cases hu : μ u = 0
  · simp [hu]
  refine (mul_le_mul_of_nonneg_left (second_cut_at cut hw hn S (T u) i u k l G hG ν
    hν good P Q (h u hu)) (hμ u)).trans_eq ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

end IsingOrderedGap.AppAB4
