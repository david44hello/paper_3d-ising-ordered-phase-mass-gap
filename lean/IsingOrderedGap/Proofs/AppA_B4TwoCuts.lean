-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4FirstCut
public import IsingOrderedGap.Proofs.AppA_B4Second

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppBB10

/-! The two successive endpoint changes at a fixed label. The two
probabilities on tips, confinement events and reserved tubes are common
to all labels in one family. -/

structure Plan (V : Type) [Fintype V] where
  μ : V → ℝ
  ν : V → ℝ
  μ_nn : ∀ u, 0 ≤ μ u
  ν_nn : ∀ v, 0 ≤ ν v
  μ_one : ∑ u, μ u = 1
  ν_one : ∑ v, ν v = 1
  P : Event V
  Q : Event V
  tube : V → Finset V
  density : ℝ
  density_nn : 0 ≤ density

variable {V : Type} [Fintype V] [DecidableEq V]
variable {W : Law V} {Ψ : V → V → Finset V → ℝ} {Z : Finset V → ℝ}

namespace Plan
noncomputable section
variable (p : Plan V)

def tip (W : Law V) (S : Finset V) (i k u v : V) : ℝ :=
  two W S i u k v p.P (fun D => p.Q D ∧ Disjoint D (p.tube u))

def tips (W : Law V) (S : Finset V) (i k : V) :=
  tipMass W S i k p.P p.Q p.tube p.μ p.ν

def retained (W : Law V) (S : Finset V) (i k j l : V) (good : Event V) : ℝ :=
  9 / 10 * two W S i j k l (all V) good -
    p.density * (∑ u, p.μ u * two W S i j k l (all V) (fun D => ¬ Disjoint D (p.tube u)))

/-- Pointwise prerequisites for the endpoint changes. The random
component D is the one exposed first, from k to l. -/
def CutAt (W : Law V) (S : Finset V) (i k j l : V) (good : Event V) (penalty : ℝ) : Prop :=
  ∃ G₁ G₂ : ℝ, 0 ≤ G₁ ∧ 0 ≤ G₂ ∧ G₁ * (2 * G₂) ≤ penalty ∧
    (∀ D, good D → 0 < W S k l D →
      let h := ∑ u, p.μ u * arm W (S \ D) i u (all V)
      arm W (S \ D) i j (all V) ≤ G₁ * h ∧
      9 / 10 * h ≤ (∑ u, p.μ u * arm W (S \ D) i u p.P) ∧
      ∀ u, p.μ u ≠ 0 → arm W (S \ D) i u (all V) ≤ p.density * h) ∧
    (∀ u, p.μ u ≠ 0 → ∀ C, p.P C → W S i u C ≠ 0 →
      SecondTest W (S \ C) (p.tube u) k l G₂ p.ν good p.Q)

theorem cut_bound (cut : VacantCut W Ψ Z) (hw : Positive W) (hn : Normalized W)
    {S : Finset V} {i k j l : V} {good : Event V} {penalty : ℝ}
    (h : p.CutAt W S i k j l good penalty) :
    p.retained W S i k j l good ≤ penalty * p.tips W S i k := by
  obtain ⟨G₁,G₂,h₁,h₂,hpen,hfirst,hsecond⟩ := h
  have hf := first_cut cut hw S i j k l p.μ good p.P p.tube G₁ p.density
    p.μ_nn h₁ p.density_nn hfirst
  have hs := second_cut cut hw hn S p.tube i k l G₂ h₂ p.μ p.ν p.μ_nn p.ν_nn
    good p.P p.Q hsecond
  have hnn : 0 ≤ p.tips W S i k := Finset.sum_nonneg fun u _ =>
    Finset.sum_nonneg fun v _ => mul_nonneg (mul_nonneg (p.μ_nn u) (p.ν_nn v))
      (two_nn hw _ _ _ _ _ _ _)
  exact (hf.trans (mul_le_mul_of_nonneg_left hs h₁)).trans
    ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hpen hnn))

end
end Plan

end IsingOrderedGap.AppAB4
