-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_B10Trace

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppBB10

/-! Finite paths on a graph of states. All histories start from a
specified state. The chronological index also includes unselected bands,
whose kernels can be taken equal to the identity. -/

namespace Path
variable {X : Type} {n : ℕ}

abbrev History (X : Type) (n : ℕ) := Fin (n + 1) → X
abbrev Kernel (X : Type) (n : ℕ) := Fin n → X → X → ℝ

noncomputable def weight (P : Kernel X n) (start : X) (a : History X n) : ℝ :=
  if a 0 = start then ∏ i : Fin n, P i (a i.castSucc) (a i.succ) else 0

def Markov [Fintype X] (P : Kernel X n) : Prop :=
  (∀ i x y, 0 ≤ P i x y) ∧ (∀ i x, (∑ y, P i x y) = 1)

noncomputable def reward (f : Fin n → X → X → ℝ) (a : History X n) : ℝ :=
  ∏ i : Fin n, f i (a i.castSucc) (a i.succ)

noncomputable def expect [Fintype X] (P : Kernel X n) (start : X)
    (f : History X n → ℝ) : ℝ :=
  ∑ a, weight P start a * f a

end Path

end IsingOrderedGap.AppBB10
