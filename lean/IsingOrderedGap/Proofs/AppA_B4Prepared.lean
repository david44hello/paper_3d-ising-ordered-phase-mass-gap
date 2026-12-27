-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Charge
public import IsingOrderedGap.Proofs.AppA_B4ComputePlans
public import IsingOrderedGap.Proofs.AppA_B4Deficit
public import IsingOrderedGap.Proofs.AppA_B4Fit

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppBB10

open IsingOrderedGap.AppAFull

/-! Common data at a proposed scale, constructed before selecting
the band. The bounds are uniform in all labels in the two families. -/

variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]

structure Prepared (F : FiniteGraph V) (ι : Site → Option V) (z : Site)
    (m₀ r m n N R : ℕ) (ν K R₀ C p q c g : ℝ) (P Q : Plan V) : Prop where
  dens₁ : P.density = R₀
  dens₂ : Q.density = R₀
  cov₁ : ∀ u, P.μ u ≠ 0 → Covered ι z m R C p q (P.tube u)
  cov₂ : ∀ u, Q.μ u ≠ 0 → Covered ι z m R C p q (Q.tube u)
  cut₁ : ∀ x y a b, Within ι z m₀ x → Within ι z m₀ y →
    Within ι z (2*r) a → ¬ Within ι z (r/4) a → Within ι z (2*r) b → ¬ Within ι z (r/4) b →
    P.CutAt (activeW F) univ x y a b (Eligible F ι z m n ν K R₀ x)
      (c * (criticalA r / criticalA R) ^ 2)
  cut₂ : ∀ x y a b, Within ι z m₀ x → Within ι z m₀ y →
    ¬ Within ι z (2*r) a → ¬ Within ι z (2*r) b →
    Q.CutAt (activeW F) univ a b x y (Eligible F ι z R N ν K R₀ a) c
  conn : ∀ x y a b, Within ι z m₀ x → Within ι z m₀ y →
    ¬ Within ι z (2*r) a → ¬ Within ι z (2*r) b →
    Plan.Connections F P Q x y a b (criticalA R) g

def ConnectAt (β H M t₀ D g : ℝ) (N : ℕ) : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] [LinearOrder W]
    (F : FiniteGraph W) (ι : Site → Option W) (z : Site) (R r : ℕ) (p q : Plan W)
    (x y a b : W),
    1 ≤ r → r ≤ R → ((20 * R : ℕ) : ℝ) ≤ H → IsHomogeneousInCube F ι β z (20 * R) →
    Plan.Routed p q ι z R r N M 1000 t₀ D x y a b →
    Plan.Connections F p q x y a b (criticalA R) g

def RegularAt (F : FiniteGraph V) (ι : Site → Option V) (z : Site) (m₀ n : ℕ)
    (ν A B C K R : ℝ) : Prop :=
  ∀ (i : V) (b : Bool) (D : Finset V),
    (∀ j < n, OnBandSide ι z (windowScale m₀ j) i b) →
    Fit F ι z (windowScale m₀) n ν A B C i D →
    (((Finset.range n).filter fun j =>
      Defect F ι z (windowScale m₀ j) ν K R i D).card : ℝ) ≤ (n : ℝ) / 64

end IsingOrderedGap.AppAB4
