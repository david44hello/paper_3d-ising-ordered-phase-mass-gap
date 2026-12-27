-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Recombine
public import IsingOrderedGap.Proofs.AppA_B4TwoCuts
public import IsingOrderedGap.Proofs.AppA_B4Averaging
public import IsingOrderedGap.Proofs.AppA_B4Reverse
public import IsingOrderedGap.Proofs.AppA_B4SplitArm

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppBB10

/-! The two bridges at fixed tips. The inner and outer components live
in disjoint regions. No constants are lost in the final comparison
between the four-component weight and the product of the two sides. -/

namespace Plan
variable {V : Type} [Fintype V] [DecidableEq V]

def second (p : Plan V) (u : V) : Event V :=
  fun D => p.Q D ∧ Disjoint D (p.tube u)

/-- Conditions on two bridge neighborhoods X, Y at a fixed quadruple of tips.
The first comparison is applied after erasing Y and the second after
exposing a component that misses Y. -/
structure Channels (W : Law V) (p q : Plan V) (x y a b u v u' v' : V)
    (X Y : Finset V) (c d : ℝ) : Prop where
  first_in : ∀ C, p.P C → Disjoint C Y
  first_out : ∀ C, q.P C → Disjoint C Y
  second_in : ∀ D, p.second u D → Disjoint D X
  second_out : ∀ D, q.second u' D → Disjoint D X
  survival : ∀ S : Finset V, 1 / 2 ≤ intact W S (X ∩ S) Y
  bridge₁ : ∀ S : Finset V, X ⊆ S →
    c * two W S x u a u' p.P q.P ≤ arm W S x a (all V)
  bridge₂ : ∀ S : Finset V, Y ⊆ S →
    d * two W S y v b v' (p.second u) (q.second u') ≤ arm W S y b (all V)

variable [LinearOrder V] (F : FiniteGraph V)
    (hrc : ∀ J : FiniteGraph V, Nonempty (RandomCurrentModel J))

include hrc in
/-- Once the neighborhoods are available, the restriction on first
components is removed by the vacuum erasure identity. -/
theorem fixed_tips {p q : Plan V} {x y a b u v u' v' : V}
    {X Y A B : Finset V} {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hsep : Disjoint A B)
    (hp : ∀ C, p.P C → C ⊆ A) (hp' : ∀ C, p.Q C → C ⊆ A)
    (hq : ∀ C, q.P C → C ⊆ B) (hq' : ∀ C, q.Q C → C ⊆ B)
    (h : Channels (activeW F) p q x y a b u v u' v' X Y c d) :
    c / 2 * d * (p.tip (activeW F) Finset.univ x y u v *
      q.tip (activeW F) Finset.univ a b u' v') ≤
        two (activeW F) Finset.univ x a y b (all V) (all V) := by
  have hw : Positive (activeW F) := activeW_nonneg F hrc
  have hn : Normalized (activeW F) := activeW_vacuum_sum F hrc
  have cut := activeW_vacantCut F
  rw [← mul_one (c / 2 * d)]
  refine recombine cut hw Finset.univ x y a b u v u' v' p.P (p.second u) q.P
    (q.second u') (avoid Y) (c / 2) d 1 (by positivity) hd zero_le_one ?_ ?_ ?_
  · intro C hC _
    exact h.bridge₂ _ (fun z hz =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,Finset.disjoint_right.mp hC hz⟩)
  · intro D D' hD hD' _
    refine reverse_bridge cut hw hn _ X Y x a u u' p.P q.P c hc
      h.first_in h.first_out ?_ (fun T _ => h.bridge₁ T)
    intro C C' _ _ _
    let R := (((Finset.univ \ D) \ D') \ C) \ C'
    have heq : X \ (C ∪ C') = X ∩ R := by
      ext z
      by_cases hz : z ∈ X
      · have hnD := Finset.disjoint_right.mp (h.second_in D hD) hz
        have hnD' := Finset.disjoint_right.mp (h.second_out D' hD') hz
        simp [R, hz, hnD, hnD', not_or]
      · simp [hz]
    rw [heq]
    exact h.survival _
  · exact activeW_separate_pairs F _ x y a b u v u' v' hsep hp
      (fun D hD => hp' D hD.1) hq (fun D hD => hq' D hD.1)

end Plan

end IsingOrderedGap.AppAB4
