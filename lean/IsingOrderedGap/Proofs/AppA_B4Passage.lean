-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Assembly
public import IsingOrderedGap.Proofs.AppA_B4Bridge
public import IsingOrderedGap.Proofs.AppA_B4Separated

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppBB10

/-! Two separated bridges on an arbitrary extension of the interior
lattice. The comparison constants are uniform in the surviving set. -/

open IsingOrderedGap.AppAFull

namespace Plan
variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]

structure Passage (F : FiniteGraph V) (p q : Plan V) (x y a b u v u' v' : V)
    (X Y : Finset V) (β L : ℝ) (N : ℕ) (C A : ℝ) : Prop where
  first_in : ∀ D, p.P D → Disjoint D Y
  first_out : ∀ D, q.P D → Disjoint D Y
  second_in : ∀ D, p.second u D → Disjoint D X
  second_out : ∀ D, q.second u' D → Disjoint D X
  survival : ∀ S : Finset V, 1 / 2 ≤ intact (activeW F) S (X ∩ S) Y
  intact₁ : ∀ S : Finset V, X ⊆ S → x ∈ S → u ∈ S → a ∈ S → u' ∈ S →
    IntactTube (F.deleteVertices (Finset.univ \ S)) β L N C A x u a u'
  intact₂ : ∀ S : Finset V, Y ⊆ S → y ∈ S → v ∈ S → b ∈ S → v' ∈ S →
    IntactTube (F.deleteVertices (Finset.univ \ S)) β L N C A y v b v'

theorem Passage.channels {β L L' K H C A : ℝ} {R N : ℕ}
    {F : FiniteGraph V} {p q : Plan V} {x y a b u v u' v' : V}
    {X Y : Finset V} {ι : Site → Option V} {z : Site}
    (h : Passage F p q x y a b u v u' v' X Y β L N C A)
    (hrc : ∀ J : FiniteGraph V, Nonempty (RandomCurrentModel J))
    (hh : BridgeHarnack β L H) (hv : HuangTwoVisit)
    (hsep : BridgeSeparation β L' K)
    (hR : 1 ≤ R) (hscale : ((20 * R : ℕ) : ℝ) ≤ L')
    (hhom : IsHomogeneousInCube F ι β z (20 * R))
    (hp : ∀ D, p.P D → InnerArm ι z R D)
    (hp' : ∀ D, p.Q D → InnerArm ι z R D)
    (hq : ∀ D, q.P D → OuterArm ι z R D)
    (hq' : ∀ D, q.Q D → OuterArm ι z R D) :
    let g := intactBridgeConst H N C / K
    Channels (activeW F) p q x y a b u v u' v' X Y (g / A) (g / A) := by
  intro g
  have he : g / A = (intactBridgeConst H N C / A) / K := div_right_comm _ _ _
  rw [he]
  refine ⟨h.first_in,h.first_out,h.second_in,h.second_out,h.survival,?_,?_⟩
  · intro S hs
    exact hsep.bridge F S x u a u' p.P q.P hR hscale hhom hp hq
      (activeW_intact_bridge F hrc hh hv S x u a u' p.P q.P (h.intact₁ S hs))
  · intro S hs
    exact hsep.bridge F S y v b v' (p.second u) (q.second u') hR hscale hhom
      (fun D hD => hp' D hD.1) (fun D hD => hq' D hD.1)
      (activeW_intact_bridge F hrc hh hv S y v b v' (p.second u) (q.second u') (h.intact₂ S hs))

end Plan

end IsingOrderedGap.AppAB4
