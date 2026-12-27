-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Passage
public import IsingOrderedGap.Proofs.AppA_B4Survival
public import IsingOrderedGap.Proofs.AppA_B4Path
public import IsingOrderedGap.Proofs.AppA_B4Apply
import all IsingOrderedGap.Proofs.AppA_A6GhostBounds

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppBB10

open IsingOrderedGap.AppAFull

/-! Sufficient geometric data for both bridges. The separation radius
between the inner and outer arms can be much smaller than the radius
containing the paths. -/

namespace Plan

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Two paths from opposite ends to a common test cell. -/
def Spans (ι : Site → Option V) (z : Site) (R s N : ℕ) (X : Finset V)
    (x u a w : V) : Prop :=
  ∃ p q : ℕ → Site, ∃ n ≤ N, ∃ k ≤ N,
    CenterPath ι X z R s x u p n ∧ CenterPath ι X z R s a w q k ∧ p n = q k

/-- The channels have short covers, lie in the bulk and contain the
comparison cubes. Only the portions reachable by the opposite pair
of arms need be avoided. -/
structure Routes (p q : Plan V) (ι : Site → Option V) (z : Site) (R N : ℕ)
    (M K t₀ D : ℝ) (x y a b u v w t : V) (X Y : Finset V) : Prop where
  first_in : ∀ A, p.P A → Disjoint A Y
  first_out : ∀ A, q.P A → Disjoint A Y
  second_in : ∀ A, p.second u A → Disjoint A X
  second_out : ∀ A, q.second w A → Disjoint A X
  paths : ∃ s, 1 ≤ s ∧ s ≤ R ∧ (R : ℝ) ≤ D * s ∧
    Spans ι z R s N X x u a w ∧ Spans ι z R s N Y y v b t
  cover : ∃ (d : ℕ) (I J : Finset Site), 1 ≤ d ∧ t₀ ≤ (R : ℝ) / d ∧
    Covers ι z R d I X ∧ Covers ι z R d J Y ∧
    (I.card : ℝ) ≤ K * ((R : ℝ) / d) ∧ (J.card : ℝ) ≤ K * ((R : ℝ) / d) ∧
    ∀ i ∈ I, ∀ j ∈ J, (R : ℝ) ≤ M * supDist i j

structure Routed (p q : Plan V) (ι : Site → Option V) (z : Site) (R r N : ℕ)
    (M K t₀ D : ℝ) (x y a b : V) : Prop where
  p₁ : ∀ A, p.P A → InnerArm ι z r A
  p₂ : ∀ A, p.Q A → InnerArm ι z r A
  q₁ : ∀ A, q.P A → OuterArm ι z r A
  q₂ : ∀ A, q.Q A → OuterArm ι z r A
  tips : ∀ u v w t, p.μ u * p.ν v * q.μ w * q.ν t ≠ 0 →
    v ∉ p.tube u → t ∉ q.tube w →
    ∃ X Y, Routes p q ι z R N M K t₀ D x y a b u v w t X Y

variable {F : FiniteGraph V} {ι : Site → Option V} {z : Site}
variable {β L C : ℝ} {R s N : ℕ}

lemma Spans.intact {X S : Finset V} {x u a w : V}
    (h : Spans ι z R s N X x u a w) (hS : X ⊆ S)
    (hf : IsHomogeneousInCube F ι β z (20 * R)) (hscale : ((20 * R : ℕ) : ℝ) ≤ L)
    (hs : 1 ≤ s) (hsR : s ≤ R)
    (ht : ∀ c ∈ closedCube z (8 * R),
      BridgeTest F (embeddedUniform ι (bandCell c s)) C (criticalA R)) :
    IntactTube (F.deleteVertices (Finset.univ \ S)) β L (N + 1) C (criticalA R) x u a w := by
  obtain ⟨p,q,n,hn,k,hk,hp,hq,he⟩ := h
  exact IntactTube.of_centerPaths hf hscale hs hsR hn hk (hp.mono hS) (hq.mono hS) he
    (ht _ (hp.inside n le_rfl))

omit [DecidableEq V] in
private lemma inner_in {r : ℕ} {A : Finset V} (h : InnerArm ι z r A) :
    A ⊆ Finset.univ.filter (Within ι z (16 * r)) := by
  intro v hv
  obtain ⟨x,hx,he⟩ := h v hv
  have hdist := (mem_openCube_iff_supDist_lt z x (8 * r)).mp hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,
    (mem_closedCube_iff_supDist z x (16 * r)).mpr (by omega),he⟩

/-- A geometry-only criterion, with all constants chosen in the order
required to shrink the path radius after the initial separation. -/
theorem connections_of_routes {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hFold : HuangFoldAverage) (hVisit : HuangTwoVisit) {M K : ℝ} (hM : 1 ≤ M) (hK : 0 < K) :
    ∃ t₀ : ℝ, 1 ≤ t₀ ∧ ∀ (D : ℝ) (N : ℕ), ∃ cstar g : ℝ, 0 < cstar ∧ 0 < g ∧
      ∀ᶠ β in 𝓝[>] criticalCoupling,
        ∀ {W : Type} [Fintype W] [DecidableEq W] [LinearOrder W]
          (F : FiniteGraph W) (ι : Site → Option W) (z : Site) (R r : ℕ) (p q : Plan W)
          (x y a b : W),
          1 ≤ r → r ≤ R → ((20 * R : ℕ) : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ) →
          IsHomogeneousInCube F ι β z (20 * R) →
          Routed p q ι z R r N M K t₀ D x y a b →
          Connections F p q x y a b (criticalA R) g := by
  obtain ⟨c₁,t₀,h₁,ht₀,hsurv⟩ := survival_of_covers h hM hK
  obtain ⟨c₂,H,h₂,hH,hharn⟩ := bridgeHarnack_of_huang h hFold hVisit
  obtain ⟨c₃,c,h₃,_,hsep⟩ := bridgeSeparation_of_local h.upstream.local_est
  refine ⟨t₀,ht₀,?_⟩
  intro D N
  obtain ⟨c₄,B,h₄,hB,htest⟩ := bridgeTest_of_center h D
  refine ⟨min (min c₁ c₂) (min c₃ c₄),intactBridgeConst H (N+1) B / Real.exp (4*c),
    lt_min (lt_min h₁ h₂) (lt_min h₃ h₄),
    div_pos (intactBridgeConst_pos hH _ hB) (Real.exp_pos _),?_⟩
  filter_upwards [hsurv,hharn,hsep,htest] with β ha hb hc hd
  intro W _ _ _ F ι z R r p q x y a b hr hrR hscale hf hw
  have hN := Nat.cast_nonneg (α := ℝ) (firstExcessScale β δ)
  have h12 := hscale.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hN)
  have h34 := hscale.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hN)
  have ha' := h12.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hN)
  have hb' := h12.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hN)
  have hc' := h34.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hN)
  have hd' := h34.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hN)
  let A := Finset.univ.filter (Within ι z (16 * r))
  have houter (T : Finset W) (ht : OuterArm ι z r T) : T ⊆ Finset.univ \ A := by
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun he => ht v hv (Finset.mem_filter.mp he).2⟩
  refine ⟨A,Finset.univ \ A,Finset.disjoint_sdiff,fun _ h => inner_in (hw.p₁ _ h),
    fun _ h => inner_in (hw.p₂ _ h),fun _ h => houter _ (hw.q₁ _ h),
    fun _ h => houter _ (hw.q₂ _ h),?_⟩
  intro u v w t he hv ht
  obtain ⟨X,Y,hroutes⟩ := hw.tips u v w t he hv ht
  have h20 := Nat.mul_le_mul_left 20 hrR
  have hfr := isHomogeneousInCube_mono (by omega : 1 ≤ 20 * r)
    (AppA1Local261GProof.closedCube_mono z h20) hf
  refine ⟨X,Y,Passage.channels (β := β) (N := N+1) (C := B) ?_ exists_randomCurrentModel
    hb hVisit hc hr ((Nat.cast_le.mpr h20).trans hc') hfr hw.p₁ hw.p₂ hw.q₁ hw.q₂⟩
  obtain ⟨s,hs,hsR,hD,hp,hq⟩ := hroutes.paths
  have htst := fun w hw => hd F ι z R hd' hf w s hw hs hsR hD
  refine ⟨hroutes.first_in,hroutes.first_out,hroutes.second_in,hroutes.second_out,?_,
    fun _ hS _ _ _ _ => hp.intact hS hf hb' hs hsR htst,
    fun _ hS _ _ _ _ => hq.intact hS hf hb' hs hsR htst⟩
  obtain ⟨d,I,J,hd₁,hd₂,hx,hy,hi,hj,hsep'⟩ := hroutes.cover
  exact ha F ι z R d X Y I J hf ha' hd₁ hd₂ hx hy hi hj hsep'

end Plan
end IsingOrderedGap.AppAB4
