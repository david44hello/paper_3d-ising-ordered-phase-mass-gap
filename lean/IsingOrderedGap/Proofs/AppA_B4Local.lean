-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Cost
public import IsingOrderedGap.Proofs.AppA_B4Neighbor
public import IsingOrderedGap.Proofs.AppA_B4TwoCuts

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppBB10

open IsingOrderedGap.AppAFull

/-! Both endpoint changes with one choice of constants. In particular,
the radius ratio and the penalty are fixed before the tube width. -/

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def gamma (F : FiniteGraph V) (ι : Site → Option V) (z : Site) (m : ℕ) (j : V) : ℝ :=
  Row F j (embeddedUniform ι (bandSet z m)) / criticalA m

lemma gamma_nn {Δ E : ℝ} (h : CriticalTheoryInputs Δ E)
    (F : FiniteGraph V) (ι : Site → Option V) (z : Site) (m : ℕ) (j : V) :
    0 ≤ gamma F ι z m j :=
  div_nonneg (Row.nonneg F j (embeddedUniform_nonneg _ _)) (h.criticalA_pos _).le

def LocalCuts (β H Δ K s G : ℝ) (L₀ : ℕ) : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] [LinearOrder W]
    (F : FiniteGraph W) (ι : Site → Option W) (z : Site) (m L : ℕ) (P : Finset W)
    (i j : W) (inner : Bool) (ν : ℝ),
    1 ≤ m → L₀ ≤ L → (inner = false → L ≤ m) →
    (confineRadius m L inner : ℝ) ≤ H →
    IsHomogeneousInCube F ι β z (confineRadius m L inner) →
    OnBandSide ι z m i inner → OnBandSide ι z m j (!inner) →
    FarExclusion ι z m L inner P → ν ≤ 5 * protectedBandExponent Δ →
    let ok := fun D => bandLoss F (F.deleteVertices D) ι z m ν ≤ K
    let Vm := embeddedUniform ι (bandSet z m)
    let g := G * gamma F ι z m j
    (∀ D, ok D →
      let S := Finset.univ \ D
      arm (activeW F) S i j (all W) ≤ g * (∑ u, Vm u * arm (activeW F) S i u (all W)) ∧
      ConfinedArm (activeW F) S i Vm P) ∧
    (∀ C T, ClearBand ι z m C → SurfaceBound ι z m T s →
      ∀ good : Event W, (∀ D, good D → ok D) →
        SecondTest (activeW F) (Finset.univ \ C) T i j g Vm good (avoid P))

private lemma radius_ge_twenty {m L : ℕ} {inner : Bool} (hL : 30 ≤ L) :
    20 * m ≤ confineRadius m L inner := by
  unfold confineRadius
  split
  · exact Nat.mul_le_mul_right _ (by omega)
  · omega

private lemma avoid_le_all {W : Law V} (hw : Positive W) (S P : Finset V) (i j : V) :
    arm W S i j (avoid P) ≤ arm W S i j (all V) :=
  (le_add_of_nonneg_left (arm_nn hw S i j (hits P))).trans_eq (arm_hits_add_avoid W S P i j)

/-- The two bounds are derived for the entangled finite-graph law. All
loss tests refer to the graph with only the *original* opposite arm removed. -/
theorem local_cuts {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hpos : HuangPositivePrediction) (hvisit : HuangVisitMoments) :
    ∃ cstar : ℝ, 0 < cstar ∧ ∀ K s : ℝ, 1 ≤ K →
      ∃ (G : ℝ) (L₀ : ℕ), 0 < G ∧ 30 ≤ L₀ ∧
        ∀ᶠ β in 𝓝[>] criticalCoupling,
          LocalCuts β (cstar * (firstExcessScale β δ : ℝ)) Δ K s G L₀ := by
  obtain ⟨ca,hca,ha⟩ := arm_confined_of_loss h hpos hvisit
  obtain ⟨cb,hcb,hb⟩ := second_cost h
  obtain ⟨cc,p,C,hcc,_,hC,hc⟩ := protected_arm_projection h hpos hvisit
  obtain ⟨D,hD,hDcmp⟩ := protectedBandLoss_le_bandLoss h
  refine ⟨min ca (min cb cc),lt_min hca (lt_min hcb hcc),?_⟩
  intro K s hK
  obtain ⟨L₁,hL₁,h₁⟩ := ha K hK
  obtain ⟨B,A,hB,hA,h₂⟩ := hb s
  let Y := max D A * K + 2 * B
  have h₀ : 1 ≤ max D A * K := one_le_mul_of_one_le_of_one_le (hD.trans (le_max_left _ _)) hK
  have hY : 0 < Y := by unfold Y; linarith only [h₀,hB]
  have hY₁ : 1 ≤ 2 * Y := by unfold Y; linarith only [h₀,hB]
  obtain ⟨L₂,hL₂,h₃⟩ := hc (2 * Y) hY₁
  let G := C * (2 * Y) ^ p
  have hG : 0 < G := mul_pos (zero_lt_one.trans_le hC) (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨G,max L₁ L₂,hG,hL₁.trans (le_max_left _ _),?_⟩
  filter_upwards [h₁,h₂,h₃] with β hf₁ hf₂ hf₃
  intro W _ _ _ F ι z m L P i j inner ν hm hL hLm hscale hf hi hj hP hν ok Vm g
  have hL' := (le_max_left _ _).trans hL
  have hL'' := (le_max_right _ _).trans hL
  have h20 : 20 * m ≤ confineRadius m L inner := radius_ge_twenty (hL₁.trans hL')
  have hf20 := isHomogeneousInCube_mono (by omega : 1 ≤ 20 * m)
    (AppA1Local261GProof.closedCube_mono z h20) hf
  have hN := Nat.cast_nonneg (α := ℝ) (firstExcessScale β δ)
  have ha' := hscale.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hN)
  have hbc' := hscale.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hN)
  have hb' := (Nat.cast_le.mpr h20 : ((20*m : ℕ) : ℝ) ≤ _).trans
    (hbc'.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hN))
  have hc' := hbc'.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hN)
  have hproj (S T : Finset W) (hT : ∀ a ∈ T, ∀ b, (F.deleteVertices (Finset.univ \ S)).J a b = 0)
      (hcost : activeLoss F ι z m T Δ S ≤ 2 * Y) :
      arm (activeW F) S i j (all W) ≤ g * ∑ v, Vm v * arm (activeW F) S i v (avoid P) := by
    have he := hf₃ F S P T ι z m L i j inner hm hL'' hLm hc' hf hi hj hP hT hcost
    unfold g G gamma Row
    rw [← mul_div_assoc]
    exact he
  constructor
  · intro D' hgood S
    refine ⟨?_,hf₁ F D' P ι z m L i inner ν hm hL' hLm ha' hf hi hP hν hgood⟩
    have hcost : activeLoss F ι z m ∅ Δ S ≤ 2 * Y := by
      unfold activeLoss S
      rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ D')]
      refine (hDcmp F _ ι z m ∅ ν hm (active_sub _ _) hν).trans
        ((mul_le_mul_of_nonneg_left hgood (zero_le_one.trans hD)).trans ?_)
      have hn := mul_le_mul_of_nonneg_right (le_max_left D A) (zero_le_one.trans hK)
      unfold Y
      linarith only [hn,h₀,hB]
    refine (hproj S ∅ (by simp) hcost).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun v _ => ?_) (mul_nonneg hG.le (gamma_nn h.critical _ _ _ _ _)))
    exact mul_le_mul_of_nonneg_left (avoid_le_all (activeW_nonneg F exists_randomCurrentModel)
      S P i v) (embeddedUniform_nonneg _ _ v)
  · intro C' T hclear hs good hh
    refine ⟨Y,activeLoss F ι z m T Δ,hY,fun U => zero_le_one.trans (activeLoss_ge h.critical
      F ι z m T U),?_,fun U he => hproj U T (eraseProb_isolates F he)⟩
    intro D' hd _ _
    refine (hf₂ F ι z m hm hb' hf20 T C' D' hs hclear ν hν).trans ?_
    exact add_le_add (le_trans (mul_le_mul_of_nonneg_left (hh D' hd) (zero_le_one.trans hA))
      (mul_le_mul_of_nonneg_right (le_max_right D A) (zero_le_one.trans hK))) le_rfl

end IsingOrderedGap.AppAB4
