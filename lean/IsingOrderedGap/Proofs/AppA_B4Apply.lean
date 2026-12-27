-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Local
import all IsingOrderedGap.Proofs.AppA_JoiningTools
import all IsingOrderedGap.Proofs.AppA2_OrderPropA14

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppBB10

open IsingOrderedGap.AppAFull

/-! Concentric bands with the retained endpoints on a specified side.
The first component must stay far enough from the second band. -/

variable {V : Type} [Fintype V] [DecidableEq V]
variable {F : FiniteGraph V} {ι : Site → Option V} {z : Site}
variable {β Δ H K s G ν : ℝ} {m n L L₀ : ℕ} {b : Bool}

/-- The vertices beyond the permitted range for the retained arm. -/
noncomputable def forbidden (ι : Site → Option V) (z : Site) (m L : ℕ) (b : Bool) : Finset V :=
  Finset.univ.filter fun v => if b then ¬ Within ι z (L * m) v else Within ι z (m / L) v

omit [DecidableEq V] in
lemma forbidden_far : FarExclusion ι z m L b (forbidden ι z m L b) :=
  fun _ hv => (Finset.mem_filter.mp hv).2

omit [DecidableEq V] in
lemma stays_inside {C : Finset V} (hc : avoid (forbidden ι z m L true) C) :
    ∀ v ∈ C, Within ι z (L * m) v := by
  intro v hv
  by_contra hh
  exact Finset.disjoint_left.mp hc hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using hh⟩)

omit [DecidableEq V] in
lemma stays_outside {C : Finset V} (hc : avoid (forbidden ι z m L false) C) :
    ∀ v ∈ C, ¬ Within ι z (m / L) v := by
  intro v hv hh
  exact Finset.disjoint_left.mp hc hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using hh⟩)

def BandGap (m n L : ℕ) (b : Bool) : Prop :=
  if b then L * m ≤ n else 8 * n ≤ m / L

lemma clear_of_gap {C : Finset V} (hn : 1 ≤ n) (hgap : BandGap m n L b)
    (hf : IsHomogeneousInCube F ι β z (confineRadius n L b)) (hL : 30 ≤ L)
    (hc : avoid (forbidden ι z m L b) C) : ClearBand ι z n C := by
  intro y hy q hq
  obtain ⟨v,hv,he⟩ := hq
  obtain ⟨hy₁,hy₂⟩ := (bandSet_nonempty_and_dist z hn).2 y hy
  by_contra! hbad
  have h₀ := AppA2OrderPropA14.supDist_triangle q y z
  rw [AppA2OrderPropA14.supDist_symm q y] at h₀
  have hq' := (AppA2OrderPropA14.mem_closedCube_iff_supDist z q (7*n)).mpr (by omega)
  cases b
  · change 8 * n ≤ m / L at hgap
    exact stays_outside hc v hv ⟨q, AppA1Local261GProof.closedCube_mono z (by omega) hq',he⟩
  · change L * m ≤ n at hgap
    obtain ⟨p,hp,he'⟩ := stays_inside hc v hv
    have hnL := Nat.mul_le_mul_right n hL
    have hqp := hf.emb_inj q (AppA1Local261GProof.closedCube_mono z
      (by simp only [confineRadius,ite_true]; omega) hq') p
      (AppA1Local261GProof.closedCube_mono z (by simp only [confineRadius,ite_true]; omega) hp)
      (he.trans he'.symm)
    subst p
    have hqz := (AppA2OrderPropA14.mem_closedCube_iff_supDist z q _).mp hp
    have := AppA2OrderPropA14.supDist_triangle y q z
    omega

structure ScaleOK (F : FiniteGraph V) (ι : Site → Option V) (z : Site)
    (β H : ℝ) (m L : ℕ) (b : Bool) : Prop where
  positive : 1 ≤ m
  ratio : 30 ≤ L
  small : b = false → L ≤ m
  bound : (confineRadius m L b : ℝ) ≤ H
  hom : IsHomogeneousInCube F ι β z (confineRadius m L b)

lemma ScaleOK.mass (h : ScaleOK F ι z β H m L b) :
    ∑ u, embeddedUniform ι (bandSet z m) u = 1 := by
  have hr : 6 * m ≤ confineRadius m L b := by
    unfold confineRadius
    split
    · exact Nat.mul_le_mul_right m ((by decide : 6 ≤ 30).trans h.ratio)
    · omega
  exact embeddedUniform_sum_eq_one ι _ (bandSet_nonempty_and_dist z h.positive).1 fun q hq =>
    h.hom.emb_some q (AppA1Local261GProof.closedCube_mono z hr (Finset.sdiff_subset hq))

noncomputable def bandPlan (h₁ : ScaleOK F ι z β H m L b) (h₂ : ScaleOK F ι z β H n L b)
    (T : V → Finset V) {R : ℝ} (hR : 0 ≤ R) : Plan V where
  μ := embeddedUniform ι (bandSet z m)
  ν := embeddedUniform ι (bandSet z n)
  μ_nn := embeddedUniform_nonneg _ _
  ν_nn := embeddedUniform_nonneg _ _
  μ_one := h₁.mass
  ν_one := h₂.mass
  P := avoid (forbidden ι z m L b)
  Q := avoid (forbidden ι z n L b)
  tube := T
  density := R
  density_nn := hR

def RowBound (J : FiniteGraph V) (ι : Site → Option V) (z : Site) (m : ℕ)
    (R : ℝ) (i : V) : Prop :=
  let μ := embeddedUniform ι (bandSet z m)
  ∀ v, μ v ≠ 0 → J.pair i v ≤ R * Row J i μ

def Eligible (F : FiniteGraph V) (ι : Site → Option V) (z : Site) (m n : ℕ)
    (ν K R : ℝ) (i : V) : Event V := fun D =>
  let J := F.deleteVertices D
  bandLoss F J ι z m ν ≤ K ∧ bandLoss F J ι z n ν ≤ K ∧ RowBound J ι z m R i

variable [LinearOrder V]

lemma RowBound.active {D : Finset V} {R : ℝ} {i : V}
    (h : RowBound (F.deleteVertices D) ι z m R i) :
    let S := Finset.univ \ D
    let μ := embeddedUniform ι (bandSet z m)
    ∀ v, μ v ≠ 0 → arm (activeW F) S i v (all V) ≤
      R * (∑ u, μ u * arm (activeW F) S i u (all V)) := by
  intro S μ v hv
  by_cases hi : i ∈ S
  · rw [arm_all_row_eq F S i hi μ, arm_all, activeW_sum_eq_pairDeleted F exists_randomCurrentModel]
    unfold S
    rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ D)]
    refine le_trans ?_ (h v hv)
    unfold FiniteGraph.pairDeleted
    split
    · exact fg_pair_nonneg _ _ _
    · exact le_rfl
  · simp [arm,activeW,hi]

/-- A single label in either orientation. The two loss tests and just
one density test are enough. No regularity of the new components is
required after their creation. -/
theorem LocalCuts.at_bands {E : ℝ} (hl : LocalCuts β H Δ K s G L₀)
    (h : CriticalTheoryInputs Δ E) (hG : 0 < G)
    (h₁ : ScaleOK F ι z β H m L b) (h₂ : ScaleOK F ι z β H n L b)
    (hL : L₀ ≤ L) (hgap : BandGap m n L b) (hν : ν ≤ 5 * protectedBandExponent Δ)
    {T : V → Finset V} {R π : ℝ} (hR : 0 ≤ R)
    (hs : ∀ u, embeddedUniform ι (bandSet z m) u ≠ 0 → SurfaceBound ι z n (T u) s)
    {i k j l : V} (hi : OnBandSide ι z m i b) (hj : OnBandSide ι z m j (!b))
    (hk : OnBandSide ι z n k b) (ht : OnBandSide ι z n l (!b))
    (hcost : G * gamma F ι z m j * (2 * (G * gamma F ι z n l)) ≤ π) :
    (bandPlan h₁ h₂ T hR).CutAt (activeW F) Finset.univ i k j l
      (Eligible F ι z m n ν K R i) π := by
  have hf := hl F ι z m L _ i j b ν h₁.positive hL h₁.small h₁.bound h₁.hom hi hj forbidden_far hν
  have hg := hl F ι z n L _ k l b ν h₂.positive hL h₂.small h₂.bound h₂.hom hk ht forbidden_far hν
  refine ⟨_,_,mul_nonneg hG.le (gamma_nn h _ _ _ _ _),
    mul_nonneg hG.le (gamma_nn h _ _ _ _ _),hcost,?_,?_⟩
  · intro D hd _
    obtain ⟨ha,hb⟩ := hf.1 D hd.1
    exact ⟨ha,hb.2,hd.2.2.active⟩
  · intro u hu C hc _
    exact hg.2 C (T u) (clear_of_gap h₂.positive hgap h₂.hom h₂.ratio hc)
      (hs u hu) _ (fun _ hd => hd.2.1)

end IsingOrderedGap.AppAB4
