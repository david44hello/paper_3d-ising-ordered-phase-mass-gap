-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4TubeLoss
public import IsingOrderedGap.Proofs.AppA_B4Confined

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppBB10

open IsingOrderedGap.AppAFull

/-! Bounds for the second change of endpoint. The first component C
is deleted deterministically. Compare it to a sweep through C, which
loses at least as much. A second sweep protects the tube T. For both
estimates the loss is summed on the same grid, omitting only cells
contained in T. -/

variable {V : Type} [Fintype V] [DecidableEq V]

def SurfaceBound (ι : Site → Option V) (z : Site) (m : ℕ) (T : Finset V) (s : ℝ) : Prop :=
  ∀ r, 1 ≤ r → r ≤ 2 * m →
    ((tubeBoundaryLayer (fun t => ∃ v ∈ T, ι t = some v) z m r).card : ℝ) ≤ s * (m : ℝ)^2 * r

def ClearBand (ι : Site → Option V) (z : Site) (m : ℕ) (C : Finset V) : Prop :=
  ∀ y ∈ bandSet z m, TubeClear ι C y m

noncomputable def activeLoss (F : FiniteGraph V) (ι : Site → Option V)
    (z : Site) (m : ℕ) (T : Finset V) (Δ : ℝ) (U : Finset V) : ℝ :=
  protectedBandLoss F (F.deleteVertices (Finset.univ \ U)) ι z m T (protectedBandExponent Δ)

lemma active_sub (F : FiniteGraph V) (D : Finset V) : (F.deleteVertices D).IsSubgraph F := by
  intro x y
  simp only [FiniteGraph.deleteVertices]
  split
  · exact F.nonneg x y
  · exact le_rfl

lemma activeLoss_ge {Δ E : ℝ} (h : CriticalTheoryInputs Δ E)
    (F : FiniteGraph V) (ι : Site → Option V) (z : Site) (m : ℕ) (T U : Finset V) :
    1 ≤ activeLoss F ι z m T Δ U :=
  one_le_protectedBandLoss (active_sub F _) h.criticalA_pos ι z m T _

theorem hitBound : TubeHitBound := fun F S T i j => arm_hits_le_pin_mul F S T i j

private lemma erase_cost_lower [LinearOrder V] {Δ E : ℝ} (h : CriticalTheoryInputs Δ E)
    (F : FiniteGraph V) (ι : Site → Option V) (z : Site) (m : ℕ) (T C S : Finset V) :
    let K := activeLoss F ι z m T Δ
    K (S \ C) ≤ ∑ R, eraseProb (activeW F) C S R * K R := by
  intro K
  have hn := activeW_vacuum_sum F exists_randomCurrentModel
  have hw := activeW_nonneg F exists_randomCurrentModel
  calc
    _ = ∑ R, eraseProb (activeW F) C S R * K (S \ C) := by rw [← Finset.sum_mul, erase_sum hn, one_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun R _ => ?_
      by_cases hz : eraseProb (activeW F) C S R = 0
      · rw [hz,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (protectedBandLoss_active_anti h.criticalA_pos F ι z m T _
        (eraseProb_subset_sdiff (activeW_vacantCut F) hw hn hz)) (erase_nn hw _ _ _)

/-- The same cost constant works when erasing a set far from the band
and when erasing the protected set itself. -/
theorem sweep_cost {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) :
    ∃ cstar : ℝ, 0 < cstar ∧ ∀ s : ℝ, ∃ B : ℝ, 1 ≤ B ∧
      ∀ᶠ β in 𝓝[>] criticalCoupling,
        ∀ {W : Type} [Fintype W] [DecidableEq W] [LinearOrder W]
          (F : FiniteGraph W) (ι : Site → Option W) (z : Site) (m : ℕ),
          1 ≤ m → ((20*m : ℕ) : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ) →
          IsHomogeneousInCube F ι β z (20*m) →
          ∀ T : Finset W, SurfaceBound ι z m T s →
          let K := activeLoss F ι z m T Δ
          ∀ S C : Finset W, (C = T ∨ ClearBand ι z m C) →
            (∑ U, eraseProb (activeW F) C S U * K U) ≤ K S + B := by
  obtain ⟨cstar,a,hc,ha,hev⟩ := tubeLoss_grid_bounds h hitBound
  refine ⟨cstar,hc,?_⟩
  intro s
  obtain ⟨B,hB,hsurf⟩ := exists_protectedBandLoss_increment_bound h.critical ha.le
    (protectedBandExponent_pos h) s
  refine ⟨B,hB,hev.mono fun β hβ => ?_⟩
  intro W _ _ _ F ι z m hm hscale hf T hs K S C hC
  have hgrid := hβ F ι z m hm hscale hf C S m le_rfl
  have hinc : (∑ U, eraseProb (activeW F) C S U * (K U - K S)) ≤ B := by
    refine hsurf F (F.deleteVertices (Finset.univ \ S))
      (fun U => F.deleteVertices (Finset.univ \ U)) (eraseProb (activeW F) C S)
      ι z m T hm hs ?_ ?_
    · intro u hu _ x hx
      exact (expectedBandCellLoss_le_tubeCellLoss F C S ι u x).trans
        (hgrid u hu x (Finset.mem_filter.mp hx).1).1
    · intro u d hu hud hdm x hx hclear
      have hx' := (Finset.mem_filter.mp hx).1
      refine (expectedBandCellLoss_le_tubeCellLoss F C S ι u x).trans
        ((hgrid u hu x hx').2 d (hu.trans hud) hdm ?_)
      rcases hC with rfl|hfar
      · exact hclear
      · exact fun y hy q hq => hdm.trans (hfar y ((Finset.mem_filter.mp hx').2.2 hy) q hq)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    erase_sum (activeW_vacuum_sum F exists_randomCurrentModel), one_mul] at hinc
  exact sub_le_iff_le_add'.mp hinc

/-- Starting from the original loss after exposing D, pay one constant
for C and one for the tube. Restoring D costs nothing. -/
theorem second_cost {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) :
    ∃ cstar : ℝ, 0 < cstar ∧ ∀ s : ℝ, ∃ B A : ℝ, 1 ≤ B ∧ 1 ≤ A ∧
      ∀ᶠ β in 𝓝[>] criticalCoupling,
        ∀ {W : Type} [Fintype W] [DecidableEq W] [LinearOrder W]
          (F : FiniteGraph W) (ι : Site → Option W) (z : Site) (m : ℕ),
          1 ≤ m → ((20*m : ℕ) : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ) →
          IsHomogeneousInCube F ι β z (20*m) →
          ∀ T C D : Finset W, SurfaceBound ι z m T s → ClearBand ι z m C →
          ∀ ν : ℝ, ν ≤ 5 * protectedBandExponent Δ →
            (∑ R, eraseProb (activeW F) T ((Finset.univ \ C) \ D) R *
               activeLoss F ι z m T Δ (R ∪ D)) ≤
            A * bandLoss F (F.deleteVertices D) ι z m ν + 2 * B := by
  obtain ⟨c,hc,hcst⟩ := sweep_cost h
  obtain ⟨A,hA,hcmp⟩ := protectedBandLoss_le_bandLoss h
  refine ⟨c,hc,?_⟩
  intro s
  obtain ⟨B,hB,hcost⟩ := hcst s
  refine ⟨B,A,hB,hA,hcost.mono fun β hβ => ?_⟩
  intro W _ _ _ F ι z m hm hscale hf T C D hs hclear ν hν
  let K := activeLoss F ι z m T Δ
  let S := Finset.univ \ D
  have he : (Finset.univ \ C) \ D = S \ C := by ext; simp [S]; tauto
  rw [he]
  have h₀ : K S ≤ A * bandLoss F (F.deleteVertices D) ι z m ν := by
    unfold K activeLoss S
    rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ D)]
    exact hcmp F _ ι z m T ν hm (active_sub _ _) hν
  have h₁ := (erase_cost_lower h.critical F ι z m T C S).trans
    (hβ F ι z m hm hscale hf T hs S C (.inr hclear))
  have h₂ := hβ F ι z m hm hscale hf T hs (S \ C) T (.inl rfl)
  refine le_trans (Finset.sum_le_sum (fun R _ => mul_le_mul_of_nonneg_left
    (protectedBandLoss_active_anti h.critical.criticalA_pos F ι z m T _
      (Finset.subset_union_left (s₁ := R) (s₂ := D)))
    (erase_nn (activeW_nonneg F exists_randomCurrentModel) T (S \ C) R))) ?_
  exact h₂.trans ((add_le_add_left (h₁.trans (add_le_add_left h₀ B)) B).trans_eq (by ring))

end IsingOrderedGap.AppAB4
