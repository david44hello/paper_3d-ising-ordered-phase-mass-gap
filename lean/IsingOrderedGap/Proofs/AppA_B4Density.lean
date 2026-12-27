-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_B4Apply
public import IsingOrderedGap.Proofs.AppA_B4Regular

@[expose] public section

open Filter Topology
open scoped Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppAFull

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The row unit and height may depend on the family outcome, but are
fixed along its entire progression of bands. -/
def Fit (F : FiniteGraph V) (ι : Site → Option V) (z : Site) (m : ℕ → ℕ) (n : ℕ)
    (ν A B C : ℝ) (i : V) (D : Finset V) : Prop :=
  ∃ U H : ℝ, 2 ≤ H ∧ 0 < U ∧ Real.log H ≤ B * n ∧
    (∑ j ∈ Finset.range n, bandLoss F (F.deleteVertices D) ι z (m j) ν) ≤ A * n ∧
    ∀ j < n,
      let f := Row (F.deleteVertices D) i (embeddedUniform ι (bandSet z (m j)))
      0 < f ∧ |Real.log (f / U)| ≤
        C * (1 + Real.log H + Real.log (bandLoss F (F.deleteVertices D) ι z (m j) ν))

/-- A band fails either the loss bound or the density bound for the retained mark. -/
def Defect (F : FiniteGraph V) (ι : Site → Option V) (z : Site) (m : ℕ)
    (ν K R : ℝ) (i : V) (D : Finset V) : Prop :=
  ¬ (bandLoss F (F.deleteVertices D) ι z m ν ≤ K ∧
    RowBound (F.deleteVertices D) ι z m R i)

lemma eligible_of_not_defect {F : FiniteGraph V} {ι : Site → Option V} {z : Site}
    {m n : ℕ} {ν K R : ℝ} {i : V} {D : Finset V}
    (hm : ¬ Defect F ι z m ν K R i D) (hn : ¬ Defect F ι z n ν K R i D) :
    Eligible F ι z m n ν K R i D := by
  unfold Defect at hm hn
  exact ⟨(not_not.mp hm).1, (not_not.mp hn).1, (not_not.mp hm).2⟩

/-- The same thresholds work for every deleted component and either
orientation of the retained mark. -/
theorem density_defect {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hPosPred : HuangPositivePrediction) (hVisit : HuangVisitMoments) :
    ∃ cstar ν : ℝ, 0 < cstar ∧ 0 < ν ∧ ν ≤ 5 * protectedBandExponent Δ ∧
      ∀ A B C : ℝ, 1 ≤ A → 1 ≤ B → 1 ≤ C →
        ∃ K R : ℝ, 1 ≤ K ∧ 1 ≤ R ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V)
              (ι : Site → Option V) (z : Site) (r n : ℕ) (m : ℕ → ℕ) (i : V)
              (ν' : ℝ) (b : Bool) (D : Finset V),
              0 < ν' → ν' ≤ ν →
              ((20 * r : ℕ) : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ) →
              IsHomogeneousInCube F ι β z (20 * r) →
              128 ≤ n → (∀ j < n, 1 ≤ m j ∧ m j ≤ r) →
              (∀ j, j + 1 < n → m (j + 1) = 2 ^ 18 * m j) →
              (∀ j < n, OnBandSide ι z (m j) i b) →
              Fit F ι z m n ν' A B C i D →
              (((Finset.range n).filter fun j =>
                Defect F ι z (m j) ν' K R i D).card : ℝ) ≤ (n : ℝ) / 64 := by
  obtain ⟨cstar, ν, hc, hν, hcap, hreg⟩ := density_regularity h hPosPred hVisit
  refine ⟨cstar, ν, hc, hν, hcap, ?_⟩
  intro A B C hA hB hC
  obtain ⟨K, R, hK, hR, hev⟩ := hreg A B C hA hB hC
  refine ⟨K, R, hK, hR, ?_⟩
  filter_upwards [hev] with β hβ
  intro V _ _ F ι z r n m i ν' b D hpos hle hscale hhom hn hm hprog hside hfit
  obtain ⟨U, H, hH, hU, hlogH, hsum, hrow⟩ := hfit
  have hs : (∀ j < n, ∃ x ∈ closedCube z (m j), ι x = some i) ∨
      (∀ j < n, ∀ x ∈ closedCube z (8 * m j - 1), ι x ≠ some i) := by
    cases b
    · exact Or.inr fun j hj x hx he => hside j hj ⟨x, hx, he⟩
    · exact Or.inl hside
  have hcount := hβ F (F.deleteVertices D) ι z r n m i ν' U H hpos hle hscale hhom
    (active_sub F D) hn hm hprog hs hH hU hlogH hsum
    (fun j hj => (hrow j hj).1) (fun j hj => (hrow j hj).2)
  simpa only [Defect, RowBound, not_and_or, not_forall, exists_prop, not_le] using hcount

end IsingOrderedGap.AppAB4
