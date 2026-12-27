-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_B10Viewer

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppBB10

namespace Stack

/-- Ordered (2.4) and Theorem A.1(3), on admissible translates, at
tolerance δ/8 in the critical units used there. -/
def PublishedViewerBounds (δ : ℝ) : Prop :=
  ∃ C c₀ : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in 𝓝[>] criticalCoupling,
    ∀ {M k K : ℕ} (s : Stack M k K), s.β = β →
      let N := ordFirstExcessScale β (δ / 8)
      s.OrderedExcursion N C ∧ s.OrderedPotential N C c₀

/-- LowTemp, proof of Lemma 3.20, first paragraph. The statement
only concerns the hit of a fixed set by two currents given the first
component, with the endpoints fixed. -/
def Restoration : Prop :=
  ∀ {M k K : ℕ} (s : Stack M k K), 0 ≤ s.β → s.ConditionalHit

/-- Exponential tail of bands with excessive energy density. -/
def PotentialEstimate (δ : ℝ) : Prop :=
  ∀ B : ℝ, 1 ≤ B → ∃ H c : ℝ, 0 < H ∧ 0 < c ∧
    ∀ᶠ β : ℝ in 𝓝[>] criticalCoupling, 0 ≤ β →
      ∀ {M k K r R : ℕ} {η : ℝ} (s : Stack M k K), s.β = β →
        (r : ℝ) ≤ c * (firstExcessScale β δ : ℝ) →
        3000 ≤ R → s.Window (ordFirstExcessScale β (δ / 8)) r R η →
        (∑ C ∈ (cube M).powerset,
          if k * K ≤ 8 * (s.potFail H C).card then s.W C else 0) ≤
          Real.exp (-((B + 2) * ((k * K : ℕ) : ℝ)))

/-- Loss, clock and erasure bounds before imposing any visits. -/
def ClockEstimate (δ : ℝ) : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ B : ℝ, 1 ≤ B →
    ∃ m : ℝ, 1 ≤ m ∧ ∀ d : ℝ, 0 < d →
      ∃ η c : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < c ∧
        ∀ᶠ β : ℝ in 𝓝[>] criticalCoupling, 0 ≤ β →
          ∀ {M k K r R : ℕ} (s : Stack M k K), s.β = β →
            (r : ℝ) ≤ c * (firstExcessScale β δ : ℝ) →
            3000 ≤ R → s.Window (ordFirstExcessScale β (δ / 8)) r R η →
            s.Histories ν m d (B + 5) (s.cost (clockUnit η))

/-- The order of choices keeps the loss threshold independent of the
target pair ratio, and keeps the viewer radius independent of k, K. -/
theorem select_parameters {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hpub : PublishedViewerBounds δ) (hrestore : Restoration)
    (hpot : PotentialEstimate δ) (hclock : ClockEstimate δ) :
    ∀ ν : ℝ, 0 < ν → ∀ B : ℝ, 1 ≤ B →
      ∃ m : ℝ, 1 ≤ m ∧ ∀ d : ℝ, 0 < d →
        ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ a : ℝ, 0 < a →
          ∃ (R : ℕ) (ε H c : ℝ), 1 ≤ R ∧ 0 < ε ∧ 0 < H ∧ 0 < c ∧
            ∀ᶠ β : ℝ in 𝓝[>] criticalCoupling, 0 ≤ β →
              ∀ (M k K r : ℕ) (s : Stack M k K), s.β = β →
                (r : ℝ) ≤ c * (firstExcessScale β δ : ℝ) →
                s.Window (ordFirstExcessScale β (δ / 8)) r R η →
                s.Histories ν m d (B + 5) (s.cost (clockUnit η)) ∧
                ((∑ C ∈ (cube M).powerset,
                  if k * K ≤ 8 * (s.potFail H C).card then s.W C else 0) ≤
                  Real.exp (-((B + 2) * ((k * K : ℕ) : ℝ)))) ∧
                (∀ D ∈ (cube M).powerset, ∀ j, s.lowAt R ε D j → s.ViewerTest j D a ε H) := by
  intro ν hν B hB
  obtain ⟨m,hm,hpre⟩ := hclock ν hν B hB
  obtain ⟨H,c₁,hH,hc₁,hpot_ev⟩ := hpot B hB
  obtain ⟨C,c₀,hC,hv_ev⟩ := hpub
  refine ⟨m,hm,?_⟩
  intro d hd
  obtain ⟨η,c₂,hη,hη1,hc₂,ht_ev⟩ := hpre d hd
  refine ⟨η,hη,hη1,?_⟩
  intro a ha
  obtain ⟨R, ε, hR, hε, hview⟩ := exists_viewer_parameters h.critical ha hH hC
  refine ⟨R,ε,H,min c₁ c₂,by omega,hε,hH,lt_min hc₁ hc₂,?_⟩
  filter_upwards [hpot_ev,hv_ev,ht_ev] with β hpotβ hvβ htβ
  intro hβ M k K r s hs hr hw
  have h₁ := hr.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  have h₂ := hr.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
  obtain ⟨hExc,hPot⟩ := hvβ s hs
  exact ⟨htβ hβ s hs h₂ hR hw, hpotβ hβ s hs h₁ hR hw,
    hview hw (hrestore s (hs.symm ▸ hβ)) hExc hPot⟩

end Stack

end IsingOrderedGap.AppBB10
