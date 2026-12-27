-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_Comparison
import IsingOrderedGap.Proofs.AppA_B4CompareLoss
import IsingOrderedGap.Proofs.AppA_B4Neighbor
import all IsingOrderedGap.Proofs.AppA_JoiningTools

@[expose] public section

open Filter Topology
open scoped Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppAFull

/-- Lemma A.3 with the loss exponent bounded by any prescribed positive `ε₀`.
Decreasing the exponent increases the loss and leaves the shift bound unchanged. -/
theorem lem_A_3_band_cut_small_nu {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hPrior : AppAPriorPaperCitations Δ E δ)
    (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    let pMinus : ℝ := (1 + 2 * Δ) / 2
    ∃ cstar P' C_band C_shift ν₀ : ℝ,
      0 < cstar ∧ 1 ≤ P' ∧ 1 ≤ C_band ∧ 0 < C_shift ∧ 0 < ν₀ ∧ ν₀ ≤ ε₀ ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        let N := firstExcessScale β δ
        ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V) (ι : Site → Option V)
          (z : Site) (C₂ r : ℕ),
          60 ≤ C₂ → 1 ≤ r → ((C₂ * r : ℕ) : ℝ) ≤ cstar * (N : ℝ) →
          IsHomogeneousInCube F ι β z (C₂ * r) →
          -- (1) Shift bound eq. `(A.3)` (`join:shift`)
          (∀ (z' y y' : Site) (m u v j : ℕ) (vy vy' : V),
            1 ≤ u → m = 2 ^ j * u → m ≤ 20 * r →
            closedCube z' u ⊆ closedCube z (20 * r) →
            y ∈ closedCube z' u → y' ∈ closedCube z' u →
            supDist y y' ≤ 2 * v →
            ι y = some vy → ι y' = some vy' →
            let B_u := closedCube z' u
            let α_Bu := embeddedUniform ι B_u
            |F.pairMeasure (fun a => if a = vy then 1 else 0) α_Bu -
             F.pairMeasure (fun a => if a = vy' then 1 else 0) α_Bu| ≤
              C_shift * ((v : ℝ) / (u : ℝ) + (2 : ℝ) ^ (-(pMinus * (j : ℝ)))) * criticalA u) ∧
          -- (2) Band cut `(a)` & pin inequality `(b)` for any band `Q_{20 m}(z') ⊆ Q_{C₂ r}(z)`
          (∀ (J : FiniteGraph V) (z' : Site) (m : ℕ),
            J.IsSubgraph F → 1 ≤ m →
            closedCube z' (20 * m) ⊆ closedCube z (C₂ * r) →
            let K := bandLoss F J ι z' m ν₀
            let Vm := embeddedUniform ι (bandSet z' m)
            (∀ (x : Site) (vx j : V), x ∈ closedCube z' m → ι x = some vx →
              (∀ y ∈ closedCube z' (8 * m - 1), ι y ≠ some j) →
              J.pair vx j ≤ C_band * K ^ P' *
                J.pairMeasure (fun v => if v = vx then 1 else 0) Vm *
                J.pairMeasure (fun v => if v = j then 1 else 0) Vm / criticalA m) ∧
            (∀ (P_set : Finset V) (j : V),
              P_set.Nonempty →
              (∀ p ∈ P_set, ∃ x ∈ closedCube z' m, ι x = some p) →
              (∀ y ∈ closedCube z' (8 * m - 1), ι y ≠ some j) →
              J.condMeanOnConst P_set true (fun σ => spin (σ j)) ≤
                C_band * K ^ P' * J.pairMeasure (fun v => if v = j then 1 else 0) Vm /
                  √(criticalA m))) := by
  intro pMinus
  obtain ⟨cstar, P', C_band, C_shift, ν, hc, hP, hC, hshift, hν, hev⟩ :=
    lem_A_3_band_cut h hPrior
  refine ⟨cstar, P', C_band, C_shift, min ν ε₀, hc, hP, hC, hshift,
    lt_min hν hε₀, min_le_right _ _, ?_⟩
  filter_upwards [hev] with β hβ
  intro N V _ _ F ι z C₂ r hC₂ hr hscale hHom
  obtain ⟨hsh, hbands⟩ := hβ F ι z C₂ r hC₂ hr hscale hHom
  refine ⟨hsh, ?_⟩
  intro J z' m hJF hm hsub K Vm
  obtain ⟨hcut, hpin⟩ := hbands J z' m hJF hm hsub
  have hA := h.critical.criticalA_pos m
  have hK₁ := bandLoss_ge_one F J hJF ι z' m ν hA
  have hK : bandLoss F J ι z' m ν ≤ K :=
    bandLoss_antitone hJF hA ι z' hm (min_le_left ν ε₀)
  have hfactor : C_band * bandLoss F J ι z' m ν ^ P' ≤ C_band * K ^ P' :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (zero_le_one.trans hK₁) hK (zero_le_one.trans hP))
      (zero_le_one.trans hC)
  have hrow (i : V) : 0 ≤ Row J i Vm :=
    Row.nonneg J i (embeddedUniform_nonneg ι (bandSet z' m))
  constructor
  · intro x vx j hx hιx hj
    exact (hcut x vx j hx hιx hj).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfactor (hrow vx)) (hrow j)) hA.le)
  · intro P_set j hne hmem hj
    exact (hpin P_set j hne hmem hj).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hfactor (hrow j)) (Real.sqrt_nonneg _))

end IsingOrderedGap.AppAB4
