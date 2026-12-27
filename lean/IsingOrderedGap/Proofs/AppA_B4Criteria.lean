-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_B4Prepared

@[expose] public section

open Filter Topology
open scoped Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppAFull

/-- Choose the common scale and exponent before the fit parameters.
The loss threshold from density regularity also controls both local cuts. -/
theorem b4_criteria {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hpos : HuangPositivePrediction) (hvisit : HuangVisitMoments) :
    ∃ νmax cstar : ℝ, 0 < νmax ∧ 0 < cstar ∧ νmax ≤ 5 * protectedBandExponent Δ ∧
      ∀ A B C : ℝ, 1 ≤ A → 1 ≤ B → 1 ≤ C →
        ∃ (K R₀ G J : ℝ) (L : ℕ),
          1 ≤ K ∧ 1 ≤ R₀ ∧ 0 < G ∧ 0 < J ∧ 30 ≤ L ∧
          ∀ᶠ β in 𝓝[>] criticalCoupling,
            let H := cstar * (firstExcessScale β δ : ℝ)
            LocalCuts β H Δ K (2028 * 8) G L ∧ GammaBounds β H J ∧
            ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V)
              (ι : Site → Option V) (z : Site) (r n m₀ : ℕ) (ν : ℝ),
              0 < ν → ν ≤ νmax → ((20 * r : ℕ) : ℝ) ≤ H →
              IsHomogeneousInCube F ι β z (20 * r) → 128 ≤ n → 1 ≤ m₀ →
              (∀ j < n, 200 * windowScale m₀ j ≤ r) →
              RegularAt F ι z m₀ n ν A B C K R₀ := by
  obtain ⟨cd, νmax, hcd, hνmax, hcap, hd⟩ := density_defect h hpos hvisit
  obtain ⟨cl, hcl, hl⟩ := local_cuts h hpos hvisit
  obtain ⟨cg, J, hcg, hJ, hg⟩ := gamma_bounds h
  let cstar := min cd (min cl cg)
  refine ⟨νmax, cstar, hνmax, lt_min hcd (lt_min hcl hcg), hcap, ?_⟩
  intro A B C hA hB hC
  obtain ⟨K, R₀, hK, hR₀, hreg⟩ := hd A B C hA hB hC
  obtain ⟨G, L, hG, hL, hcuts⟩ := hl K (2028 * 8) hK
  refine ⟨K, R₀, G, J, L, hK, hR₀, hG, hJ, hL, ?_⟩
  filter_upwards [hcuts, hg, hreg] with β hcutβ hgβ hdβ
  intro H
  have bound {c : ℝ} (hc : cstar ≤ c) : H ≤ c * (firstExcessScale β δ : ℝ) :=
    mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
  have hlg : cstar ≤ min cl cg := min_le_right _ _
  refine ⟨?_, ?_, ?_⟩
  · intro W _ _ _ F ι z m l P i j inner ν hm hl hlm hscale
    exact hcutβ F ι z m l P i j inner ν hm hl hlm
      (hscale.trans (bound (hlg.trans (min_le_left _ _))))
  · intro V _ _ F ι z m R r hm hmR hRr hmr hscale
    exact hgβ F ι z m R r hm hmR hRr hmr
      (hscale.trans (bound (hlg.trans (min_le_right _ _))))
  · intro V _ _ F ι z r n m₀ ν hν hle hscale hhom hn hm₀ hwin i b D hside hfit
    have hbase : 1 ≤ windowScale m₀ 0 := by simpa [windowScale] using hm₀
    have hm (j : ℕ) (hj : j < n) : 1 ≤ windowScale m₀ j ∧ windowScale m₀ j ≤ r :=
      ⟨hbase.trans (windowScale_mono m₀ (Nat.zero_le j)),
        (Nat.le_mul_of_pos_left _ (by decide : 0 < 200)).trans (hwin j hj)⟩
    exact hdβ F ι z r n (windowScale m₀) i ν b D hν hle
      (hscale.trans (bound (min_le_left _ _))) hhom hn hm
      (fun j _ => windowScale_succ m₀ j) hside hfit

end IsingOrderedGap.AppAB4
