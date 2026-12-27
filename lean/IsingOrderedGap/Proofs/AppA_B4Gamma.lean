-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_B4Local
import IsingOrderedGap.Proofs.Sec3_ThreeLawsComparison
import all IsingOrderedGap.Proofs.AppA_B4Neighbor
import all IsingOrderedGap.Proofs.AppA_A3BandCut
import all IsingOrderedGap.Proofs.AppA_Identities

@[expose] public section

open Filter Topology
open scoped Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppAFull

/-! Appendix A.1, B4. The two endpoint changes can use the same amplitude
at the outermost cut radius `R`, whichever cut comes first. -/

/-- Bounds for a discarded mark in the outer annulus or in the inner cube. -/
def GammaBounds (β H C : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V)
    (ι : Site → Option V) (z : Site) (m R r : ℕ),
    1 ≤ m → m ≤ R → R ≤ r → 200 * m ≤ r → ((20 * r : ℕ) : ℝ) ≤ H →
    IsHomogeneousInCube F ι β z (20 * r) →
    (∀ j, Within ι z (2 * r) j → ¬ Within ι z (r / 4) j →
      gamma F ι z m j ≤ C * (criticalA r / criticalA R)) ∧
    (∀ j, Within ι z m j → gamma F ι z m j ≤ C)

/-- A mark outside the quarter cube stays at distance at least `r / 5`
from every site of the band, including its outer boundary. -/
private lemma gamma_separation {x y z : Site} {m r : ℕ} (hmr : 200 * m ≤ r)
    (hx : x ∉ closedCube z (r / 4)) (hy : y ∈ bandSet z m) :
    r ≤ 5 * max 1 (supDist x y) := by
  have hx' := mt (mem_closedCube_iff_supDist z x (r / 4)).mpr hx
  have hy' := (mem_closedCube_iff_supDist z y (6 * m)).mp (Finset.sdiff_subset hy)
  have := supDist_triangle_bc x y z
  omega

/-- Uniform cut factors for all intermediate radii, using (J1) in the
parent cube at scale `r` and the band row estimate at scale `m`. -/
theorem gamma_bounds {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) :
    ∃ cstar C : ℝ, 0 < cstar ∧ 0 < C ∧
      ∀ᶠ β in 𝓝[>] criticalCoupling,
        GammaBounds β (cstar * (firstExcessScale β δ : ℝ)) C := by
  obtain ⟨p, hp, hpΔ⟩ :=
    exists_between (show (1 : ℝ) < 2 * Δ by linarith only [h.critical.delta_gt])
  obtain ⟨q, hΔq, hq⟩ :=
    exists_between (show 2 * Δ < 3 / 2 by linarith only [h.critical.delta_lt])
  obtain ⟨c, C, hc, hC, _, hratio⟩ :=
    h.critical.critical_pair_bounds p q hp hpΔ hΔq hq
  obtain ⟨cstar, _, M, _, L, _, hcstar, _, hM, _, hL, _, hhom⟩ :=
    hom15_cell_bounds h hp (hpΔ.trans hΔq) hq hc hC hratio
  obtain ⟨t, a, A, _, _, ha, _, _, hcomp⟩ :=
    Sec3ThreeLawsComparison.exists_criticalA_ratio_bound h.critical
  let K := max a⁻¹ (A * (5 : ℝ) ^ t)
  have hK : 0 < K := (inv_pos.mpr ha).trans_le (le_max_left _ _)
  have hfive (s d : ℕ) (hs : 1 ≤ s) (hsd : s ≤ 5 * d) :
      criticalA d ≤ K * criticalA s :=
    hcomp 5 (by norm_num) s d hs (by omega) (by exact_mod_cast hsd)
  have hA := h.critical.criticalA_pos
  refine ⟨cstar, max (M * K * K) L, hcstar, hL.trans_le (le_max_right _ _), ?_⟩
  filter_upwards [hhom] with β hh
  intro V _ _ F ι z m R r hm hmR hRr hmr hscale hf
  have hr := hm.trans (hmR.trans hRr)
  have hcell (s : ℕ) (hs : 1 ≤ s) (hsr : s ≤ r) :=
    hh.2 F ι z s hs ((Nat.cast_le.mpr (by omega : 15 * s ≤ 20 * r)).trans hscale)
      (isHomogeneousInCube_mono (by omega) (AppA1Local261GProof.closedCube_mono z (by omega)) hf)
  constructor
  · rintro j ⟨x, hx, he⟩ hout
    have hx' : x ∉ closedCube z (r / 4) := fun hmem => hout ⟨x, hmem, he⟩
    have hpair := (hcell r hr le_rfl).1 x (AppA1Local261GProof.closedCube_mono z (by omega) hx)
    have hrow : Row F j (embeddedUniform ι (bandSet z m)) ≤ M * (K * criticalA r) := by
      refine Row.le_of_support F j (embeddedUniform_nonneg _ _) (band_mass hf hm (by omega)) ?_
      intro v hv
      obtain ⟨y, hy, he'⟩ := site_of_embeddedUniform_ne_zero hv
      have hy' : y ∈ closedCube z (6 * r) :=
        AppA1Local261GProof.closedCube_mono z (by omega : 6 * m ≤ 6 * r) (Finset.sdiff_subset hy)
      exact (hpair y hy' j v he he').trans
        (mul_le_mul_of_nonneg_left (hfive r _ hr (gamma_separation hmr hx' hy)) hM.le)
    -- Replace the band denominator by the common bridge amplitude.
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (div_pos (hA r) (hA R)).le)
    unfold gamma
    rw [← mul_div_assoc, div_le_div_iff₀ (hA m) (hA R)]
    calc
      _ ≤ M * (K * criticalA r) * (K * criticalA m) :=
        mul_le_mul hrow (hfive m R hm (by omega)) (hA R).le
          (mul_nonneg hM.le (mul_nonneg hK.le (hA r).le))
      _ = _ := by ring
  · rintro j ⟨x, hx, he⟩
    refine le_trans ((div_le_iff₀ (hA m)).mpr ?_) (le_max_right _ _)
    exact (hcell m hm (hmR.trans hRr)).2.1 x (AppA1Local261GProof.closedCube_mono z
      (by omega) hx) j he

end IsingOrderedGap.AppAB4
