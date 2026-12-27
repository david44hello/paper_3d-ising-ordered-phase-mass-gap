-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_Comparison
public import IsingOrderedGap.Proofs.LowTempInfrared
import all IsingOrderedGap.Proofs.AppA_A3BandCut
import all IsingOrderedGap.Proofs.AppA_Identities

@[expose] public section

open Filter Topology MeasureTheory
open scoped BigOperators

namespace IsingOrderedGap.AppAFull

/-- Part Eight v2, Proposition 4.1, step 4 (source l. 525). Keep the smooth
profiles, density bound and covariance lower bound. -/
def SmoothCovariance (δ : ℝ) : Prop :=
  ∃ (cstar c₄ C_X : ℝ) (r₀ : ℕ),
    0 < cstar ∧ 0 < c₄ ∧ 0 < C_X ∧ 4 ≤ r₀ ∧
    ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      let N := firstExcessScale β δ
      let μ : Measure (Site → Bool) := (couplingState (coupling β) : Measure (Site → Bool))
      ∀ (z : Site) (dir : Fin 3) (r : ℕ),
        r₀ ≤ r → (r : ℝ) ≤ cstar * (N : ℝ) →
        ∃ (S₁ S₂ : Finset Site) (ν₁ ν₂ : Site → ℝ),
          Disjoint S₁ S₂ ∧
          AppA1Local261GProof.IsSmoothBallAverage z (r : ℝ) (1 / 4 : ℝ) S₁ ν₁ ∧
          AppA1Local261GProof.IsSmoothBallAverage z (r : ℝ) (1 / 4 : ℝ) S₂ ν₂ ∧
          (∀ x, ν₁ x ≤ C_X / (r : ℝ) ^ 3 ∧ ν₂ x ≤ C_X / (r : ℝ) ^ 3) ∧
          c₄ * bondNorm (r : ℝ) * criticalA r ≤
            ProbabilityTheory.covariance (edgeSpin (z, dir))
              (fun σ => weightedSpin S₁ ν₁ σ * weightedSpin S₂ ν₂ σ) μ

/-- The two-point function integrated against two finite spin profiles. -/
noncomputable def wickPair (β : ℝ) (S T : Finset Site) (ν η : Site → ℝ) : ℝ :=
  ∑ x ∈ S, ν x * ∑ y ∈ T, η y * plusPair β x y

/-- Part Eight v2, Proposition 4.1, step 1 (source l. 509). The three zero-field
pairings for a product of two finite nonnegative spin averages. The free
two-point functions are written as plus pairs by Ordered's pair_eq_free. -/
def HeatedWick : Prop :=
  ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
    let μ : Measure (Site → Bool) := (couplingState (coupling β) : Measure (Site → Bool))
    ∀ (S T : Finset Site) (ν η : Site → ℝ),
      (∀ x ∈ S, 0 ≤ ν x) → (∀ y ∈ T, 0 ≤ η y) →
      (∫ τ, (weightedSpin S ν τ * weightedSpin T η τ) ^ 2 ∂μ) ≤
        wickPair β S S ν ν * wickPair β T T η η + 2 * wickPair β S T ν η ^ 2

/-- The local estimate of LowTempInfrared for the full pair, translated
to any center. The ratio bounds let us evaluate the amplitude at any
smaller positive radius, in particular at r when summing up to 4r. -/
private lemma wick_cube_sum {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ β in 𝓝[>] criticalCoupling,
      ∀ (x : Site) (r R : ℕ), 1 ≤ r → r ≤ R → R ≤ firstExcessScale β δ →
        (∑ y ∈ closedCube x R, plusPair β x y) ≤ K * (R : ℝ) ^ 3 * criticalA r := by
  obtain ⟨_, C, _, hC, hp⟩ := h.upstream.pair_near_critical
  have hd := h.critical.delta_gt
  have hd' := h.critical.delta_lt
  obtain ⟨a, A, ha, hA, _, hrat⟩ := h.critical.critical_pair_bounds
    ((1 + 2 * Δ) / 2) ((2 * Δ + 3 / 2) / 2) (by linarith) (by linarith)
    (by linarith) (by linarith)
  let D := max (1 / criticalA 1) C
  have hD : 0 < D := hC.trans_le (le_max_right _ _)
  refine ⟨D * (28 * A) * a⁻¹, by positivity, ?_⟩
  filter_upwards [hp, h.upstream.plus_trans_inv] with β hnear htrans
  intro x r R hr hrR hRN
  have hcomp : criticalA R ≤ a⁻¹ * criticalA r := by
    have hge : (1 : ℝ) ≤ (R : ℝ) / (r : ℝ) :=
      (one_le_div (Nat.cast_pos.mpr hr)).mpr (Nat.cast_le.mpr hrR)
    have hlow : a ≤ criticalA r / criticalA R :=
      (le_mul_of_one_le_right ha.le (Real.one_le_rpow hge (by linarith))).trans
        (hrat r R hr hrR).1
    exact (le_inv_mul_iff₀ ha).mpr ((le_div_iff₀ (h.critical.criticalA_pos R)).mp hlow)
  have hcube := sum_criticalA_closedCube_le'
    (pPlus := (2 * Δ + 3 / 2) / 2) (by linarith) hA h.critical.criticalA_pos
    (fun s t hs hst => (hrat s t hs hst).2) x R (hr.trans hrR)
  have hcube' := hcube.trans
    (mul_le_mul_of_nonneg_left hcomp (by positivity : 0 ≤ 28 * A * (R : ℝ) ^ 3))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hcube' hD.le).trans_eq (by ring))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  by_cases he : x = y
  · subst y
    have hpair : plusPair β x x = 1 := by
      unfold plusPair plusExpect
      have h1 : (fun σ : Site → Bool => spin (σ x) * spin (σ x)) = fun _ => (1 : ℝ) :=
        funext fun σ => spin_mul_self (σ x)
      rw [h1, integral_const, probReal_univ, one_smul]
    have ha1 := h.critical.criticalA_pos 1
    rw [hpair, show supDist x x = 0 by simp [supDist, supNorm], Nat.max_zero]
    exact (one_div_mul_cancel ha1.ne').symm.trans_le
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ha1.le)
  have hxy : plusPair β x y = plusPair β 0 (y - x) := by
    simpa only [zero_add, sub_add_cancel] using (htrans 0 (y - x) x).1
  have hdist : supNorm (y - x) ≤ firstExcessScale β δ :=
    ((mem_closedCube_iff_supDist x y R).mp hy).trans hRN
  rw [hxy, max_eq_right (supDist_pos_of_ne_bc he), supDist_symm_bc x y, supDist]
  have hb := (hnear (y - x) (sub_ne_zero.mpr (Ne.symm he))).2
  rw [min_eq_left hdist] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (h.critical.criticalA_pos _).le)

/-- Both supports lie in the cube of radius 2r about z. For each fixed x
in the first support, sum the second profile in the cube of radius 4r
about x and then use unit mass of the first profile. -/
private lemma wickPair_bounds {β C K : ℝ} {r : ℕ} {z : Site}
    {S T : Finset Site} {ν η : Site → ℝ}
    (hC : 0 < C) (hr : 1 ≤ r)
    (hnn : ∀ x y : Site, 0 ≤ plusPair β x y)
    (hsum : ∀ x : Site, (∑ y ∈ closedCube x (4 * r), plusPair β x y) ≤
      K * ((4 * r : ℕ) : ℝ) ^ 3 * criticalA r)
    (hS : AppA1Local261GProof.IsSmoothBallAverage z (r : ℝ) (1 / 4 : ℝ) S ν)
    (hT : AppA1Local261GProof.IsSmoothBallAverage z (r : ℝ) (1 / 4 : ℝ) T η)
    (hdens : ∀ y, η y ≤ C / (r : ℝ) ^ 3) :
    0 ≤ wickPair β S T ν η ∧ wickPair β S T ν η ≤ (64 * C * K) * criticalA r := by
  unfold wickPair
  constructor
  · exact Finset.sum_nonneg fun x _ => mul_nonneg (hS.nonneg x)
      (Finset.sum_nonneg fun y _ => mul_nonneg (hT.nonneg y) (hnn x y))
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  calc
    _ ≤ ∑ x ∈ S, ν x * ((64 * C * K) * criticalA r) := by
      refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (hS.nonneg x)
      have hsub : T ⊆ closedCube x (4 * r) := by
        intro y hy
        have hxz : supDist x z ≤ 2 * r := by exact_mod_cast (hS.dist_range x hx).2.2
        have hyz : supDist y z ≤ 2 * r := by exact_mod_cast (hT.dist_range y hy).2.2
        apply (mem_closedCube_iff_supDist x y (4 * r)).mpr
        refine (supDist_triangle_bc y z x).trans ?_
        rw [supDist_symm_bc z x]
        omega
      have ht := (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun y _ _ => hnn x y)).trans (hsum x)
      calc
        _ ≤ C / (r : ℝ) ^ 3 * ∑ y ∈ T, plusPair β x y := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hdens y) (hnn x y)
        _ ≤ C / (r : ℝ) ^ 3 * (K * ((4 * r : ℕ) : ℝ) ^ 3 * criticalA r) :=
          mul_le_mul_of_nonneg_left ht (by positivity)
        _ = _ := by push_cast; field_simp; ring
    _ = _ := by rw [← Finset.sum_mul, hS.sum_one, one_mul]

private lemma wick_sqrt_le {I U V W B : ℝ}
    (hw : I ≤ U * V + 2 * W ^ 2)
    (hu : 0 ≤ U ∧ U ≤ B) (hv : 0 ≤ V ∧ V ≤ B) (hw' : 0 ≤ W ∧ W ≤ B) :
    √I ≤ 2 * B := by
  have hB := hu.1.trans hu.2
  refine Real.sqrt_le_iff.mpr ⟨by positivity, hw.trans ?_⟩
  have huv := mul_le_mul hu.2 hv.2 hv.1 hB
  have hww := mul_self_le_mul_self hw'.1 hw'.2
  nlinarith only [huv, hww, sq_nonneg B]

/-- Recover the L² control in the heated bond-spin covariance input by
applying the zero-field pairing inequality to the two smooth profiles. -/
theorem heated_cov_of_wick {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hraw : SmoothCovariance δ) (hw : HeatedWick) : PartEightHeatedBondSpinCov δ := by
  obtain ⟨cstar, c₄, C, r₀, hcstar, hc₄, hC, hr₀, hcov⟩ := hraw
  obtain ⟨K, hK, hsum⟩ := wick_cube_sum h
  let C' := max C (2 * (64 * C * K))
  have hCC' : C ≤ C' := le_max_left _ _
  refine ⟨min cstar (1 / 4), c₄, C', r₀, lt_min hcstar (by norm_num), hc₄,
    hC.trans_le hCC', hr₀, ?_⟩
  filter_upwards [hcov, hw, hsum, h.upstream.truncPair_nonneg] with β hcovβ hwβ hsumβ htr
  dsimp only
  intro z dir r hr₀r hrN
  have hr : 1 ≤ r := by omega
  have hN := Nat.cast_nonneg (α := ℝ) (firstExcessScale β δ)
  have hsmall := hrN.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hN)
  have hfour : 4 * r ≤ firstExcessScale β δ := by
    have hquarter := hrN.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hN)
    have hh : 4 * (r : ℝ) ≤ (firstExcessScale β δ : ℝ) := by linarith
    exact_mod_cast hh
  obtain ⟨S, T, ν, η, hdisj, hS, hT, hdens, hlower⟩ := hcovβ z dir r hr₀r hsmall
  refine ⟨S, T, ν, η, hdisj, hS, hT, ?_, ?_, hlower⟩
  · intro x
    have hdiv := div_le_div_of_nonneg_right hCC' (by positivity : 0 ≤ (r : ℝ) ^ 3)
    exact ⟨(hdens x).1.trans hdiv, (hdens x).2.trans hdiv⟩
  · have hnn : ∀ x y : Site, 0 ≤ plusPair β x y :=
      fun x y => (htr x y).trans (sub_le_self _ (sq_nonneg _))
    have hrow := fun x : Site => hsumβ x r (4 * r) hr (by omega) hfour
    have h11 := wickPair_bounds hC hr hnn hrow hS hS (fun x => (hdens x).1)
    have h22 := wickPair_bounds hC hr hnn hrow hT hT (fun x => (hdens x).2)
    have h12 := wickPair_bounds hC hr hnn hrow hS hT (fun x => (hdens x).2)
    have hwick := hwβ S T ν η (fun x _ => hS.nonneg x) (fun y _ => hT.nonneg y)
    refine (wick_sqrt_le hwick h11 h22 h12).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (h.critical.criticalA_pos r).le

end IsingOrderedGap.AppAFull
