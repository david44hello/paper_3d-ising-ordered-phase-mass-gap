-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_A3BandCut
import all IsingOrderedGap.Proofs.AppA_A3BandCut
import all IsingOrderedGap.Proofs.AppA_Identities
import all IsingOrderedGap.Proofs.AppA_JoiningTools

@[expose] public section

open Filter Topology
open scoped Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppAFull

/-! # Appendix A.1, B4. First-arm density and variation between neighboring bands

Cut at the band on the side of the fixed mark. The other endpoint lies on
the neighboring band, so (J1) bounds its row by the critical amplitude at
the cut scale. Only this amplitude is divided out. -/

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The pair function from a single mark to a measure. -/
noncomputable abbrev Row (J : FiniteGraph V) (i : V) (μ : V → ℝ) : ℝ :=
  J.pairMeasure (fun v => if v = i then 1 else 0) μ

lemma Row.eq_sum (J : FiniteGraph V) (i : V) (μ : V → ℝ) :
    Row J i μ = ∑ v, μ v * J.pair i v := by
  unfold Row FiniteGraph.pairMeasure
  rw [Finset.sum_eq_single i]
  · simp
  · intro v _ hv
    simp [hv]
  · simp

lemma Row.nonneg (J : FiniteGraph V) (i : V) {μ : V → ℝ} (hμ : ∀ v, 0 ≤ μ v) :
    0 ≤ Row J i μ := by
  rw [Row.eq_sum]
  exact Finset.sum_nonneg fun v _ => mul_nonneg (hμ v) (fg_pair_nonneg J i v)

/-- Average a pointwise bound on the support, including when the bound is zero. -/
lemma Row.le_of_support (J : FiniteGraph V) (i : V) {μ : V → ℝ} {b : ℝ}
    (hμ : ∀ v, 0 ≤ μ v) (hsum : ∑ v, μ v = 1)
    (h : ∀ v, μ v ≠ 0 → J.pair i v ≤ b) :
    Row J i μ ≤ b := by
  rw [Row.eq_sum]
  calc
    _ ≤ ∑ v, μ v * b := by
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases hv : μ v = 0
      · simp [hv]
      · exact mul_le_mul_of_nonneg_left (h v hv) (hμ v)
    _ = b := by rw [← Finset.sum_mul, hsum, one_mul]

omit [Fintype V] in
lemma site_of_embeddedUniform_ne_zero {ι : Site → Option V} {Q : Finset Site} {v : V}
    (hv : embeddedUniform ι Q v ≠ 0) : ∃ x ∈ Q, ι x = some v := by
  by_contra! h
  exact hv (Finset.sum_eq_zero fun x hx => ite_eq_right (h x hx))

private lemma band_mass {F : FiniteGraph V} {ι : Site → Option V} {β : ℝ} {z : Site}
    {r R : ℕ} (hf : IsHomogeneousInCube F ι β z R) (hr : 1 ≤ r) (hR : 6 * r ≤ R) :
    ∑ v, embeddedUniform ι (bandSet z r) v = 1 :=
  embeddedUniform_sum_eq_one ι _ (bandSet_nonempty_and_dist z hr).1 fun x hx =>
    hf.emb_some x (AppA1Local261GProof.closedCube_mono z hR (Finset.sdiff_subset hx))

private lemma cut_cancel_amplitude {g a b A K B L P : ℝ}
    (hA : 0 < A) (hK : 1 ≤ K) (hB : 0 ≤ B) (ha : 0 ≤ a)
    (hb : b ≤ L * A) (hcut : g ≤ B * K ^ P * a * b / A) :
    g ≤ B * L * K ^ P * a := by
  refine hcut.trans ((div_le_iff₀ hA).mpr ?_)
  calc
    _ ≤ B * K ^ P * a * (L * A) :=
      mul_le_mul_of_nonneg_left hb
        (mul_nonneg (mul_nonneg hB (Real.rpow_nonneg (zero_le_one.trans hK) _)) ha)
    _ = _ := by ring

/-- Pointwise first-arm bounds and their averages. The first direction
charges the loss at m, and the second charges the loss at n. -/
def NeighborBounds (F J : FiniteGraph V) (ι : Site → Option V) (z : Site)
    (m n : ℕ) (P C ν : ℝ) : Prop :=
  let Vm := embeddedUniform ι (bandSet z m)
  let Vn := embeddedUniform ι (bandSet z n)
  (∀ i, (∃ x ∈ closedCube z m, ι x = some i) →
    (∀ v, Vn v ≠ 0 → J.pair i v ≤ C * (bandLoss F J ι z m ν) ^ P * Row J i Vm) ∧
    Row J i Vn ≤ C * (bandLoss F J ι z m ν) ^ P * Row J i Vm) ∧
  (∀ i, (∀ x ∈ closedCube z (8 * n - 1), ι x ≠ some i) →
    (∀ v, Vm v ≠ 0 → J.pair i v ≤ C * (bandLoss F J ι z n ν) ^ P * Row J i Vn) ∧
    Row J i Vm ≤ C * (bandLoss F J ι z n ν) ^ P * Row J i Vn)

/-- Deterministic comparison using a common band cut at both radii.
The cut exponent and the loss parameter are unchanged. Separation by
a factor of six already suffices for this step. -/
theorem neighbor_bounds_of_cut {F J : FiniteGraph V} {ι : Site → Option V}
    {z : Site} {β P B ν L : ℝ} {m n : ℕ} (hm : 1 ≤ m) (hmn : 6 * m ≤ n)
    (hf : IsHomogeneousInCube F ι β z (20 * n)) (hj : J.IsSubgraph F)
    (hA : ∀ r, 0 < criticalA r) (hB : 0 ≤ B)
    (hpair : ∀ x ∈ closedCube z (6 * n), ∀ y ∈ closedCube z (6 * n), ∀ v u,
      ι x = some v → ι y = some u → ∀ r : ℕ, 1 ≤ r → r ≤ supDist x y →
        F.pair v u ≤ L * criticalA r)
    (hcut : ∀ r : ℕ, 1 ≤ r → r ≤ n →
      let Vr := embeddedUniform ι (bandSet z r)
      ∀ (x : Site) (i j : V), x ∈ closedCube z r → ι x = some i →
        (∀ y ∈ closedCube z (8 * r - 1), ι y ≠ some j) →
        J.pair i j ≤ B * (bandLoss F J ι z r ν) ^ P *
          Row J i Vr * Row J j Vr / criticalA r) :
    NeighborBounds F J ι z m n P (B * L) ν := by
  have hn : 1 ≤ n := by omega
  let Vm := embeddedUniform ι (bandSet z m)
  let Vn := embeddedUniform ι (bandSet z n)
  have hVm : ∀ v, 0 ≤ Vm v := embeddedUniform_nonneg _ _
  have hVn : ∀ v, 0 ≤ Vn v := embeddedUniform_nonneg _ _
  have hsumM : ∑ v, Vm v = 1 := band_mass hf hm (by omega)
  have hsumN : ∑ v, Vn v = 1 := band_mass hf hn (by omega)
  have hsmall (u : V) (hu : Vm u ≠ 0) : ∃ y ∈ closedCube z n, ι y = some u := by
    obtain ⟨y, hy, he⟩ := site_of_embeddedUniform_ne_zero hu
    exact ⟨y, AppA1Local261GProof.closedCube_mono z hmn (Finset.sdiff_subset hy), he⟩
  have hlarge (v : V) (hv : Vn v ≠ 0) :
      ∃ x ∈ closedCube z (6 * n), ι x = some v ∧ 2 * n ≤ supDist x z := by
    obtain ⟨x, hx, he⟩ := site_of_embeddedUniform_ne_zero hv
    exact ⟨x, Finset.sdiff_subset hx, he, ((bandSet_nonempty_and_dist z hn).2 x hx).1⟩
  have hout (v : V) (hv : Vn v ≠ 0) :
      ∀ y ∈ closedCube z (8 * m - 1), ι y ≠ some v := by
    obtain ⟨x, hx, he, hd⟩ := hlarge v hv
    intro y hy hey
    have hxy := hf.emb_inj x (AppA1Local261GProof.closedCube_mono z (by omega) hx)
      y (AppA1Local261GProof.closedCube_mono z (by omega) hy) (he.trans hey.symm)
    subst y
    have := (mem_closedCube_iff_supDist _ _ _).mp hy
    omega
  -- The distance between the two supports is at least n, hence at
  -- least either cut radius. This also works for a non-injective exterior.
  have hcross (v : V) (hv : Vn v ≠ 0) (u : V) (hu : Vm u ≠ 0)
      (r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n) : J.pair v u ≤ L * criticalA r := by
    obtain ⟨x, hx, he, hd⟩ := hlarge v hv
    obtain ⟨y, hy, he'⟩ := hsmall u hu
    have := (mem_closedCube_iff_supDist _ _ _).mp hy
    have := supDist_triangle_bc x y z
    exact (fg_pair_mono hj v u).trans (hpair x hx y
      (AppA1Local261GProof.closedCube_mono z (by omega) hy) v u he he' r hr (by omega))
  constructor
  · rintro i ⟨x, hx, he⟩
    have htip (v : V) (hv : Vn v ≠ 0) :
        J.pair i v ≤ B * L * (bandLoss F J ι z m ν) ^ P * Row J i Vm := by
      have hrow : Row J v Vm ≤ L * criticalA m :=
        Row.le_of_support J v hVm hsumM fun u hu => hcross v hv u hu m hm (by omega)
      exact cut_cancel_amplitude (hA m) (bandLoss_ge_one F J hj ι z m ν (hA m))
        hB (Row.nonneg J i hVm) hrow (hcut m hm (by omega) x i v hx he (hout v hv))
    exact ⟨htip, Row.le_of_support J i hVn hsumN htip⟩
  · intro i hi
    have htip (u : V) (hu : Vm u ≠ 0) :
        J.pair i u ≤ B * L * (bandLoss F J ι z n ν) ^ P * Row J i Vn := by
      obtain ⟨y, hy, he⟩ := hsmall u hu
      have hrow : Row J u Vn ≤ L * criticalA n := by
        refine Row.le_of_support J u hVn hsumN fun v hv => ?_
        rw [fg_pair_symm]
        exact hcross v hv u hu n hn le_rfl
      have hcut' := hcut n hn le_rfl y u i hy he hi
      rw [fg_pair_symm J u i, mul_right_comm _ (Row J u Vn) (Row J i Vn)] at hcut'
      exact cut_cancel_amplitude (hA n) (bandLoss_ge_one F J hj ι z n ν (hA n))
        hB (Row.nonneg J i hVn) hrow hcut'
    exact ⟨htip, Row.le_of_support J i hVm hsumM htip⟩

/-- First-arm density and both one-sided row comparisons at consecutive
regularity scales of the paper. No lower bound on either row is required. -/
theorem neighbor_bounds {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hPosPred : HuangPositivePrediction) (hVisit : HuangVisitMoments) :
    ∃ cstar P C ν : ℝ, 0 < cstar ∧ 0 < P ∧ 0 < C ∧ 0 < ν ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        ∀ {V : Type} [Fintype V] [DecidableEq V] (F J : FiniteGraph V)
          (ι : Site → Option V) (z : Site) (m n : ℕ),
          1 ≤ m → n = 2 ^ 18 * m →
          ((20 * n : ℕ) : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ) →
          IsHomogeneousInCube F ι β z (20 * n) → J.IsSubgraph F →
          NeighborBounds F J ι z m n P C ν := by
  obtain ⟨p, hp, hpΔ⟩ :=
    exists_between (show (1 : ℝ) < 2 * Δ by linarith only [h.critical.delta_gt])
  obtain ⟨q, hΔq, hq⟩ :=
    exists_between (show 2 * Δ < 3 / 2 by linarith only [h.critical.delta_lt])
  obtain ⟨c, C, hc, hC, _, hratio⟩ :=
    h.critical.critical_pair_bounds p q hp hpΔ hΔq hq
  have hA := h.critical.criticalA_pos
  have hcomp (r d : ℕ) (hr : 1 ≤ r) (hrd : r ≤ d) :
      criticalA d ≤ c⁻¹ * criticalA r := by
    have hbase : (1 : ℝ) ≤ (d : ℝ) / r :=
      (one_le_div (Nat.cast_pos.mpr hr)).mpr (Nat.cast_le.mpr hrd)
    have hlow : c ≤ criticalA r / criticalA d :=
      (le_mul_of_one_le_right hc.le
        (Real.one_le_rpow hbase (zero_lt_one.trans hp).le)).trans (hratio r d hr hrd).1
    exact (le_inv_mul_iff₀ hc).mpr ((le_div_iff₀ (hA d)).mp hlow)
  obtain ⟨c₁, _, M, _, _, _, hc₁, _, hM, _, _, _, hhom⟩ :=
    hom15_cell_bounds h hp (hpΔ.trans hΔq) hq hc hC hratio
  obtain ⟨c₂, P, B, ν, hc₂, hP, hB, hν, hband⟩ :=
    therm_ordered_band_and_pin_15m h hPosPred hVisit
  have hB' := zero_lt_one.trans_le hB
  refine ⟨min c₁ c₂, P, B * (M * c⁻¹), ν, lt_min hc₁ hc₂, zero_lt_one.trans_le hP,
    mul_pos hB' (mul_pos hM (inv_pos.mpr hc)), hν, ?_⟩
  filter_upwards [hhom, hband] with β hh hb
  intro V _ _ F J ι z m n hm hn hscale hf hj
  have hmn : 6 * m ≤ n := by
    rw [hn]
    exact Nat.mul_le_mul_right _ (by norm_num)
  have hn' : 1 ≤ n := by omega
  have h15 (r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n) :
      IsHomogeneousInCube F ι β z (15 * r) :=
    isHomogeneousInCube_mono (by omega) (AppA1Local261GProof.closedCube_mono z (by omega)) hf
  have hsize (r : ℕ) (hrn : r ≤ n) :
      ((15 * r : ℕ) : ℝ) ≤ min c₁ c₂ * (firstExcessScale β δ : ℝ) :=
    (Nat.cast_le.mpr (by omega : 15 * r ≤ 20 * n)).trans hscale
  refine neighbor_bounds_of_cut hm hmn hf hj hA hB'.le ?_ ?_
  · have hpair := (hh.2 F ι z n hn' ((hsize n le_rfl).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))) (h15 n hn' le_rfl)).1
    intro x hx y hy v u he he' r hr hdist
    rw [mul_assoc]
    exact (hpair x hx y hy v u he he').trans (mul_le_mul_of_nonneg_left
      (hcomp r _ hr (hdist.trans (le_max_right _ _))) hM.le)
  · intro r hr hrn
    exact (hb F J ι z r hr ((hsize r hrn).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)))
        (h15 r hr hrn) hj).1

end IsingOrderedGap.AppAB4
