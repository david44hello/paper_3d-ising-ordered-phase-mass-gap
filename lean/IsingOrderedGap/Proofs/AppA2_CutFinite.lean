-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.JoiningBridge
public import IsingOrderedGap.Proofs.AppA2_Hilbert
public import IsingOrderedGap.Proofs.AppA2_CutBoundary
public import IsingOrderedGap.Proofs.AppA2_CutEmbed
public import IsingOrderedGap.Proofs.AppA2_CutMoments
public import IsingOrderedGap.Proofs.AppA2_CutPin

/-! # The boundary-cluster cut, Proposition A.14

Use the separator on a finite plus box. Its random-current sum splits at a logarithmic
loss, uniformly in the choice of grid. The thermodynamic limit is taken at fixed scales.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped BigOperators

namespace IsingOrderedGap.AppA2OrderPropA14

private lemma cut_lift {n : ℕ} {Q : Finset Site}
    (hQ : Q ⊆ cube n) (x : Site) (hx : x ∈ Q) :
    (cutEmb n x).isSome := by simp [cutEmb, hQ hx]

private lemma cut_grid_box {w : Site} {s L : ℕ}
    (hw : w ∈ closedCube 0 (3 * L)) {b : ℕ} (hb : b ≤ 9600 * s) :
    closedCube w b ⊆ closedCube 0 (3 * L + 9600 * s) := by
  intro x hx
  refine (mem_closedCube_iff_supDist _ _ _).mpr ?_
  have h1 := (mem_closedCube_iff_supDist _ _ _).mp hw
  have h2 := (mem_closedCube_iff_supDist _ _ _).mp hx
  have h3 := supDist_triangle x w 0
  omega

private lemma cut_ghost_pair_symm {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (v : cube n) :
    (plusBoxGhostGraph β hβ (cube n)).pair none (some v) =
      plusBoxExpect β (cube n) (fun σ => spin (σ v.1)) := by
  refine Eq.trans ?_ ((plusBoxGhostGraph_properties β hβ (cube n)).2.1 v)
  unfold FiniteGraph.pair
  exact congrArg _ (funext fun _ => mul_comm _ _)

private lemma cut_zero_ghost (n : ℕ) (Q : Finset Site) :
    cutMark n Q none = 0 := by
  by_contra h
  obtain ⟨x, _, hx, hbad⟩ := cutMark_support h
  cases hbad

private lemma cut_boundary_cov {β H : ℝ} {r s L n : ℕ} {G : Finset Site}
    (hs : 1 ≤ s) (hsL : s ≤ L) (hR : 10 * L ≤ ⌊H ^ (10 : ℝ) * (r : ℝ)⌋₊)
    (hG : G ⊆ closedCube 0 (3 * L))
    (hsep : ∀ w₁ ∈ G, ∀ w₂ ∈ G, w₁ ≠ w₂ → s ≤ supDist w₁ w₂)
    (htrans : ∀ x y z : Site, truncPair β (x + z) (y + z) = truncPair β x y)
    (hT : ∀ x y : Site, 0 ≤ truncPair β x y)
    (hchi : (∑ a ∈ closedCube 0 ⌊H ^ (10 : ℝ) * (r : ℝ)⌋₊,
        truncPair β 0 a) ≤ H ^ 7 * (r : ℝ) ^ 3 * criticalA r)
    (hQ : closedCube 0 s ⊆ cube n)
    (hB : ∀ w ∈ G, bandSet w s ⊆ cube n)
    (hcov : ∀ x ∈ cube n, ∀ y ∈ cube n, plusBoxCov β (cube n) x y ≤ truncPair β x y) :
    (∑ w ∈ G, ∑ x ∈ closedCube 0 s, ∑ y ∈ bandSet w s,
      uniformWeight (closedCube 0 s) x * uniformWeight (bandSet w s) y *
        plusBoxCov β (cube n) x y) ≤
      (15 : ℝ) ^ 3 * ((s : ℝ) ^ 3)⁻¹ * (H ^ 7 * (r : ℝ) ^ 3 * criticalA r) := by
  refine le_trans ?_ (sum_grid_band_truncPair_le_of_chi hs hsL hR hG hsep htrans hT hchi)
  exact Finset.sum_le_sum fun w hw => Finset.sum_le_sum fun x hx =>
    Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
      (hcov x (hQ hx) y (hB w hw hy))
      (mul_nonneg (cut_weight_nonneg _ _) (cut_weight_nonneg _ _))

set_option maxHeartbeats 1500000 in
/-- Boundary-cut estimate with the infinite-volume three-spin covariance on the right.
The smallness conditions on the scale are uniform in H. -/
theorem prop_A_14_after_cut {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hPrior : AppAFull.AppAPriorPaperCitations Δ E δ) :
    ∃ cstar Ccl Ctail Cd Cb K P : ℝ,
      0 < cstar ∧ 1 ≤ Ccl ∧ 1 ≤ Ctail ∧ 0 < Cd ∧ 1 ≤ Cb ∧ 1 ≤ K ∧ 1 ≤ P ∧
      ∀ᶠ β : ℝ in 𝓝[>] criticalCoupling,
        ∀ (r s L : ℕ) (H : ℝ),
          let m := spontMag β
          let A := criticalA r
          let As := criticalA s
          0 < m → m ^ 2 ≤ As → 0 < H → 1 ≤ Real.log H →
          1 ≤ s → 100 * s ≤ L → s ≤ firstExcessScale β δ →
          ((9600 * s : ℕ) : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ) →
          10 * L ≤ ⌊H ^ (10 : ℝ) * (r : ℝ)⌋₊ →
          (∑ a ∈ closedCube 0 ⌊H ^ (10 : ℝ) * (r : ℝ)⌋₊, truncPair β 0 a) ≤
            H ^ 7 * (r : ℝ) ^ 3 * A →
          m ≤ Ccl * (m ^ 2 / As) * m +
            Ccl * (m / As) * ((s : ℝ) / (L : ℝ)) *
              (15 ^ 3 * ((s : ℝ) ^ 3)⁻¹ * (H ^ 7 * (r : ℝ) ^ 3 * A)) +
            Ccl * (m / As) *
              ((Ccl * ((L : ℝ) / (s : ℝ)) ^ 3) ^ 2 *
                  (Ctail * H ^ (-(200 : ℝ)) * ((Cd + 4) * As)) +
                (Cb ^ 2 * ((K * Real.log H) ^ P) ^ 2 * (2 * m) / As) *
                  (((51 : ℝ) ^ 3 * 5 ^ 3 * 61 ^ 6) * ((s : ℝ) ^ 3)⁻¹ *
                    cutCubeSum β s L)) := by
  obtain ⟨cp, P, Cb, ν₀, hcp, hP, hCb, hν, hpin_ev⟩ := cut_band_and_pin h hPrior
  obtain ⟨cs, Ccl, hcs, hCcl, hsep_ev⟩ := cut_cluster_separator h hPrior
  obtain ⟨ct, Ctail, K, hct, hCt, hK, htail_ev⟩ :=
    AppAFull.one_band_loss_tail h hPrior hν
  obtain ⟨Cd, hCd, hfc_ev⟩ := fact_c_lowtemp_weighted_cov h (D_dens := 1) zero_lt_one
  refine ⟨min (min cp ct) cs, Ccl, Ctail, Cd, Cb, K, P, lt_min (lt_min hcp hct) hcs, hCcl, hCt, hCd,
    hCb, hK, hP, ?_⟩
  filter_upwards [hpin_ev, hsep_ev, htail_ev, hfc_ev, h.upstream.plus_state_exists,
    h.upstream.plus_state_trans_inv, h.upstream.plus_trans_inv, h.upstream.truncPair_nonneg,
    (H_cov_triangle_eventually h), self_mem_nhdsWithin] with
    β hpin hsep htail hfc hplus htrans hpairs hT hhilbert hβgt
  intro r s L H m A As hm hmAs hH hlog hs hL hsN hall hR hchi
  have hsize := hall.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  have hsep_size : ((20 * s : ℕ) : ℝ) ≤ cs * (firstExcessScale β δ : ℝ) :=
    (Nat.cast_le.mpr (by omega : 20 * s ≤ 9600 * s)).trans
      (hall.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)))
  have hβ : 0 ≤ β := criticalCoupling_nonneg.trans (show criticalCoupling < β from hβgt).le
  have hAs : 0 < As := h.critical.criticalA_pos _
  have hc : 0 < Ccl := zero_lt_one.trans_le hCcl
  have hctail : 0 < Ctail := zero_lt_one.trans_le hCt
  have hcb : 0 < Cb := zero_lt_one.trans_le hCb
  have hpin_size : ((20 * s : ℕ) : ℝ) ≤ cp * (firstExcessScale β δ : ℝ) :=
    (Nat.cast_le.mpr (by omega : 20 * s ≤ 9600 * s)).trans
      (hsize.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)))
  have htail_size : ((9600 * s : ℕ) : ℝ) ≤ ct * (firstExcessScale β δ : ℝ) :=
    hsize.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
  have hfc_s : ∀ (U : Finset Site) (V : Site → ℝ),
      (∀ x, 0 ≤ V x) → (∑ x ∈ U, V x = 1) → (∀ x ∈ U, V x ≤ 1 / (s : ℝ) ^ 3) →
      ∑ x ∈ U, ∑ y ∈ U, V x * V y * truncPair β x y ≤ Cd * criticalA s := by
    intro U V hV hsum hd
    simpa only [div_one] using (hfc s 1 U V hs hsN le_rfl hV hsum
      (by simpa only [one_mul] using hd)).2
  let Q := closedCube 0 s
  have hQcard : s ^ 3 ≤ Q.card := by
    rw [show Q = closedCube 0 s from rfl, card_closedCube_eq]
    exact Nat.pow_le_pow_left (by omega) 3
  let M : ℕ → ℝ := fun n => ∑ x ∈ Q, uniformWeight Q x *
    plusBoxExpect β (cube n) (fun τ => spin (τ x))
  have htM : Tendsto M atTop (𝓝 m) := by
    have ht := tendsto_finset_sum Q fun x _ => (cut_spin_limit hplus htrans x).const_mul
      (uniformWeight Q x)
    rw [← Finset.sum_mul, cut_weight_sum ((pow_pos (show 0 < s from hs) 3).trans_le hQcard),
      one_mul] at ht
    exact ht
  have hHnn : ∀ a x y, 0 ≤ H_cov β a x y := fun a x y => (hhilbert a x y y).1
  refine cut_limit_of_finite_grids hβ hs (by omega : s ≤ L) hplus htrans hHnn htM
    (C₁ := Ccl * (m ^ 2 / As))
    (C₂ := Ccl * (m / As) * ((s : ℝ) / (L : ℝ)) *
      (15 ^ 3 * ((s : ℝ) ^ 3)⁻¹ * (H ^ 7 * (r : ℝ) ^ 3 * A)))
    (C₃ := Ccl * (m / As))
    (C₄ := (Ccl * ((L : ℝ) / (s : ℝ)) ^ 3) ^ 2 *
      (Ctail * H ^ (-(200 : ℝ)) * ((Cd + 4) * As)))
    (C₅ := Cb ^ 2 * ((K * Real.log H) ^ P) ^ 2 * (2 * m) / As)
    (by positivity) (by positivity) ?_
  let W := closedCube 0 (3 * L + 9600 * s)
  have hall : ∀ x ∈ W, ∀ᶠ n : ℕ in atTop,
      |plusBoxExpect β (cube n) (fun σ => spin (σ x))| ≤ 2 * m := by
    intro x _
    have hlim := (cut_spin_limit hplus htrans x).abs
    have hlt : |spontMag β| < 2 * m := by
      change |m| < 2 * m
      rw [abs_of_pos hm]
      linarith only [hm]
    exact hlim.eventually (ge_mem_nhds hlt)
  rw [← Filter.eventually_all_finset W] at hall
  filter_upwards [hall, eventually_ge_atTop (4 * L + 9600 * s + 1)] with n hmean hn
  let F := plusBoxGhostGraph β hβ (cube n)
  have hW : W ⊆ cube n := by
    rw [show cube n = closedCube 0 n by unfold cube closedCube; simp]
    exact AppA1Local261GProof.closedCube_mono 0 (by omega)
  have hQW : Q ⊆ W := AppA1Local261GProof.closedCube_mono 0 (by omega)
  have hQ := hQW.trans hW
  have hcov : ∀ x ∈ cube n, ∀ y ∈ cube n, plusBoxCov β (cube n) x y ≤ truncPair β x y :=
    fun _ hx _ hy => plusBoxCov_le_truncPair hβ hplus htrans _ hx hy
  have hsecond {U : Finset Site} (hu : U ⊆ W) (hcard : s ^ 3 ≤ U.card) :
      F.pairMeasure (cutMark n U) (cutMark n U) ≤ (Cd + 4) * As := by
    refine (cutMark_second hβ (hu.trans hW)).trans_le ?_
    exact cut_second_moment hs hcard hmAs hm (fun x hx => hmean x (hu hx))
      (fun x hx y hy => hcov x (hW (hu hx)) y (hW (hu hy))) hfc_s
  have hpair : ∀ x ∈ W, ∀ hx : x ∈ cube n, F.pair (some ⟨x, hx⟩) none ≤ 2 * m :=
    fun x hx hx' => ((plusBoxGhostGraph_properties β hβ (cube n)).2.1
      ⟨x, hx'⟩).trans_le ((le_abs_self _).trans (hmean x hx))
  obtain ⟨rc⟩ := h.appA1.exists_rc_model F
  obtain ⟨G, Pr, hG, hcard, hdis, hPr, hcut⟩ :=
    hsep hβ n s L hs hL (by omega) hsep_size rc m hm
      (fun x hx => hpair x (AppA1Local261GProof.closedCube_mono 0 (by omega :
        3 * L + 20 * s ≤ 3 * L + 9600 * s) hx))
  refine ⟨G, hG, hdis, ?_⟩
  have hband : ∀ w ∈ G, bandSet w s ⊆ W :=
    fun w hw => Finset.sdiff_subset.trans (cut_grid_box (hG hw) (by omega : 6 * s ≤ 9600 * s))
  have hbound := cut_boundary_cov hs (by omega : s ≤ L) hR hG hdis
    (fun x y z => (hpairs x y z).2) hT hchi hQ (fun w hw => (hband w hw).trans hW) hcov
  rw [← show F.pairMeasure (cutMark n Q) (fun v => if v = none then 1 else 0) = M n
    from cutMark_ghost hβ hQ]
  refine hcut.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hbound (by positivity)))
    (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  let X (w z : Site) := ∑ D : Finset (Option (cube n)),
    compWeightMeasure rc (cutMark n Q) (cutMark n (bandSet w s)) D * Pr D z
  let Y (w z : Site) := ∑ u ∈ Q, ∑ v ∈ bandSet w s, ∑ t ∈ bandSet z s,
    uniformWeight Q u * uniformWeight (bandSet w s) v *
      uniformWeight (bandSet z s) t * cutBoxCov β n u v t
  refine cut_grid_error_sum (s := s) (X := X) (Y := Y) (B := Ccl * ((L : ℝ) / (s : ℝ)) ^ 3)
    (T := Ctail * H ^ (-(200 : ℝ)) * ((Cd + 4) * As))
    (C := Cb ^ 2 * ((K * Real.log H) ^ P) ^ 2 * (2 * m) / As)
    hcard (by positivity) ?_
  intro w hw z hz
  have hhom (b : ℕ) (hb : 1 ≤ b) (hb' : b ≤ 9600 * s) :
      IsHomogeneousInCube F (cutEmb n) β z b := by
    have hzB := (cut_grid_box (hG hz) hb').trans hW
    refine (plusBoxGhostGraph_properties β hβ (cube n)).2.2.2 hb hzB ?_
    intro x hx
    have hneigh := closedCube_neighbours_subset z (b - 1) hx
    rw [Nat.sub_add_cancel hb] at hneigh
    exact hneigh.trans hzB
  have hpin' := hpin F
  have hghost : ∀ x, cutEmb n x ≠ some none := by
    intro x
    unfold cutEmb
    split <;> simp
  let U := embeddedFinset (cutEmb n) (closedCube z s)
  have hnonempty : U.Nonempty := by
    have hz0 : z ∈ closedCube z s := by
      simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc]
      intro i
      omega
    have hzΛ := hW (cut_grid_box (hG hz) (by omega : s ≤ 9600 * s) hz0)
    exact ⟨some ⟨z, hzΛ⟩, (mem_embeddedFinset _ _ _).mpr ⟨z, hz0, by simp [cutEmb, hzΛ]⟩⟩
  have hg : none ∉ U := by
    intro hmem
    obtain ⟨x, _, hx⟩ := (mem_embeddedFinset _ _ _).mp hmem
    exact hghost x hx
  have hνsum : ∑ v, cutMark n (bandSet z s) v = 1 :=
    AppAFull.embeddedUniform_sum_eq_one (cutEmb n) (bandSet z s)
      (Finset.card_pos.mp ((pow_pos (show 0 < s from hs) 3).trans_le (card_bandSet_ge z hs)))
      (cut_lift ((hband z hz).trans hW))
  have hνpair : ∀ v, cutMark n (bandSet z s) v ≠ 0 → F.pair none v ≤ 2 * m := by
    intro v hv
    obtain ⟨x, hx, hxΛ, rfl⟩ := cutMark_support hv
    exact (cut_ghost_pair_symm hβ ⟨x, hxΛ⟩).trans_le
      ((le_abs_self _).trans (hmean x (hband z hz hx)))
  have hnn (S : Finset Site) : ∀ v, 0 ≤ cutMark n S v :=
    AppAFull.embeddedUniform_nonneg (cutEmb n) S
  have hcutpin := cut_pin_pair_bound rc (cutEmb n) none (cutMark n Q)
    (cutMark n (bandSet w s)) z s (fun D => Pr D z)
    (K := K) (H := H) (ν₀ := ν₀) hAs hm hP hCb hCt hCd hK hH hlog (hnn _) (hnn _)
    (hsecond hQW hQcard) (hsecond (hband w hw) (card_bandSet_ge w hs))
    hνsum (cut_zero_ghost _ _) hνpair hg (fun D => hPr D z)
    (fun J hJ => (hpin' J (cutEmb n) z s hs hpin_size (hhom _ (by omega) (by omega)) hJ).2
      U none hnonempty (fun v hv => (mem_embeddedFinset _ _ _).mp hv) (fun x _ => hghost x))
    (htail F rc (cutEmb n) z s H hs htail_size (hhom _ (by omega) le_rfl)
      hH hlog _ _ (fun v => ⟨hnn _ v, hnn _ v⟩))
  exact hcutpin.trans_eq (congrArg (fun v : ℝ =>
    Ctail * H ^ (-(200 : ℝ)) * ((Cd + 4) * As) +
    Cb ^ 2 * ((K * Real.log H) ^ P) ^ 2 * (2 * m) / As * v)
    (cutMark_cov hβ hQ ((hband w hw).trans hW) ((hband z hz).trans hW)))

end IsingOrderedGap.AppA2OrderPropA14
