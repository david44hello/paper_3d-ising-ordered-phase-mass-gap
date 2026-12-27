-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Criteria
public import IsingOrderedGap.Proofs.AppA_B4Pick
public import IsingOrderedGap.Proofs.AppA_B4Budget
public import IsingOrderedGap.Proofs.AppA_B4Goal

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppBB10

open IsingOrderedGap.AppAFull

/-! Joining for the actual two ensembles of Appendix A. The small-scale
density constants are chosen before the number of offsets. The patch
width pays for repeated visits on separated windows. Narrower paths
inside the reserved tubes then give a uniform joining constant. -/

private lemma log_control {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ H : ℝ, ∀ n : ℕ,
      (8 * Real.log ((2 ^ 18 : ℕ) : ℝ))⁻¹ * ε * Real.log H ≤ (n : ℝ) →
      Real.log H ≤ B * n := by
  let a := (8 * Real.log ((2 ^ 18 : ℕ) : ℝ))⁻¹ * ε
  have ha : 0 < a := by
    have hlog := Real.log_pos (show (1 : ℝ) < ((2 ^ 18 : ℕ) : ℝ) by norm_num)
    unfold a
    positivity
  exact ⟨max 1 a⁻¹, le_max_left _ _, fun H n he =>
    (le_inv_mul_iff₀ ha).mpr he |>.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))⟩

private lemma band_base {m₀ j : ℕ} {I : Finset ℕ}
    (hI : I = (range I.card).image (fun i => (2 ^ 18) ^ i * m₀)) (hj : j < I.card) :
    windowScale m₀ j ∈ I := by
  exact hI.symm ▸ (Finset.mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩ :
    windowScale m₀ j ∈ (range I.card).image (fun i => (2 ^ 18) ^ i * m₀))

set_option maxHeartbeats 1300000 in
/-- The common-band inequality with quantitative mass floors, including
the exact sign probability in the two-ghost case. -/
theorem joining_of_estimates {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hpos : HuangPositivePrediction) (hvisit : HuangVisitMoments)
    (hfold : HuangFoldAverage) (htwo : HuangTwoVisit)
    (hrows : SourceRows δ) : Joining δ := by
  obtain ⟨νmax,ca,hνmax,hca,hcap,hcrit⟩ := b4_criteria h hpos hvisit
  obtain ⟨cb,Co,hcb,_,hord⟩ := ordinary_load_bounds h hrows
  obtain ⟨cc,Cg,hcc,_,hghost⟩ := ghost_load_bound h
  obtain ⟨cd,c,C,p,hcd,_,hC,hp,_,hcoll⟩ :=
    collapsedConnectProb_bound.{0} h.critical h.upstream.local_est
  let cstar := min (min ca cb) (min cc cd)
  have hstar : 0 < cstar := lt_min (lt_min hca hcb) (lt_min hcc hcd)
  refine ⟨νmax,cstar,hνmax,hstar,?_⟩
  intro ν hν hν' A V₀ hA hV ε Dstar hε _ _ cI PI P C₁ J₀ G₀ hcI hJ₀ hG₀
  obtain ⟨B,hB,hlog⟩ := log_control hε
  obtain ⟨K,R₀,G,J,L,_,hR₀,hG,hJ,hL,hcrit'⟩ := hcrit A B V₀ hA hB hV
  obtain ⟨l,d,hwin⟩ := exists_window_offsets hL
  obtain ⟨W,hW,hbudget⟩ := exists_load_budget h.critical.criticalA_pos Co Cg cI PI P C₁ J₀ G₀ B
    hcI hJ₀ hG₀
  obtain ⟨q,hq,hcharge⟩ := Family.charge hW hR₀ (Nat.succ_pos d)
  let A₀ : ℕ := (2 ^ 18) ^ d
  obtain ⟨t,ht⟩ := exists_window_width A₀ hq hC hp
  let M := 2 * t * A₀
  have ht₅ := ht.five_le
  have hM : 1 ≤ (M : ℝ) := Nat.one_le_cast.mpr (show 0 < M by unfold M A₀; positivity)
  obtain ⟨t₀,_,hpaths⟩ := Plan.connections_of_routes h hfold htwo hM (by norm_num : (0 : ℝ) < 1000)
  obtain ⟨T,hT,ht₀⟩ := exists_window_subdivision t₀
  let D := 2 * t * T * A₀
  obtain ⟨ce,g,hce,hg,hconnect⟩ := hpaths (D : ℝ) (13 * (16 * D + 1))
  obtain ⟨Mclear,_,hclear⟩ := clearance (c := cstar) hce
  let u := 2 * (G * J)^2
  have hu : 0 < u := by unfold u; positivity
  refine ⟨(g ^ 2 / 2) / (4 * u * u),max 128 (2 * (d+1)),max L (t*T),Mclear,
    by positivity,by omega,by omega,?_⟩
  filter_upwards [hcrit',hord,hghost,hcoll,hconnect] with β hlocal hb hc hd he
  intro N V _ _ F rc ι z C₂ r H I O bands π₁ π₂ ν₁ ν₂ α₁ α₂ η U₁ hC₂ hr hN hf hH hn _
    hnlog hbounds _ hnear hprog hspace hweights hη sπ₁ sπ₂ sν₁ sν₂ sη hIeq hOeq _
    hπ hηsupp hνsupp hα hI hO hIf hOf hgi hgo
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  obtain ⟨m₀,hm,hbnd⟩ := hprog
  have hm₀ : 1 ≤ m₀ := by omega
  have hn₁ : 1 ≤ bands.card := by omega
  have hn₂ : 2 * (d+1) ≤ bands.card := by omega
  have hmemb : m₀ ∈ bands := by
    simpa [windowScale] using band_base hbnd (show 0 < bands.card by omega)
  have hb₀ := (hbounds _ hmemb).2
  have hlogB := hlog H bands.card hnlog
  have hband (j) (hj : j < bands.card) := (hbounds _ (band_base hbnd hj)).2
  have hπ' (v) : (π₁ v ≠ 0 → Within ι z m₀ v) ∧ (π₂ v ≠ 0 → Within ι z m₀ v) :=
    ⟨fun h => (hπ v).1 h _ hmemb,fun h => (hπ v).2 h _ hmemb⟩
  have hη' (x y) (hnz : η x y ≠ 0) := hηsupp x y hnz _ hmemb
  have h20 : 20*r ≤ C₂*r := Nat.mul_le_mul_right _ (by omega)
  have hf20 := isHomogeneousInCube_mono (by omega : 1 ≤ 20*r)
    (AppA1Local261GProof.closedCube_mono z h20) hf
  have hN20 := (Nat.cast_le.mpr h20 : ((20*r : ℕ) : ℝ) ≤ _).trans hN
  have hN' := Nat.cast_nonneg (α := ℝ) N
  have hab := hN.trans (mul_le_mul_of_nonneg_right (min_le_left (min ca cb) (min cc cd)) hN')
  have hcd' := hN.trans (mul_le_mul_of_nonneg_right (min_le_right (min ca cb) (min cc cd)) hN')
  have hsa := (Nat.cast_le.mpr h20 : ((20*r : ℕ) : ℝ) ≤ _).trans
    (hab.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hN'))
  have hsb := hab.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hN')
  have hsc := hcd'.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hN')
  have hsd := (Nat.cast_le.mpr h20 : ((20*r : ℕ) : ℝ) ≤ _).trans
    (hcd'.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hN'))
  have hse (j) (hj : j < bands.card) := hclear N r _ hN20 (hspace _ (band_base hbnd hj))
  obtain ⟨hli,hlo⟩ := hbudget hb hc hn₁ hn₂ F rc ι z C₂ r m₀ H I O π₁ π₂ ν₁ ν₂ α₁ α₂ η
    hC₂ hr hsb hsc hf hm₀ hb₀ hH (hnear _ hmemb).2.2 hlogB hweights hη sπ₁ sπ₂ sν₁ sν₂ sη
    hπ' hη' hνsupp hα hI hO hIf hOf
  obtain ⟨⟨GI,hi,hmi⟩,⟨GO,ho,hmo⟩⟩ :=
    exists_fit_both F rc ι z hm₀ hbnd hH hlogB h.critical.criticalA_pos hgi hgo
  obtain ⟨hl,hΓ,hreg⟩ := hlocal
  have hdef := hreg F ι z r bands.card m₀ ν hν hν' hsa hf20 (by omega) hm₀ hband
  obtain ⟨P₁,P₂,hs⟩ := prepare_series (m₀ := m₀) (n := bands.card) (g := g) hwin ht hT ht₀
    (by omega) (by omega) (by omega) hband hf20 hsa hl hΓ he hse h.critical hG hJ
    (hν'.trans hcap) (zero_le_one.trans hR₀)
  have hdl := hwin.span
  exact hs.join rc hn₂ (by omega) hband hm₀ (zero_le_one.trans hR₀) hf20 hsd hdef
    (hcharge hC.le hd) hweights hη sν₁ sν₂ sη hπ' hη' hνsupp hα hI hO
    h.critical.criticalA_pos hu hg hIeq hOeq GI GO hi hmi ho hmo hli hlo

end IsingOrderedGap.AppAB4
