-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_Full
public import IsingOrderedGap.Proofs.AppB_B3Switch
public import IsingOrderedGap.Proofs.AppA_A3BandCut
import all IsingOrderedGap.Proofs.AppA_Identities
import all IsingOrderedGap.Proofs.AppA_LossMatrix

/-!
# Appendix B.3 Collapsed-Boundary Estimates Discharge (`B9`: `ordered_A3_therm_56_collapsed`)

Proves the collapsed-boundary estimate (version 3 Lemma B.3, lines 477–480 &
1057–1068) completely from `Stage1PublishedInputs Δ E δ`, verbatim generic finite-graph
`HuangPositivePrediction` (`Huang` Theorem 4.6), and verbatim generic finite-graph
`HuangVisitMoments` (`Huang` eqs. `(2.4), (2.7)`), using `AppB_B3Switch` and
`AppA_A3BandCut.therm_ordered_band_and_pin_15m`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppBB3Collapsed

open IsingOrderedGap.AppAFull
open IsingOrderedGap.AppBFull
open IsingOrderedGap.RandomCurrentMeet

/-! ### 1. Geometry of `boxSubFiniteGraph`, `boxSubCube`, `boxSubBdry`, and `F_col` -/

private lemma supDist_symm_b3 (x y : Site) : supDist x y = supDist y x := by
  unfold supDist supNorm
  refine Finset.sup_congr rfl fun i _ => ?_
  have h : (x - y) i = -((y - x) i) := by simp [Pi.sub_apply]
  rw [h, Int.natAbs_neg]

private lemma supDist_triangle_b3 (x y z : Site) : supDist x z ≤ supDist x y + supDist y z := by
  unfold supDist supNorm
  refine Finset.sup_le fun i _ => ?_
  have h1 : ((x - y) i).natAbs ≤ Finset.univ.sup fun j : Fin 3 => ((x - y) j).natAbs :=
    Finset.le_sup (f := fun j : Fin 3 => ((x - y) j).natAbs) (Finset.mem_univ i)
  have h2 : ((y - z) i).natAbs ≤ Finset.univ.sup fun j : Fin 3 => ((y - z) j).natAbs :=
    Finset.le_sup (f := fun j : Fin 3 => ((y - z) j).natAbs) (Finset.mem_univ i)
  have hadd : (x - z) i = (x - y) i + (y - z) i := by simp [Pi.sub_apply]
  rw [hadd]
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add h1 h2)

private lemma adj_symm_b3 {x y : Site} (h : Adjacent x y) : Adjacent y x := by
  unfold Adjacent at h ⊢
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => abs_sub_comm _ _

private lemma supDist_adj_eq_one_b3 {x y : Site} (h : Adjacent x y) : supDist x y = 1 := by
  unfold Adjacent at h
  have hle : ∀ i : Fin 3, ((x - y) i).natAbs ≤ 1 := fun i => by
    have hi : |x i - y i| ≤ ∑ j : Fin 3, |x j - y j| :=
      Finset.single_le_sum (f := fun j : Fin 3 => |x j - y j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    rw [h] at hi
    have hsub : (x - y) i = x i - y i := rfl
    rw [hsub]
    have habs : ((x i - y i).natAbs : ℤ) = |x i - y i| := Int.natCast_natAbs _
    omega
  have hex : ∃ i : Fin 3, ((x - y) i).natAbs = 1 := by
    by_contra hall; push Not at hall
    have h0 : ∀ i : Fin 3, |x i - y i| = 0 := fun i => by
      have h1 := hle i; have h2 := hall i
      have hsub : (x - y) i = x i - y i := rfl
      rw [hsub] at h1 h2
      have habs : ((x i - y i).natAbs : ℤ) = |x i - y i| := Int.natCast_natAbs _
      omega
    have hsum0 : (∑ i : Fin 3, |x i - y i|) = 0 := Finset.sum_eq_zero fun i _ => h0 i
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  unfold supDist supNorm
  apply le_antisymm
  · exact Finset.sup_le fun i _ => hle i
  · exact hi₀ ▸ Finset.le_sup (f := fun j : Fin 3 => ((x - y) j).natAbs) (Finset.mem_univ i₀)

private lemma mem_closedCube_iff_supDist_b3 (z x : Site) (r : ℕ) :
    x ∈ closedCube z r ↔ supDist x z ≤ r := by
  unfold closedCube supDist supNorm
  rw [Fintype.mem_piFinset]
  constructor
  · intro h
    refine Finset.sup_le fun i _ => ?_
    have hi := Finset.mem_Icc.mp (h i)
    have hsub : (x - z) i = x i - z i := rfl
    rw [hsub]; omega
  · intro h i
    have hi : ((x - z) i).natAbs ≤ r :=
      (Finset.le_sup (f := fun j : Fin 3 => ((x - z) j).natAbs) (Finset.mem_univ i)).trans h
    have hsub : (x - z) i = x i - z i := rfl
    rw [hsub] at hi
    exact Finset.mem_Icc.mpr (by omega)

/-- Every adjacent pair in `cube M_box` corresponds to a unique `BoxEdge M_box`. -/
private lemma boxSubFiniteGraph_const_eq (M_box : ℕ) (c : ℝ) (hc : 0 ≤ c) (a b : cube M_box) :
    (boxSubFiniteGraph M_box (fun _ => c) (fun _ => hc)).J a b =
      if Adjacent a.1 b.1 then c else 0 := by
  unfold boxSubFiniteGraph
  dsimp only
  by_cases hadj : Adjacent a.1 b.1
  · rw [if_pos hadj]
    -- Find the unique coordinate `dir` where `|a.1 dir - b.1 dir| = 1`.
    have hdir : ∃ dir : Fin 3, |a.1 dir - b.1 dir| = 1 ∧ ∀ j : Fin 3, j ≠ dir → a.1 j = b.1 j := by
      unfold Adjacent at hadj
      have hle : ∀ i : Fin 3, |a.1 i - b.1 i| ≤ 1 := fun i => by
        have hi := Finset.single_le_sum (f := fun j : Fin 3 => |a.1 j - b.1 j|)
          (fun j _ => abs_nonneg _) (Finset.mem_univ i)
        omega
      have hex : ∃ dir : Fin 3, |a.1 dir - b.1 dir| = 1 := by
        by_contra hall; push Not at hall
        have h0 : ∀ i : Fin 3, |a.1 i - b.1 i| = 0 := fun i => by
          have := hle i; have := hall i; have := abs_nonneg (a.1 i - b.1 i); omega
        have hs : (∑ i : Fin 3, |a.1 i - b.1 i|) = 0 := Finset.sum_eq_zero fun i _ => h0 i
        omega
      obtain ⟨dir, hdir1⟩ := hex
      refine ⟨dir, hdir1, fun j hj => ?_⟩
      have hrest : (∑ i ∈ Finset.univ.erase dir, |a.1 i - b.1 i|) = 0 := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin 3 => |a.1 i - b.1 i|)
          (Finset.mem_univ dir)
        omega
      have hj0 : |a.1 j - b.1 j| = 0 := by
        have hge : 0 ≤ |a.1 j - b.1 j| := abs_nonneg _
        have hle0 : |a.1 j - b.1 j| ≤ ∑ i ∈ Finset.univ.erase dir, |a.1 i - b.1 i| :=
          Finset.single_le_sum (f := fun i : Fin 3 => |a.1 i - b.1 i|)
            (fun i _ => abs_nonneg _) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        omega
      have hj_sub : a.1 j - b.1 j = 0 := abs_eq_zero.mp hj0
      omega
    obtain ⟨dir, hdir1, hdir_eq⟩ := hdir
    -- Construct the unique `e₀ : BoxEdge M_box` connecting `a` and `b`.
    have hstep_uniq : ∀ e : BoxEdge M_box,
        (((boxEdgeGraph 0 M_box).u e = a ∧ (boxEdgeGraph 0 M_box).v e = b) ∨
         ((boxEdgeGraph 0 M_box).u e = b ∧ (boxEdgeGraph 0 M_box).v e = a)) →
        e.1.2 = dir ∧
        ((b.1 dir = a.1 dir + 1 ∧ e.1.1 = a) ∨ (a.1 dir = b.1 dir + 1 ∧ e.1.1 = b)) := by
      intro e he
      have hve : ((boxEdgeGraph 0 M_box).v e).1 = ((boxEdgeGraph 0 M_box).u e).1 + Pi.single e.1.2 (1 : ℤ) := rfl
      rcases he with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have hdiff : b.1 = a.1 + Pi.single e.1.2 (1 : ℤ) := by
          rw [← hv, ← hu]; exact hve
        have hdir_e : e.1.2 = dir := by
          by_contra hne
          have h0 := hdir_eq e.1.2 hne
          have h1 := congrFun hdiff e.1.2
          simp [Pi.add_apply, Pi.single_eq_same] at h1
          omega
        refine ⟨hdir_e, Or.inl ⟨?_, hu⟩⟩
        have h1 := congrFun hdiff dir
        rw [hdir_e] at h1
        simpa [Pi.add_apply, Pi.single_eq_same] using h1
      · have hdiff : a.1 = b.1 + Pi.single e.1.2 (1 : ℤ) := by
          rw [← hv, ← hu]; exact hve
        have hdir_e : e.1.2 = dir := by
          by_contra hne
          have h0 := hdir_eq e.1.2 hne
          have h1 := congrFun hdiff e.1.2
          simp [Pi.add_apply, Pi.single_eq_same] at h1
          omega
        refine ⟨hdir_e, Or.inr ⟨?_, hu⟩⟩
        have h1 := congrFun hdiff dir
        rw [hdir_e] at h1
        simpa [Pi.add_apply, Pi.single_eq_same] using h1
    have hba_or_hab : b.1 dir = a.1 dir + 1 ∨ a.1 dir = b.1 dir + 1 := by
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hdir1 with h | h
      · right; omega
      · left; omega
    rcases hba_or_hab with hba | hab
    · have hb_eq : a.1 + Pi.single dir (1 : ℤ) = b.1 := funext fun j => by
        by_cases hj : j = dir
        · subst hj; simp [Pi.add_apply, Pi.single_eq_same, hba]
        · simp [Pi.add_apply, Pi.single_eq_of_ne hj, hdir_eq j hj]
      let e₀ : BoxEdge M_box := ⟨(a, dir), hb_eq ▸ b.2⟩
      rw [Finset.sum_eq_single e₀]
      · have hu0 : (boxEdgeGraph 0 M_box).u e₀ = a := rfl
        have hv0 : (boxEdgeGraph 0 M_box).v e₀ = b := Subtype.ext hb_eq
        rw [if_pos (Or.inl ⟨hu0, hv0⟩)]
      · intro e _ hne
        rw [if_neg]
        intro hcond
        obtain ⟨hd, hcase⟩ := hstep_uniq e hcond
        rcases hcase with ⟨_, hu⟩ | ⟨hcontra, _⟩
        · apply hne; apply Subtype.ext; exact Prod.ext hu hd
        · omega
      · intro h; exact absurd (Finset.mem_univ _) h
    · have ha_eq : b.1 + Pi.single dir (1 : ℤ) = a.1 := funext fun j => by
        by_cases hj : j = dir
        · subst hj; simp [Pi.add_apply, Pi.single_eq_same, hab]
        · simp [Pi.add_apply, Pi.single_eq_of_ne hj, (hdir_eq j hj).symm]
      let e₀ : BoxEdge M_box := ⟨(b, dir), ha_eq ▸ a.2⟩
      rw [Finset.sum_eq_single e₀]
      · have hu0 : (boxEdgeGraph 0 M_box).u e₀ = b := rfl
        have hv0 : (boxEdgeGraph 0 M_box).v e₀ = a := Subtype.ext ha_eq
        rw [if_pos (Or.inr ⟨hu0, hv0⟩)]
      · intro e _ hne
        rw [if_neg]
        intro hcond
        obtain ⟨hd, hcase⟩ := hstep_uniq e hcond
        rcases hcase with ⟨hcontra, _⟩ | ⟨_, hu⟩
        · omega
        · apply hne; apply Subtype.ext; exact Prod.ext hu hd
      · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hadj]
    refine Finset.sum_eq_zero fun e _ => if_neg ?_
    rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · have h1 := adjacent_of_boxEdge M_box e
      rw [hu, hv] at h1; exact hadj h1
    · have h1 := adjacent_of_boxEdge M_box e
      rw [hu, hv] at h1; exact hadj (adj_symm_b3 h1)

private lemma boxSubFiniteGraph_zero_of_not_adj (M_box : ℕ) (K_sub : BoxEdge M_box → ℝ)
    (hK_nn : ∀ e, 0 ≤ K_sub e) {a b : cube M_box} (hnadj : ¬ Adjacent a.1 b.1) :
    (boxSubFiniteGraph M_box K_sub hK_nn).J a b = 0 := by
  unfold boxSubFiniteGraph; dsimp only
  refine Finset.sum_eq_zero fun e _ => if_neg ?_
  rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
  · have h1 := adjacent_of_boxEdge M_box e; rw [hu, hv] at h1; exact hnadj h1
  · have h1 := adjacent_of_boxEdge M_box e; rw [hu, hv] at h1; exact hnadj (adj_symm_b3 h1)

private lemma mem_boxSubBdry_iff_supDist {M_box : ℕ} {y : Site} {R : ℕ} (hR : 1 ≤ R)
    (w : cube M_box) :
    w ∈ boxSubBdry M_box y R ↔ supDist w.1 y = R := by
  rw [mem_boxSubBdry_iff, mem_boxSubCube_iff, mem_closedCube_iff_supDist_b3]
  constructor
  · rintro ⟨hle, z, hadj, hznot⟩
    rw [mem_closedCube_iff_supDist_b3] at hznot
    have h1 := supDist_adj_eq_one_b3 hadj
    have htri := supDist_triangle_b3 z w.1 y
    rw [supDist_symm_b3 z w.1] at htri
    omega
  · intro heq
    refine ⟨heq.le, ?_⟩
    -- Pick a coordinate `i` attaining `((w.1 - y) i).natAbs = R` and step 1 unit further from `y`.
    have hex : ∃ i : Fin 3, ((w.1 - y) i).natAbs = R := by
      unfold supDist supNorm at heq
      have hne : (Finset.univ : Finset (Fin 3)).Nonempty := ⟨0, Finset.mem_univ 0⟩
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun j : Fin 3 => ((w.1 - y) j).natAbs)
      exact ⟨i, by omega⟩
    obtain ⟨i₀, hi₀⟩ := hex
    let step : ℤ := if y i₀ ≤ w.1 i₀ then 1 else -1
    let z : Site := w.1 + Pi.single i₀ step
    have hadj : Adjacent w.1 z := by
      unfold Adjacent
      rw [Finset.sum_eq_single i₀]
      · dsimp [z, step]; simp [Pi.add_apply, Pi.single_eq_same]
        split_ifs <;> norm_num
      · intro j _ hj; dsimp [z]; simp [Pi.add_apply, Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hznot : z ∉ closedCube y R := by
      rw [mem_closedCube_iff_supDist_b3]
      have hdist : R + 1 ≤ ((z - y) i₀).natAbs := by
        have hsub : (w.1 - y) i₀ = w.1 i₀ - y i₀ := rfl
        have hsubz : (z - y) i₀ = (w.1 i₀ - y i₀) + step := by
          dsimp [z]; simp [Pi.sub_apply, Pi.add_apply, Pi.single_eq_same]; ring
        rw [hsub] at hi₀; rw [hsubz]
        dsimp [step]; split_ifs <;> omega
      have hsup : ((z - y) i₀).natAbs ≤ supDist z y :=
        Finset.le_sup (f := fun j : Fin 3 => ((z - y) j).natAbs) (Finset.mem_univ i₀)
      omega
    exact ⟨z, hadj, hznot⟩

private lemma mem_boxSubU_sdiff_L_iff {M_box : ℕ} {y : Site} {R : ℕ} (hR : 1 ≤ R)
    (w : cube M_box) :
    w ∈ boxSubCube M_box y R \ boxSubBdry M_box y R ↔ supDist w.1 y ≤ R - 1 := by
  rw [Finset.mem_sdiff, mem_boxSubCube_iff, mem_closedCube_iff_supDist_b3,
      mem_boxSubBdry_iff_supDist hR]
  omega

/-- `F_col` is homogeneous in `closedCube y (15 * m)` for `1 ≤ m`, `16 * m ≤ r / 4`, `64 ≤ r`. -/
private lemma isHomogeneousInCube_F_col_15m {M_box : ℕ} {y : Site} {r m : ℕ} {β : ℝ}
    (hβ : 0 ≤ β) (hr64 : 64 ≤ r) (hm1 : 1 ≤ m) (h16m : 16 * m ≤ r / 4)
    (hy_in : closedCube y r ⊆ cube M_box) :
    let U := boxSubCube M_box y (r / 4)
    let L := boxSubBdry M_box y (r / 4)
    let F_col := collapsedLocalFiniteGraph M_box (fun _ => max β 0) (fun _ => le_max_right _ _) U L
    let ι_col : Site → Option (↥(U \ L) ⊕ Unit) := fun z =>
      if hz : z ∈ cube M_box then
        if hUL : ⟨z, hz⟩ ∈ U \ L then some (Sum.inl ⟨⟨z, hz⟩, hUL⟩) else none
      else none
    IsHomogeneousInCube F_col ι_col β y (15 * m) := by
  intro U L F_col ι_col
  have hmax : max β 0 = β := max_eq_left hβ
  have hr4 : 1 ≤ r / 4 := by omega
  have hmem_UL : ∀ z ∈ closedCube y (15 * m),
      ∃ (hz : z ∈ cube M_box), (⟨z, hz⟩ : cube M_box) ∈ U \ L := by
    intro z hz
    have hd : supDist z y ≤ 15 * m := (mem_closedCube_iff_supDist_b3 y z (15 * m)).mp hz
    have hzr : z ∈ closedCube y r := (mem_closedCube_iff_supDist_b3 y z r).mpr (by omega)
    refine ⟨hy_in hzr, (mem_boxSubU_sdiff_L_iff hr4 ⟨z, hy_in hzr⟩).mpr (by dsimp only; omega)⟩
  refine
    { emb_some := fun z hz => by
        obtain ⟨hzM, hUL⟩ := hmem_UL z hz
        dsimp only [ι_col]; rw [dif_pos hzM, dif_pos hUL]; rfl
      emb_inj := fun z₁ hz₁ z₂ hz₂ h => by
        obtain ⟨hz₁M, hUL₁⟩ := hmem_UL z₁ hz₁
        obtain ⟨hz₂M, hUL₂⟩ := hmem_UL z₂ hz₂
        simp only [ι_col, dif_pos hz₁M, dif_pos hUL₁, dif_pos hz₂M, dif_pos hUL₂] at h
        have h1 := Sum.inl.inj (Option.some.inj h)
        exact congrArg (fun a : ↥(U \ L) => a.1.1) h1
      interior_bonds := fun z hzlt v hv q => by
        have hz15 : z ∈ closedCube y (15 * m) := (mem_closedCube_iff_supDist_b3 y z (15 * m)).mpr (by omega)
        obtain ⟨hzM, hUL⟩ := hmem_UL z hz15
        have hιz : ι_col z = some (Sum.inl ⟨⟨z, hzM⟩, hUL⟩) := by
          dsimp only [ι_col]; rw [dif_pos hzM, dif_pos hUL]
        have hv_eq : v = Sum.inl ⟨⟨z, hzM⟩, hUL⟩ := Option.some.inj (hv.symm.trans hιz)
        subst hv_eq
        rcases q with b | ⟨⟩
        · -- `q = Sum.inl b`
          have hJ_eq : F_col.J (Sum.inl ⟨⟨z, hzM⟩, hUL⟩) (Sum.inl b) =
              if Adjacent z b.1.1 then β else 0 := by
            dsimp [F_col, collapsedLocalFiniteGraph]
            rw [boxSubFiniteGraph_const_eq M_box (max β 0) (le_max_right _ _), hmax]
          rw [hJ_eq]
          have hiff : Adjacent z b.1.1 ↔
              ∃ z' ∈ closedCube y (15 * m), ι_col z' = some (Sum.inl b) ∧ Adjacent z z' := by
            constructor
            · intro hadj
              have hd1 := supDist_adj_eq_one_b3 hadj
              have htri := supDist_triangle_b3 b.1.1 z y
              rw [supDist_symm_b3 b.1.1 z] at htri
              have hb15 : b.1.1 ∈ closedCube y (15 * m) :=
                (mem_closedCube_iff_supDist_b3 y b.1.1 (15 * m)).mpr (by omega)
              refine ⟨b.1.1, hb15, ?_, hadj⟩
              dsimp only [ι_col]; rw [dif_pos b.1.2, dif_pos b.2]
            · rintro ⟨z', hz'15, hι', hadj⟩
              obtain ⟨hz'M, hUL'⟩ := hmem_UL z' hz'15
              simp only [ι_col, dif_pos hz'M, dif_pos hUL'] at hι'
              have hbz' : b.1.1 = z' := (congrArg (fun a : ↥(U \ L) => a.1.1)
                (Sum.inl.inj (Option.some.inj hι'))).symm
              exact hbz'.symm ▸ hadj
          exact if_congr hiff rfl rfl
        · -- `q = Sum.inr ()`: no boundary vertex in `L` is adjacent to `z` (`supDist z y < 15 * m`)!
          have hJ0 : F_col.J (Sum.inl ⟨⟨z, hzM⟩, hUL⟩) (Sum.inr ()) = 0 := by
            dsimp [F_col, collapsedLocalFiniteGraph]
            refine Finset.sum_eq_zero fun w hwL => ?_
            have hdw : supDist w.1 y = r / 4 := (mem_boxSubBdry_iff_supDist hr4 w).mp hwL
            have hnadj : ¬ Adjacent z w.1 := fun hadj => by
              have h1 := supDist_adj_eq_one_b3 hadj
              have htri := supDist_triangle_b3 w.1 z y
              rw [supDist_symm_b3 w.1 z] at htri
              omega
            exact boxSubFiniteGraph_zero_of_not_adj M_box _ _ hnadj
          have hno : ¬ ∃ z' ∈ closedCube y (15 * m), ι_col z' = some (Sum.inr ()) ∧ Adjacent z z' := by
            rintro ⟨z', hz'15, hι', _⟩
            obtain ⟨hz'M, hUL'⟩ := hmem_UL z' hz'15
            simp only [ι_col, dif_pos hz'M, dif_pos hUL'] at hι'
            cases Option.some.inj hι'
          rw [hJ0, if_neg hno] }

/-- Identify `F_col` with `σ_g = true` as the exact plus-boundary Ising model on `closedCube y (r/4 - 1)`. -/
private lemma F_col_pair_ghost_and_pair_eq_plusBox {M_box : ℕ} {y : Site} {r : ℕ} {β : ℝ}
    (hβ : 0 ≤ β) (hr64 : 64 ≤ r) (hy_in : closedCube y r ⊆ cube M_box) :
    let U := boxSubCube M_box y (r / 4)
    let L := boxSubBdry M_box y (r / 4)
    let F_col := collapsedLocalFiniteGraph M_box (fun _ => max β 0) (fun _ => le_max_right _ _) U L
    let Q := closedCube y (r / 4 - 1)
    (∀ a : ↥(U \ L),
      F_col.pair (Sum.inl a) (Sum.inr ()) = boxMean β Q (boundaryField β Q (fun _ => 1)) a.1.1) ∧
    (∀ a b : ↥(U \ L),
      F_col.pair (Sum.inl a) (Sum.inl b) =
        plusBoxExpect β Q (fun σ => spin (σ a.1.1) * spin (σ b.1.1))) := by
  intro U L F_col Q
  have hr4 : 1 ≤ r / 4 := by omega
  have hmax : max β 0 = β := max_eq_left hβ
  have hQ_sub : Q ⊆ cube M_box := fun z hz =>
    hy_in ((mem_closedCube_iff_supDist_b3 y z r).mpr
      (by have := (mem_closedCube_iff_supDist_b3 y z (r / 4 - 1)).mp hz; omega))
  let eqvQ : ↥(U \ L) ≃ ↥Q :=
    { toFun := fun a => ⟨a.1.1, (mem_closedCube_iff_supDist_b3 y a.1.1 (r / 4 - 1)).mpr
        ((mem_boxSubU_sdiff_L_iff hr4 a.1).mp a.2)⟩
      invFun := fun q => ⟨⟨q.1, hQ_sub q.2⟩, (mem_boxSubU_sdiff_L_iff hr4 ⟨q.1, hQ_sub q.2⟩).mpr
        ((mem_closedCube_iff_supDist_b3 y q.1 (r / 4 - 1)).mp q.2)⟩
      left_inv := fun a => Subtype.ext (Subtype.ext rfl)
      right_inv := fun q => Subtype.ext rfl }
  have hJ_eq : ∀ a b : ↥(U \ L), F_col.J (Sum.inl a) (Sum.inl b) = coupling β (eqvQ a).1 (eqvQ b).1 := by
    intro a b
    dsimp [F_col, collapsedLocalFiniteGraph, coupling, eqvQ]
    rw [boxSubFiniteGraph_const_eq M_box (max β 0) (le_max_right _ _), hmax]
  have hh_eq : ∀ a : ↥(U \ L),
      F_col.J (Sum.inl a) (Sum.inr ()) = boundaryField β Q (fun _ => 1) (eqvQ a).1 := by
    intro a
    dsimp [F_col, collapsedLocalFiniteGraph, boundaryField, eqvQ]
    have hsum : (∑ w ∈ L, (boxSubFiniteGraph M_box (fun _ => max β 0) (fun _ => le_max_right _ _)).J a.1 w) =
        ∑ w ∈ L, if Adjacent a.1.1 w.1 then β else 0 :=
      Finset.sum_congr rfl fun w _ => by
        rw [boxSubFiniteGraph_const_eq M_box (max β 0) (le_max_right _ _), hmax]
    rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul,
      mul_one, mul_comm β]
    congr 1; congr 1
    refine Finset.card_bij (fun w _ => w.1) ?_ (fun w₁ _ w₂ _ h => Subtype.ext h) ?_
    · intro w hw
      have hwL : w ∈ L := (Finset.mem_filter.mp hw).1
      have hadj : Adjacent a.1.1 w.1 := (Finset.mem_filter.mp hw).2
      have hdw : supDist w.1 y = r / 4 := (mem_boxSubBdry_iff_supDist hr4 w).mp hwL
      have hw_nb : w.1 ∈ neighbours a.1.1 := by
        unfold neighbours; rw [Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun i => ?_, hadj⟩
        have h1 := supDist_adj_eq_one_b3 hadj
        have hi : ((a.1.1 - w.1) i).natAbs ≤ 1 :=
          (Finset.le_sup (f := fun j : Fin 3 => ((a.1.1 - w.1) j).natAbs) (Finset.mem_univ i)).trans h1.le
        have hsub : (a.1.1 - w.1) i = a.1.1 i - w.1 i := rfl
        rw [hsub] at hi; exact Finset.mem_Icc.mpr (by omega)
      have hw_notQ : w.1 ∉ Q := by
        rw [mem_closedCube_iff_supDist_b3]; omega
      exact Finset.mem_sdiff.mpr ⟨hw_nb, hw_notQ⟩
    · intro z hz
      have hz_nb : z ∈ neighbours a.1.1 := (Finset.mem_sdiff.mp hz).1
      have hz_notQ : z ∉ Q := (Finset.mem_sdiff.mp hz).2
      have hadj : Adjacent a.1.1 z := (Finset.mem_filter.mp hz_nb).2
      have hd1 := supDist_adj_eq_one_b3 hadj
      have hda : supDist a.1.1 y ≤ r / 4 - 1 := (mem_boxSubU_sdiff_L_iff hr4 a.1).mp a.2
      have htri := supDist_triangle_b3 z a.1.1 y
      rw [supDist_symm_b3 z a.1.1] at htri
      rw [mem_closedCube_iff_supDist_b3] at hz_notQ
      have hdz : supDist z y = r / 4 := by omega
      have hzM : z ∈ cube M_box := hy_in ((mem_closedCube_iff_supDist_b3 y z r).mpr (by omega))
      exact ⟨⟨z, hzM⟩, Finset.mem_filter.mpr ⟨(mem_boxSubBdry_iff_supDist hr4 ⟨z, hzM⟩).mpr hdz, hadj⟩, rfl⟩
  -- Pull back `gibbsMean` across `eqvQ`!
  let eqvSpin : (↥(U \ L) → Bool) ≃ (↥Q → Bool) := Equiv.arrowCongr eqvQ (Equiv.refl Bool)
  have hwt_eqv : ∀ σ : ↥(U \ L) → Bool,
      weight (fun u v : ↥(U \ L) => F_col.J (Sum.inl u) (Sum.inl v))
        (fun u : ↥(U \ L) => F_col.J (Sum.inl u) (Sum.inr ())) σ =
      weight (fun u v : ↥Q => coupling β u.1 v.1)
        (fun u : ↥Q => boundaryField β Q (fun _ => 1) u.1) (eqvSpin σ) := by
    intro σ
    unfold weight interaction
    congr 1; congr 1
    · congr 1
      rw [← Equiv.sum_comp eqvQ]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Equiv.sum_comp eqvQ]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only
      rw [hJ_eq a b]; simp [eqvSpin]
    · rw [← Equiv.sum_comp eqvQ]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only
      rw [hh_eq a]; simp [eqvSpin]
  have hgibbs_eqv : ∀ (f : (↥Q → Bool) → ℝ),
      gibbsMean (fun u v : ↥(U \ L) => F_col.J (Sum.inl u) (Sum.inl v))
        (fun u : ↥(U \ L) => F_col.J (Sum.inl u) (Sum.inr ())) (fun σ => f (eqvSpin σ)) =
      gibbsMean (fun u v : ↥Q => coupling β u.1 v.1)
        (fun u : ↥Q => boundaryField β Q (fun _ => 1) u.1) f := by
    intro f
    unfold gibbsMean partitionFn
    congr 1
    · rw [← Equiv.sum_comp eqvSpin]
      exact Finset.sum_congr rfl fun σ _ => by rw [hwt_eqv]
    · rw [← Equiv.sum_comp eqvSpin]
      exact Finset.sum_congr rfl fun σ _ => by rw [hwt_eqv]
  constructor
  · intro a
    rw [fg_sum_pair_ghost_eq_spinMean]
    unfold spinMean boxMean boxExpect
    have hf : (fun σ : ↥(U \ L) → Bool => spin (σ a)) =
        (fun σ => spin (extend Q (eqvSpin σ) a.1.1)) := funext fun σ => by
      have haQ : a.1.1 ∈ Q := (eqvQ a).2
      simp [extend, haQ, eqvSpin, eqvQ]
    rw [hf]
    exact hgibbs_eqv (fun τ => spin (extend Q τ a.1.1))
  · intro a b
    rw [fg_sum_pair_eq_ghost_true]
    unfold plusBoxExpect boxExpect
    have hf : (fun σ : ↥(U \ L) → Bool => spin (σ a) * spin (σ b)) =
        (fun σ => spin (extend Q (eqvSpin σ) a.1.1) * spin (extend Q (eqvSpin σ) b.1.1)) :=
      funext fun σ => by
        have haQ : a.1.1 ∈ Q := (eqvQ a).2
        have hbQ : b.1.1 ∈ Q := (eqvQ b).2
        simp [extend, haQ, hbQ, eqvSpin, eqvQ]
    rw [hf]
    exact hgibbs_eqv (fun τ => spin (extend Q τ a.1.1) * spin (extend Q τ b.1.1))

/-- Exact Hamiltonian identity between `collapsedLocalFiniteGraph` and `boxSubEdgeGraph.hamOn` on `Ei`. -/
private lemma collapsed_interaction_eq_hamOn {M_box : ℕ} (K_sub : BoxEdge M_box → ℝ)
    (hK_nn : ∀ e, 0 ≤ K_sub e) {U L : Finset (cube M_box)} (hLU : L ⊆ U)
    (σ : ↥(U \ L) → Bool) (b_g : Bool) :
    let J_col := collapsedLocalFiniteGraph M_box K_sub hK_nn U L
    let J_edge := boxSubEdgeGraph M_box K_sub hK_nn
    interaction J_col.J 0 (Sum.elim σ (fun _ => b_g)) =
      J_edge.hamOn (J_edge.interiorEdges U L)
        (fun x => if hx : x ∈ U \ L then σ ⟨x, hx⟩ else b_g) := by
  intro J_col J_edge
  let I := U \ L
  let Ei := J_edge.interiorEdges U L
  let τ : cube M_box → Bool := fun x => if hx : x ∈ I then σ ⟨x, hx⟩ else b_g
  have huv_ne : ∀ e : BoxEdge M_box, J_edge.u e ≠ J_edge.v e := fun e heq => by
    have hadj := adjacent_of_boxEdge M_box e
    have hu : (boxEdgeGraph 0 M_box).u e = J_edge.u e := rfl
    have hv : (boxEdgeGraph 0 M_box).v e = J_edge.v e := rfl
    rw [hu, hv, heq] at hadj; unfold Adjacent at hadj; simp at hadj
  have hdisj : Disjoint I L := Finset.sdiff_disjoint
  unfold interaction EdgeGraph.hamOn EdgeGraph.edgeSpin
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type]
  have hdef : (default : Unit) = () := rfl
  simp only [Fintype.sum_unique, hdef, Sum.elim_inl, Sum.elim_inr, J_col, collapsedLocalFiniteGraph,
    zero_mul, add_zero]
  -- Evaluate the interior sum `∑ a, ∑ b, J_box a b * (σ a * σ b)` by swapping `∑ e : BoxEdge M_box` outside.
  have h1 : (∑ a : ↥I, ∑ b : ↥I,
      (boxSubFiniteGraph M_box K_sub hK_nn).J a.1 b.1 * (spin (σ a) * spin (σ b))) =
      ∑ e : BoxEdge M_box,
        if J_edge.u e ∈ I ∧ J_edge.v e ∈ I then
          2 * (K_sub e * (spin (τ (J_edge.u e)) * spin (τ (J_edge.v e))))
        else 0 := by
    unfold boxSubFiniteGraph; dsimp only
    simp_rw [Finset.sum_mul]
    have hsw : (∑ a : ↥I, ∑ b : ↥I, ∑ e : BoxEdge M_box,
        (if ((boxEdgeGraph 0 M_box).u e = a.1 ∧ (boxEdgeGraph 0 M_box).v e = b.1) ∨
            ((boxEdgeGraph 0 M_box).u e = b.1 ∧ (boxEdgeGraph 0 M_box).v e = a.1)
         then K_sub e else 0) * (spin (σ a) * spin (σ b))) =
        ∑ e : BoxEdge M_box, ∑ a : ↥I, ∑ b : ↥I,
        (if (J_edge.u e = a.1 ∧ J_edge.v e = b.1) ∨ (J_edge.u e = b.1 ∧ J_edge.v e = a.1)
         then K_sub e else 0) * (spin (σ a) * spin (σ b)) := by
      have hs1 : ∀ a : ↥I, (∑ b : ↥I, ∑ e : BoxEdge M_box,
          (if ((boxEdgeGraph 0 M_box).u e = a.1 ∧ (boxEdgeGraph 0 M_box).v e = b.1) ∨
              ((boxEdgeGraph 0 M_box).u e = b.1 ∧ (boxEdgeGraph 0 M_box).v e = a.1)
           then K_sub e else 0) * (spin (σ a) * spin (σ b))) =
          ∑ e : BoxEdge M_box, ∑ b : ↥I,
          (if (J_edge.u e = a.1 ∧ J_edge.v e = b.1) ∨ (J_edge.u e = b.1 ∧ J_edge.v e = a.1)
           then K_sub e else 0) * (spin (σ a) * spin (σ b)) := fun a => Finset.sum_comm
      simp_rw [hs1]; exact Finset.sum_comm
    rw [hsw]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hne := huv_ne e
    by_cases huv : J_edge.u e ∈ I ∧ J_edge.v e ∈ I
    · rw [if_pos huv]
      have hsplit : ∀ a : ↥I, ∀ b : ↥I,
          (if (J_edge.u e = a.1 ∧ J_edge.v e = b.1) ∨ (J_edge.u e = b.1 ∧ J_edge.v e = a.1)
           then K_sub e else 0) * (spin (σ a) * spin (σ b)) =
          (if J_edge.u e = a.1 ∧ J_edge.v e = b.1 then K_sub e else 0) * (spin (σ a) * spin (σ b)) +
          (if J_edge.u e = b.1 ∧ J_edge.v e = a.1 then K_sub e else 0) * (spin (σ a) * spin (σ b)) := by
        intro a b
        by_cases h1' : J_edge.u e = a.1 ∧ J_edge.v e = b.1
        · have h2' : ¬ (J_edge.u e = b.1 ∧ J_edge.v e = a.1) := fun h => hne (h1'.1.trans h.2.symm)
          rw [if_pos (Or.inl h1'), if_pos h1', if_neg h2', zero_mul, add_zero]
        · by_cases h2' : J_edge.u e = b.1 ∧ J_edge.v e = a.1
          · rw [if_pos (Or.inr h2'), if_neg h1', if_pos h2', zero_mul, zero_add]
          · rw [if_neg (by rintro (h | h); exact h1' h; exact h2' h), if_neg h1', if_neg h2',
              zero_mul, add_zero]
      simp_rw [hsplit, Finset.sum_add_distrib]
      have ha1 : (∑ a : ↥I, ∑ b : ↥I,
          (if J_edge.u e = a.1 ∧ J_edge.v e = b.1 then K_sub e else 0) * (spin (σ a) * spin (σ b))) =
          K_sub e * (spin (σ ⟨J_edge.u e, huv.1⟩) * spin (σ ⟨J_edge.v e, huv.2⟩)) := by
        rw [Finset.sum_eq_single ⟨J_edge.u e, huv.1⟩]
        · rw [Finset.sum_eq_single ⟨J_edge.v e, huv.2⟩]
          · simp
          · intro b _ hb; rw [if_neg (by rintro ⟨_, h⟩; exact hb (Subtype.ext h.symm)), zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a _ ha
          exact Finset.sum_eq_zero fun b _ => by
            rw [if_neg (by rintro ⟨h, _⟩; exact ha (Subtype.ext h.symm)), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      have ha2 : (∑ a : ↥I, ∑ b : ↥I,
          (if J_edge.u e = b.1 ∧ J_edge.v e = a.1 then K_sub e else 0) * (spin (σ a) * spin (σ b))) =
          K_sub e * (spin (σ ⟨J_edge.v e, huv.2⟩) * spin (σ ⟨J_edge.u e, huv.1⟩)) := by
        rw [Finset.sum_eq_single ⟨J_edge.v e, huv.2⟩]
        · rw [Finset.sum_eq_single ⟨J_edge.u e, huv.1⟩]
          · simp
          · intro b _ hb; rw [if_neg (by rintro ⟨h, _⟩; exact hb (Subtype.ext h.symm)), zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a _ ha
          exact Finset.sum_eq_zero fun b _ => by
            rw [if_neg (by rintro ⟨_, h⟩; exact ha (Subtype.ext h.symm)), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [ha1, ha2]; dsimp [τ]; rw [dif_pos huv.1, dif_pos huv.2]; ring
    · rw [if_neg huv]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      rw [if_neg, zero_mul]
      rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
      · exact huv ⟨hu ▸ a.2, hv ▸ b.2⟩
      · exact huv ⟨hu ▸ b.2, hv ▸ a.2⟩
  -- Evaluate the boundary sum `∑ a, (∑ w ∈ L, J_box a w) * (σ a * b_g)`.
  have h2 : (∑ a : ↥I,
      (∑ w ∈ L, (boxSubFiniteGraph M_box K_sub hK_nn).J a.1 w) * (spin (σ a) * spin b_g)) =
      ∑ e : BoxEdge M_box,
        if (J_edge.u e ∈ I ∧ J_edge.v e ∈ L) ∨ (J_edge.v e ∈ I ∧ J_edge.u e ∈ L) then
          K_sub e * (spin (τ (J_edge.u e)) * spin (τ (J_edge.v e)))
        else 0 := by
    unfold boxSubFiniteGraph; dsimp only
    simp_rw [Finset.sum_mul]
    have hsw : (∑ a : ↥I, ∑ w ∈ L, ∑ e : BoxEdge M_box,
        (if ((boxEdgeGraph 0 M_box).u e = a.1 ∧ (boxEdgeGraph 0 M_box).v e = w) ∨
            ((boxEdgeGraph 0 M_box).u e = w ∧ (boxEdgeGraph 0 M_box).v e = a.1)
         then K_sub e else 0) * (spin (σ a) * spin b_g)) =
        ∑ e : BoxEdge M_box, ∑ a : ↥I, ∑ w ∈ L,
        (if (J_edge.u e = a.1 ∧ J_edge.v e = w) ∨ (J_edge.u e = w ∧ J_edge.v e = a.1)
         then K_sub e else 0) * (spin (σ a) * spin b_g) := by
      have hs1 : ∀ a : ↥I, (∑ w ∈ L, ∑ e : BoxEdge M_box,
          (if ((boxEdgeGraph 0 M_box).u e = a.1 ∧ (boxEdgeGraph 0 M_box).v e = w) ∨
              ((boxEdgeGraph 0 M_box).u e = w ∧ (boxEdgeGraph 0 M_box).v e = a.1)
           then K_sub e else 0) * (spin (σ a) * spin b_g)) =
          ∑ e : BoxEdge M_box, ∑ w ∈ L,
          (if (J_edge.u e = a.1 ∧ J_edge.v e = w) ∨ (J_edge.u e = w ∧ J_edge.v e = a.1)
           then K_sub e else 0) * (spin (σ a) * spin b_g) := fun a => Finset.sum_comm
      simp_rw [hs1]; exact Finset.sum_comm
    rw [hsw]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h1' : J_edge.u e ∈ I ∧ J_edge.v e ∈ L
    · rw [if_pos (Or.inl h1')]
      have hvnotI : J_edge.v e ∉ I := Finset.disjoint_right.mp hdisj h1'.2
      have hunotL : J_edge.u e ∉ L := Finset.disjoint_left.mp hdisj h1'.1
      rw [Finset.sum_eq_single ⟨J_edge.u e, h1'.1⟩]
      · rw [Finset.sum_eq_single (J_edge.v e)]
        · rw [if_pos (Or.inl ⟨rfl, rfl⟩)]
          dsimp [τ]; rw [dif_pos h1'.1, dif_neg hvnotI]
        · intro w _ hw
          rw [if_neg, zero_mul]
          rintro (⟨_, h⟩ | ⟨_, h⟩)
          · exact hw h.symm
          · exact hvnotI (h ▸ h1'.1)
        · intro h; exact absurd h1'.2 h
      · intro a _ ha
        exact Finset.sum_eq_zero fun w _ => by
          rw [if_neg, zero_mul]
          rintro (⟨h, _⟩ | ⟨_, h⟩)
          · exact ha (Subtype.ext h.symm)
          · exact hvnotI (h ▸ a.2)
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases h2' : J_edge.v e ∈ I ∧ J_edge.u e ∈ L
      · rw [if_pos (Or.inr h2')]
        have hunotI : J_edge.u e ∉ I := Finset.disjoint_right.mp hdisj h2'.2
        rw [Finset.sum_eq_single ⟨J_edge.v e, h2'.1⟩]
        · rw [Finset.sum_eq_single (J_edge.u e)]
          · rw [if_pos (Or.inr ⟨rfl, rfl⟩)]
            dsimp [τ]; rw [dif_neg hunotI, dif_pos h2'.1]; ring
          · intro w _ hw
            rw [if_neg, zero_mul]
            rintro (⟨h, _⟩ | ⟨h, _⟩)
            · exact hunotI (h ▸ h2'.1)
            · exact hw h.symm
          · intro h; exact absurd h2'.2 h
        · intro a _ ha
          exact Finset.sum_eq_zero fun w _ => by
            rw [if_neg, zero_mul]
            rintro (⟨h, _⟩ | ⟨_, h⟩)
            · exact hunotI (h ▸ a.2)
            · exact ha (Subtype.ext h.symm)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg (by rintro (h | h); exact h1' h; exact h2' h)]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun w hw => ?_
        rw [if_neg, zero_mul]
        rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
        · exact h1' ⟨hu ▸ a.2, hv ▸ hw⟩
        · exact h2' ⟨hv ▸ a.2, hu ▸ hw⟩
  have h3 : (∑ b : ↥I,
      (∑ w ∈ L, (boxSubFiniteGraph M_box K_sub hK_nn).J w b.1) * (spin b_g * spin (σ b))) =
      ∑ a : ↥I, (∑ w ∈ L, (boxSubFiniteGraph M_box K_sub hK_nn).J a.1 w) * (spin (σ a) * spin b_g) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have hs : (∑ w ∈ L, (boxSubFiniteGraph M_box K_sub hK_nn).J w a.1) =
        ∑ w ∈ L, (boxSubFiniteGraph M_box K_sub hK_nn).J a.1 w :=
      Finset.sum_congr rfl fun w _ => (boxSubFiniteGraph M_box K_sub hK_nn).symm w a.1
    rw [hs]; ring
  rw [Finset.sum_add_distrib, h3, h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.subset_univ Ei)]
  · refine Finset.sum_congr rfl fun e he => ?_
    have hecond := (Finset.mem_filter.mp he).2
    have huU : J_edge.u e ∈ U := hecond.1
    have hvU : J_edge.v e ∈ U := hecond.2.1
    have hnotbothL : J_edge.u e ∉ L ∨ J_edge.v e ∉ L := hecond.2.2
    by_cases huL : J_edge.u e ∈ L
    · have hvnotL : J_edge.v e ∉ L := hnotbothL.resolve_left (not_not.mpr huL)
      have hvI : J_edge.v e ∈ I := Finset.mem_sdiff.mpr ⟨hvU, hvnotL⟩
      have huI : J_edge.u e ∉ I := Finset.disjoint_right.mp hdisj huL
      simp only [huI, hvI, huL, hvnotL, and_true, and_false, or_true,
        ite_true, ite_false, dite_true, dite_false, zero_add]
      dsimp only [τ]; rw [dif_neg huI, dif_pos hvI]; dsimp only [J_edge, boxSubEdgeGraph]; ring
    · have huI : J_edge.u e ∈ I := Finset.mem_sdiff.mpr ⟨huU, huL⟩
      by_cases hvL : J_edge.v e ∈ L
      · have hvI : J_edge.v e ∉ I := Finset.disjoint_right.mp hdisj hvL
        simp only [huI, hvI, huL, hvL, and_true, and_false, true_or,
          ite_true, ite_false, dite_true, dite_false, zero_add]
        dsimp only [τ]; rw [dif_pos huI, dif_neg hvI]; dsimp only [J_edge, boxSubEdgeGraph]; ring
      · have hvI : J_edge.v e ∈ I := Finset.mem_sdiff.mpr ⟨hvU, hvL⟩
        simp only [huI, hvI, huL, hvL, and_true, and_false, or_self,
          ite_true, ite_false, dite_true, dite_false, add_zero]
        dsimp only [τ]; rw [dif_pos huI, dif_pos hvI]; dsimp only [J_edge, boxSubEdgeGraph]; ring
  · intro e _ henot
    have hnot1 : ¬ (J_edge.u e ∈ I ∧ J_edge.v e ∈ I) := fun ⟨hu, hv⟩ =>
      henot (Finset.mem_filter.mpr ⟨Finset.mem_univ e,
        (Finset.mem_sdiff.mp hu).1, (Finset.mem_sdiff.mp hv).1, Or.inl (Finset.mem_sdiff.mp hu).2⟩)
    have hnot2 : ¬ ((J_edge.u e ∈ I ∧ J_edge.v e ∈ L) ∨ (J_edge.v e ∈ I ∧ J_edge.u e ∈ L)) := by
      rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
      · exact henot (Finset.mem_filter.mpr ⟨Finset.mem_univ e,
          (Finset.mem_sdiff.mp hu).1, hLU hv, Or.inl (Finset.mem_sdiff.mp hu).2⟩)
      · exact henot (Finset.mem_filter.mpr ⟨Finset.mem_univ e,
          hLU hu, (Finset.mem_sdiff.mp hv).1, Or.inr (Finset.mem_sdiff.mp hv).2⟩)
    simp [hnot1, hnot2]

/-- Direct corollary of `edgeGraph_collapsedConnectProb_le_sq_bias`:
`J_edge.collapsedConnectProb U L B ≤ (J_col.condMeanOnConst B_in true (fun τ => spin (τ (Sum.inr ())))) ^ 2`. -/
private lemma collapsedConnectProb_le_condMeanOnConst_sq {M_box : ℕ} (K_sub : BoxEdge M_box → ℝ)
    (hK_nn : ∀ e, 0 ≤ K_sub e) {U L B : Finset (cube M_box)} (hLU : L ⊆ U) (hB : B ⊆ U \ L) :
    let J_col := collapsedLocalFiniteGraph M_box K_sub hK_nn U L
    let J_edge := boxSubEdgeGraph M_box K_sub hK_nn
    let B_in : Finset (↥(U \ L) ⊕ Unit) :=
      Finset.univ.filter fun p => ∃ a : ↥(U \ L), p = Sum.inl a ∧ a.1 ∈ B
    J_edge.collapsedConnectProb U L B ≤
      (J_col.condMeanOnConst B_in true (fun τ => spin (τ (Sum.inr ())))) ^ 2 := by
  intro J_col J_edge B_in
  let Ei := J_edge.interiorEdges U L
  let I := U \ L
  let Z_pp := J_edge.partFnOn Ei (I \ B) (fun _ => true)
  let Z_pm := J_edge.partFnOn Ei (I \ B) (fun x => if x ∈ B then true else false)
  have hbias : J_col.condMeanOnConst B_in true (fun τ => spin (τ (Sum.inr ()))) =
      (Z_pp - Z_pm) / (Z_pp + Z_pm) := by
    let eqv_g : ((↥I ⊕ Unit) → Bool) ≃ ((↥I → Bool) × Bool) :=
      { toFun := fun τ => (fun a => τ (Sum.inl a), τ (Sum.inr ()))
        invFun := fun p => Sum.elim p.1 (fun _ => p.2)
        left_inv := fun τ => funext fun x => by rcases x with a | ⟨⟩ <;> rfl
        right_inv := fun p => Prod.ext rfl rfl }
    have heval_b : ∀ (b_g : Bool) (σ_ext : cube M_box → Bool),
        (∀ x ∈ B, σ_ext x = true) → (∀ x, x ∉ I → σ_ext x = b_g) →
        (∑ σ : ↥I → Bool,
          if ∀ p ∈ B_in, eqv_g.symm (σ, b_g) p = true
          then weight J_col.J 0 (eqv_g.symm (σ, b_g)) else 0) =
        J_edge.partFnOn Ei (I \ B) σ_ext := by
      intro b_g σ_ext hσB hσout
      unfold EdgeGraph.partFnOn
      have hfilt_eq : (∑ σ : ↥I → Bool,
          if ∀ p ∈ B_in, eqv_g.symm (σ, b_g) p = true
          then weight J_col.J 0 (eqv_g.symm (σ, b_g)) else 0) =
          ∑ σ ∈ Finset.univ.filter (fun σ : ↥I → Bool => ∀ p ∈ B_in, eqv_g.symm (σ, b_g) p = true),
            weight J_col.J 0 (eqv_g.symm (σ, b_g)) := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun σ _ => by split_ifs <;> rfl
      rw [hfilt_eq]
      let lift : (↥(I \ B) → Bool) → (↥I → Bool) := fun ξ a =>
        if ha : a.1 ∈ I \ B then ξ ⟨a.1, ha⟩ else true
      refine (Finset.sum_bij (fun ξ _ => lift ξ)
        (fun ξ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p hp => by
          obtain ⟨a, rfl, haB⟩ := (Finset.mem_filter.mp hp).2
          have haNot : a.1 ∉ I \ B := fun h => (Finset.mem_sdiff.mp h).2 haB
          change lift ξ a = true
          dsimp only [lift]; exact dif_neg haNot⟩)
        (fun ξ₁ _ ξ₂ _ h => funext fun ⟨x, hx⟩ => by
          have hxI : x ∈ I := (Finset.mem_sdiff.mp hx).1
          have h1 := congrFun h ⟨x, hxI⟩
          dsimp only [lift] at h1
          rw [dif_pos hx, dif_pos hx] at h1
          exact h1)
        (fun σ hσ => ⟨fun x => σ ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩, Finset.mem_univ _, funext fun a => by
          dsimp only [lift]
          by_cases ha : a.1 ∈ I \ B
          · rw [dif_pos ha]
          · rw [dif_neg ha]
            have haB : a.1 ∈ B := by by_contra hn; exact ha (Finset.mem_sdiff.mpr ⟨a.2, hn⟩)
            have hp : Sum.inl a ∈ B_in := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, rfl, haB⟩
            have h1 := (Finset.mem_filter.mp hσ).2 (Sum.inl a) hp
            exact h1.symm⟩)
        (fun ξ _ => ?_)).symm
      change Real.exp (J_edge.hamOn Ei _) = Real.exp (interaction J_col.J 0 (Sum.elim (lift ξ) (fun _ => b_g)))
      rw [collapsed_interaction_eq_hamOn K_sub hK_nn hLU (lift ξ) b_g]
      congr 2; funext x
      by_cases hxIB : x ∈ I \ B
      · have hxI : x ∈ I := (Finset.mem_sdiff.mp hxIB).1
        rw [dif_pos hxIB, dif_pos hxI]; dsimp only [lift]; rw [dif_pos hxIB]
      · rw [dif_neg hxIB]
        by_cases hxI : x ∈ I
        · have hxB : x ∈ B := by by_contra h; exact hxIB (Finset.mem_sdiff.mpr ⟨hxI, h⟩)
          rw [dif_pos hxI, hσB x hxB]; dsimp only [lift]; rw [dif_neg hxIB]
        · rw [dif_neg hxI, hσout x hxI]
    have hZpp_eq := heval_b true (fun _ => true) (fun _ _ => rfl) (fun _ _ => rfl)
    have hZpm_eq := heval_b false (fun x => if x ∈ B then true else false)
      (fun x hx => if_pos hx) (fun x hx => if_neg (fun hxB => hx (hB hxB)))
    unfold FiniteGraph.condMeanOnConst
    rw [← Equiv.sum_comp eqv_g.symm, Fintype.sum_prod_type]
    conv_lhs =>
      arg 2; rw [← Equiv.sum_comp eqv_g.symm, Fintype.sum_prod_type]
    have hnum_split : (∑ σ : ↥I → Bool, ∑ b : Bool,
        if ∀ v ∈ B_in, eqv_g.symm (σ, b) v = true
        then weight J_col.J 0 (eqv_g.symm (σ, b)) * spin (eqv_g.symm (σ, b) (Sum.inr ())) else 0) =
        Z_pp - Z_pm := by
      have h1 : ∀ σ : ↥I → Bool, (∑ b : Bool,
          if ∀ v ∈ B_in, eqv_g.symm (σ, b) v = true
          then weight J_col.J 0 (eqv_g.symm (σ, b)) * spin (eqv_g.symm (σ, b) (Sum.inr ())) else 0) =
          (if ∀ v ∈ B_in, eqv_g.symm (σ, true) v = true then weight J_col.J 0 (eqv_g.symm (σ, true)) else 0) -
          (if ∀ v ∈ B_in, eqv_g.symm (σ, false) v = true then weight J_col.J 0 (eqv_g.symm (σ, false)) else 0) := by
        intro σ
        rw [Fintype.sum_bool]
        have hs1 : spin (eqv_g.symm (σ, true) (Sum.inr ())) = 1 := rfl
        have hs2 : spin (eqv_g.symm (σ, false) (Sum.inr ())) = -1 := rfl
        rw [hs1, hs2]; split_ifs <;> ring
      simp_rw [h1, Finset.sum_sub_distrib, hZpp_eq, hZpm_eq]; rfl
    have hden_split : (∑ σ : ↥I → Bool, ∑ b : Bool,
        if ∀ v ∈ B_in, eqv_g.symm (σ, b) v = true
        then weight J_col.J 0 (eqv_g.symm (σ, b)) else 0) =
        Z_pp + Z_pm := by
      have h1 : ∀ σ : ↥I → Bool, (∑ b : Bool,
          if ∀ v ∈ B_in, eqv_g.symm (σ, b) v = true
          then weight J_col.J 0 (eqv_g.symm (σ, b)) else 0) =
          (if ∀ v ∈ B_in, eqv_g.symm (σ, true) v = true then weight J_col.J 0 (eqv_g.symm (σ, true)) else 0) +
          (if ∀ v ∈ B_in, eqv_g.symm (σ, false) v = true then weight J_col.J 0 (eqv_g.symm (σ, false)) else 0) :=
        fun σ => Fintype.sum_bool _
      simp_rw [h1, Finset.sum_add_distrib, hZpp_eq, hZpm_eq]; rfl
    rw [hnum_split, hden_split]
  rw [hbias]
  exact edgeGraph_collapsedConnectProb_le_sq_bias J_edge hLU hB

/-! ### 2. `bandGridCorners` Cardinality & Geometric Sum for `bandLoss` Shift -/

private lemma bandGridCorners_card_le (y : Site) {m u : ℕ} (hu : 1 ≤ u) (hum : u ≤ m) :
    ((bandGridCorners y m u).card : ℝ) ≤ (13 * (m : ℝ) / (u : ℝ)) ^ 3 := by
  let k_max : ℕ := 6 * m / u
  let S_grid : Finset (Fin 3 → ℤ) :=
    Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(k_max : ℤ)) (k_max : ℤ)
  have hcard_le : (bandGridCorners y m u).card ≤ S_grid.card := by
    refine Finset.card_le_card_of_injOn (fun x i => (x i - y i) / (u : ℤ)) ?_ ?_
    · intro x hx
      have hx_band : x ∈ bandSet y m := (Finset.mem_filter.mp hx).1
      have hx6 : x ∈ closedCube y (6 * m) := (Finset.mem_sdiff.mp hx_band).1
      have hd : supDist x y ≤ 6 * m := (mem_closedCube_iff_supDist_b3 y x (6 * m)).mp hx6
      have hdiv : ∀ i : Fin 3, (u : ℤ) ∣ x i - y i := (Finset.mem_filter.mp hx).2.1
      dsimp only [S_grid]
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro i
      obtain ⟨k, hk⟩ := hdiv i
      have hi : ((x - y) i).natAbs ≤ 6 * m :=
        (Finset.le_sup (f := fun j : Fin 3 => ((x - y) j).natAbs) (Finset.mem_univ i)).trans hd
      have hsub : (x - y) i = x i - y i := rfl
      rw [hsub, hk] at hi
      have hk_eq : (x i - y i) / (u : ℤ) = k := by
        rw [hk, Int.mul_ediv_cancel_left k (by omega : (u : ℤ) ≠ 0)]
      rw [hk_eq, Finset.mem_Icc]
      have habs : k.natAbs * u ≤ 6 * m := by
        rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm] at hi
        exact hi
      have hk_le : k.natAbs ≤ k_max := (Nat.le_div_iff_mul_le hu).mpr habs
      omega
    · intro x₁ hx₁ x₂ hx₂ heq
      have hdiv₁ := (Finset.mem_filter.mp hx₁).2.1
      have hdiv₂ := (Finset.mem_filter.mp hx₂).2.1
      funext i
      obtain ⟨k₁, hk₁⟩ := hdiv₁ i
      obtain ⟨k₂, hk₂⟩ := hdiv₂ i
      have h1 := congrFun heq i
      simp only [hk₁, hk₂, Int.mul_ediv_cancel_left _ (by omega : (u : ℤ) ≠ 0)] at h1
      rw [h1] at hk₁
      omega
  have hS_card : S_grid.card = (2 * k_max + 1) ^ 3 := by
    dsimp [S_grid]
    rw [Fintype.card_piFinset]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1; rw [Int.card_Icc]; omega
  have h2k : ((2 * k_max + 1 : ℕ) : ℝ) ≤ 13 * (m : ℝ) / (u : ℝ) := by
    have hk_le : (k_max : ℝ) ≤ 6 * (m : ℝ) / (u : ℝ) := by
      dsimp [k_max]
      calc ((6 * m / u : ℕ) : ℝ) ≤ ((6 * m : ℕ) : ℝ) / (u : ℝ) := Nat.cast_div_le
        _ = 6 * (m : ℝ) / (u : ℝ) := by push_cast; ring
    have h1_le : (1 : ℝ) ≤ (m : ℝ) / (u : ℝ) := by
      rw [one_le_div (Nat.cast_pos.mpr hu)]; exact_mod_cast hum
    have h6 : 6 * (m : ℝ) / (u : ℝ) = 6 * ((m : ℝ) / (u : ℝ)) := by ring
    have h13 : 13 * (m : ℝ) / (u : ℝ) = 13 * ((m : ℝ) / (u : ℝ)) := by ring
    push_cast; linarith
  calc ((bandGridCorners y m u).card : ℝ)
      ≤ (S_grid.card : ℝ) := by exact_mod_cast hcard_le
    _ = ((2 * k_max + 1 : ℕ) : ℝ) ^ 3 := by rw [hS_card]; push_cast; rfl
    _ ≤ (13 * (m : ℝ) / (u : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) h2k 3

private lemma sum_geom_bandLoss_le (m : ℕ) (hm1 : 1 ≤ m) {ν₀ : ℝ} (hν : 0 < ν₀) :
    (∑ j ∈ Finset.range (Nat.log 2 m + 1), (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ ν₀) ≤
      1 / (1 - (2 : ℝ) ^ (-ν₀)) := by
  let L : ℕ := Nat.log 2 m
  have h2L_le : (2 ^ L : ℕ) ≤ m := Nat.pow_log_le_self 2 (by omega)
  let r : ℝ := (2 : ℝ) ^ (-ν₀)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos zero_lt_two _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hterm : ∀ j ∈ Finset.range (L + 1),
      (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ ν₀ ≤ r ^ (L - j) := by
    intro j hj
    have hjL : j ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hle1 : ((2 ^ j : ℕ) : ℝ) / (m : ℝ) ≤ ((2 : ℝ) ^ (L - j))⁻¹ := by
      have h1 : (2 : ℝ) ^ j * (2 : ℝ) ^ (L - j) = (2 : ℝ) ^ L := by
        rw [← pow_add, Nat.add_sub_of_le hjL]
      have h2L_r : (2 : ℝ) ^ L ≤ (m : ℝ) := by exact_mod_cast h2L_le
      rw [div_le_iff₀ (Nat.cast_pos.mpr hm1)]
      have h3 : (2 : ℝ) ^ j = ((2 : ℝ) ^ (L - j))⁻¹ * (2 : ℝ) ^ L := by
        rw [← h1]; field_simp
      calc ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by push_cast; rfl
        _ = ((2 : ℝ) ^ (L - j))⁻¹ * (2 : ℝ) ^ L := h3
        _ ≤ ((2 : ℝ) ^ (L - j))⁻¹ * (m : ℝ) := mul_le_mul_of_nonneg_left h2L_r (by positivity)
    calc (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ ν₀
        ≤ (((2 : ℝ) ^ (L - j))⁻¹) ^ ν₀ :=
          Real.rpow_le_rpow (by positivity) hle1 hν.le
      _ = ((2 : ℝ) ^ (-((L - j : ℕ) : ℝ))) ^ ν₀ := by
          rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
      _ = (2 : ℝ) ^ ((-((L - j : ℕ) : ℝ)) * ν₀) := (Real.rpow_mul zero_le_two _ _).symm
      _ = (2 : ℝ) ^ ((-ν₀) * ((L - j : ℕ) : ℝ)) := by congr 1; ring
      _ = ((2 : ℝ) ^ (-ν₀)) ^ ((L - j : ℕ) : ℝ) := Real.rpow_mul zero_le_two _ _
      _ = r ^ (L - j) := Real.rpow_natCast r (L - j)
  calc (∑ j ∈ Finset.range (L + 1), (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ ν₀)
      ≤ ∑ j ∈ Finset.range (L + 1), r ^ (L - j) := Finset.sum_le_sum hterm
    _ = ∑ k ∈ Finset.range (L + 1), r ^ k := by
        refine Finset.sum_bij (fun j _ => L - j)
          (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
          (fun j₁ hj₁ j₂ hj₂ h => by
            have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
          (fun k hk => ⟨L - k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega), by
            have := Finset.mem_range.mp hk; omega⟩)
          (fun _ _ => rfl)
    _ = (1 - r ^ (L + 1)) / (1 - r) := by
        rw [geom_sum_eq hr_lt1.ne]
        have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr_lt1.ne
        have hne' : 1 - r ≠ 0 := sub_ne_zero.mpr hr_lt1.ne'
        field_simp [hne, hne']; ring
    _ ≤ 1 / (1 - r) := by
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        linarith [pow_nonneg hr_pos.le (L + 1)]

/-! ### 3. Factored Helpers for Clauses 1–5 (`fg_collapsed_pair_le_box_add_ghost`, `freeBox_pair_le_plusPair`) -/

private lemma fg_collapsed_pair_le_box_add_ghost {V : Type} [Fintype V] [DecidableEq V]
    (G_box : FiniteGraph V) (I : Finset V) (G_col : FiniteGraph (↥I ⊕ Unit))
    (hJ_in : ∀ u v : ↥I, G_col.J (Sum.inl u) (Sum.inl v) = G_box.J u.1 v.1)
    (a b : ↥I) :
    G_col.pair (Sum.inl a) (Sum.inl b) ≤
      G_box.pair a.1 b.1 + G_col.pair (Sum.inl a) (Sum.inr ()) * G_col.pair (Sum.inl b) (Sum.inr ()) := by
  have h1 := fg_sum_pair_le_in_add_ghost G_col a b
  have h2 := fg_sub_pair_le G_box I a b
  have hJeq : (fun u v : ↥I => G_col.J (Sum.inl u) (Sum.inl v)) =
      (fun u v : ↥I => G_box.J u.1 v.1) := funext fun u => funext fun v => hJ_in u v
  have heq : (FiniteGraph.mk (fun u v : ↥I => G_col.J (Sum.inl u) (Sum.inl v))
      (fun u v => G_col.symm _ _) (fun u v => G_col.nonneg _ _) (fun u => G_col.diag _)).pair a b =
      (FiniteGraph.mk (fun u v : ↥I => G_box.J u.1 v.1)
      (fun u v => G_box.symm _ _) (fun u v => G_box.nonneg _ _) (fun u => G_box.diag _)).pair a b := by
    unfold FiniteGraph.pair FiniteGraph.expect; dsimp only; rw [hJeq]
  exact h1.trans (add_le_add (heq.le.trans h2) le_rfl)

private lemma sum_sum_unit {α : Type*} [Fintype α] (f : α ⊕ Unit → ℝ) :
    (∑ p : α ⊕ Unit, f p) = (∑ a : α, f (Sum.inl a)) + f (Sum.inr ()) := by
  rw [Fintype.sum_sum_type]; congr 1
  have : (∑ u : Unit, f (Sum.inr u)) = f (Sum.inr default) := Fintype.sum_unique _
  exact this

private lemma uniformWeight_nonneg (Q : Finset Site) (z : Site) : 0 ≤ uniformWeight Q z := by
  unfold uniformWeight; split_ifs <;> positivity

private lemma sum_uniformWeight_le_one (Q : Finset Site) :
    (∑ z ∈ Q, uniformWeight Q z) ≤ 1 := by
  by_cases hQ : Q.Nonempty
  · have h1 : (∑ z ∈ Q, uniformWeight Q z) = 1 := by
      unfold uniformWeight
      have hpos : (0 : ℝ) < (Q.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hQ)
      calc (∑ z ∈ Q, if z ∈ Q then ((Q.card : ℝ))⁻¹ else 0)
          = ∑ _z ∈ Q, ((Q.card : ℝ))⁻¹ := Finset.sum_congr rfl fun z hz => if_pos hz
        _ = (Q.card : ℝ) * ((Q.card : ℝ))⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = 1 := mul_inv_cancel₀ hpos.ne'
    exact h1.le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hQ]; simp

private lemma sum_uniformWeight_UL_le_one {M_box : ℕ} (U L : Finset (cube M_box)) (Q : Finset Site) :
    (∑ a : ↥(U \ L), uniformWeight Q a.1.1) ≤ 1 := by
  have hfilt : (∑ a : ↥(U \ L), uniformWeight Q a.1.1) =
      ∑ a ∈ Finset.univ.filter (fun a : ↥(U \ L) => a.1.1 ∈ Q), uniformWeight Q a.1.1 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha => ?_
    have hnot : a.1.1 ∉ Q := fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    unfold uniformWeight; rw [if_neg hnot]
  rw [hfilt]
  have himg : (∑ a ∈ Finset.univ.filter (fun a : ↥(U \ L) => a.1.1 ∈ Q), uniformWeight Q a.1.1) =
      ∑ z ∈ (Finset.univ.filter (fun a : ↥(U \ L) => a.1.1 ∈ Q)).image (fun a : ↥(U \ L) => a.1.1),
        uniformWeight Q z := by
    rw [Finset.sum_image]
    intro a _ b _ h; exact Subtype.ext (Subtype.ext h)
  rw [himg]
  have hsub : (Finset.univ.filter (fun a : ↥(U \ L) => a.1.1 ∈ Q)).image (fun a : ↥(U \ L) => a.1.1) ⊆ Q := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp ha).2
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => uniformWeight_nonneg _ _).trans
    (sum_uniformWeight_le_one Q)

private lemma pairMeasure_collapsedEmb_eq {M_box : ℕ} (U L : Finset (cube M_box))
    (G : FiniteGraph (↥(U \ L) ⊕ Unit)) (Q₁ Q₂ : Finset Site) :
    G.pairMeasure (collapsedEmb U L Q₁) (collapsedEmb U L Q₂) =
      ∑ a : ↥(U \ L), ∑ b : ↥(U \ L),
        uniformWeight Q₁ a.1.1 * uniformWeight Q₂ b.1.1 * G.pair (Sum.inl a) (Sum.inl b) := by
  unfold FiniteGraph.pairMeasure
  rw [sum_sum_unit]
  simp only [collapsedEmb, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_sum_unit]
  simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, zero_mul, add_zero]

private lemma pairMeasure_embBox_eq {M_box : ℕ} {y : Site} {r : ℕ} (hr4 : 1 ≤ r / 4)
    (G : FiniteGraph (cube M_box)) (Q₁ Q₂ : Finset Site)
    (hQ₁ : ∀ z ∈ Q₁, supDist z y ≤ r / 4 - 1) (hQ₂ : ∀ z ∈ Q₂, supDist z y ≤ r / 4 - 1) :
    let U := boxSubCube M_box y (r / 4)
    let L := boxSubBdry M_box y (r / 4)
    G.pairMeasure (fun w : cube M_box => uniformWeight Q₁ w.1) (fun w => uniformWeight Q₂ w.1) =
      ∑ a : ↥(U \ L), ∑ b : ↥(U \ L),
        uniformWeight Q₁ a.1.1 * uniformWeight Q₂ b.1.1 * G.pair a.1 b.1 := by
  intro U L
  unfold FiniteGraph.pairMeasure
  have hsum_restrict : ∀ (Q : Finset Site), (∀ z ∈ Q, supDist z y ≤ r / 4 - 1) →
      ∀ (f : cube M_box → ℝ),
      (∑ w : cube M_box, uniformWeight Q w.1 * f w) =
        ∑ a : ↥(U \ L), uniformWeight Q a.1.1 * f a.1 := by
    intro Q hQ f
    have hsub : (∑ w : cube M_box, uniformWeight Q w.1 * f w) =
        ∑ w ∈ U \ L, uniformWeight Q w.1 * f w := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
      have hnotQ : w.1 ∉ Q := fun hwQ => hw ((mem_boxSubU_sdiff_L_iff hr4 w).mpr (hQ w.1 hwQ))
      unfold uniformWeight; rw [if_neg hnotQ, zero_mul]
    rw [hsub, ← Finset.sum_coe_sort (U \ L) (fun w => uniformWeight Q w.1 * f w)]
  have h1 := hsum_restrict Q₁ hQ₁ (fun w₁ => ∑ w₂ : cube M_box, uniformWeight Q₂ w₂.1 * G.pair w₁ w₂)
  have hrew : (∑ w₁ : cube M_box, ∑ w₂ : cube M_box,
      uniformWeight Q₁ w₁.1 * uniformWeight Q₂ w₂.1 * G.pair w₁ w₂) =
      ∑ w₁ : cube M_box, uniformWeight Q₁ w₁.1 * (∑ w₂ : cube M_box, uniformWeight Q₂ w₂.1 * G.pair w₁ w₂) :=
    Finset.sum_congr rfl fun w₁ _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w₂ _ => by ring
  rw [hrew, h1]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hsum_restrict Q₂ hQ₂ (fun w₂ => G.pair a.1 w₂), Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

private lemma embeddedUniform_col_eq {M_box : ℕ} (U L : Finset (cube M_box)) (Q : Finset Site) :
    let ι_col : Site → Option (↥(U \ L) ⊕ Unit) := fun z =>
      if hz : z ∈ cube M_box then
        if hUL : ⟨z, hz⟩ ∈ U \ L then some (Sum.inl ⟨⟨z, hz⟩, hUL⟩) else none
      else none
    embeddedUniform ι_col Q = collapsedEmb U L Q := by
  intro ι_col
  funext p
  unfold embeddedUniform embeddedWeight collapsedEmb
  rcases p with a | ⟨⟩
  · simp only [Sum.elim_inl]
    by_cases haQ : a.1.1 ∈ Q
    · rw [Finset.sum_eq_single a.1.1]
      · have hιa : ι_col a.1.1 = some (Sum.inl a) := by
          dsimp only [ι_col]; rw [dif_pos a.1.2, dif_pos a.2]
        rw [hιa, if_pos rfl]
      · intro z _ hz; rw [if_neg]; intro hι
        by_cases hzM : z ∈ cube M_box
        · by_cases hzUL : (⟨z, hzM⟩ : cube M_box) ∈ U \ L
          · dsimp only [ι_col] at hι; rw [dif_pos hzM, dif_pos hzUL] at hι
            exact hz (congrArg (fun u : ↥(U \ L) => u.1.1) (Sum.inl.inj (Option.some.inj hι)))
          · dsimp only [ι_col] at hι; rw [dif_pos hzM, dif_neg hzUL] at hι; cases hι
        · dsimp only [ι_col] at hι; rw [dif_neg hzM] at hι; cases hι
      · intro h; exact absurd haQ h
    · unfold uniformWeight; rw [if_neg haQ]
      refine Finset.sum_eq_zero fun z hz => ?_
      have hne : z ≠ a.1.1 := fun h => haQ (h ▸ hz)
      rw [if_neg]; intro hι
      by_cases hzM : z ∈ cube M_box
      · by_cases hzUL : (⟨z, hzM⟩ : cube M_box) ∈ U \ L
        · dsimp only [ι_col] at hι; rw [dif_pos hzM, dif_pos hzUL] at hι
          exact hne (congrArg (fun u : ↥(U \ L) => u.1.1) (Sum.inl.inj (Option.some.inj hι)))
        · dsimp only [ι_col] at hι; rw [dif_pos hzM, dif_neg hzUL] at hι; cases hι
      · dsimp only [ι_col] at hι; rw [dif_neg hzM] at hι; cases hι
  · simp only [Sum.elim_inr]
    refine Finset.sum_eq_zero fun z _ => by
      rw [if_neg]; intro hι
      by_cases hzM : z ∈ cube M_box
      · by_cases hzUL : (⟨z, hzM⟩ : cube M_box) ∈ U \ L
        · dsimp only [ι_col] at hι; rw [dif_pos hzM, dif_pos hzUL] at hι; cases Option.some.inj hι
        · dsimp only [ι_col] at hι; rw [dif_pos hzM, dif_neg hzUL] at hι; cases hι
      · dsimp only [ι_col] at hι; rw [dif_neg hzM] at hι; cases hι

private lemma embeddedUniform_box_eq (M_box : ℕ) (Q : Finset Site) :
    let ι_box : Site → Option (cube M_box) := fun z => if hz : z ∈ cube M_box then some ⟨z, hz⟩ else none
    embeddedUniform ι_box Q = fun w : cube M_box => uniformWeight Q w.1 := by
  intro ι_box
  funext w
  unfold embeddedUniform embeddedWeight
  by_cases hwQ : w.1 ∈ Q
  · rw [Finset.sum_eq_single w.1]
    · have hιw : ι_box w.1 = some w := by dsimp only [ι_box]; rw [dif_pos w.2]
      rw [hιw, if_pos rfl]
    · intro z _ hz; rw [if_neg]; intro hι
      by_cases hzM : z ∈ cube M_box
      · dsimp only [ι_box] at hι; rw [dif_pos hzM] at hι
        exact hz (congrArg Subtype.val (Option.some.inj hι))
      · dsimp only [ι_box] at hι; rw [dif_neg hzM] at hι; cases hι
    · intro h; exact absurd hwQ h
  · unfold uniformWeight; rw [if_neg hwQ]
    refine Finset.sum_eq_zero fun z hz => ?_
    have hne : z ≠ w.1 := fun h => hwQ (h ▸ hz)
    rw [if_neg]; intro hι
    by_cases hzM : z ∈ cube M_box
    · dsimp only [ι_box] at hι; rw [dif_pos hzM] at hι
      exact hne (congrArg Subtype.val (Option.some.inj hι))
    · dsimp only [ι_box] at hι; rw [dif_neg hzM] at hι; cases hι

private lemma bandLoss_ge_one_b3 {V : Type*} [Fintype V] [DecidableEq V]
    {F J : FiniteGraph V} (hJF : J.IsSubgraph F) (ι : Site → Option V)
    (z : Site) (m : ℕ) (ν₀ : ℝ) (hAm : 0 < criticalA m) :
    1 ≤ bandLoss F J ι z m ν₀ := by
  unfold bandLoss
  have hnn : 0 ≤ ∑ j ∈ Finset.range (Nat.log 2 m + 1),
      (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ (3 + ν₀) *
        ∑ x ∈ bandGridCorners z m (2 ^ j),
          (F.pairMeasure (embeddedUniform ι (bandCell x (2 ^ j)))
            (embeddedUniform ι (bandCell x (2 ^ j))) -
           J.pairMeasure (embeddedUniform ι (bandCell x (2 ^ j)))
            (embeddedUniform ι (bandCell x (2 ^ j)))) / criticalA m := by
    refine Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => ?_)
    refine div_nonneg (sub_nonneg.mpr ?_) hAm.le
    unfold FiniteGraph.pairMeasure
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    have hα_nn : ∀ p : V, 0 ≤ embeddedUniform ι (bandCell x (2 ^ j)) p := fun p =>
      Finset.sum_nonneg fun y _ => by split_ifs; exact uniformWeight_nonneg _ _; exact le_rfl
    exact mul_le_mul_of_nonneg_left (fg_pair_mono hJF u v) (mul_nonneg (hα_nn u) (hα_nn v))
  change (1 : ℝ) ≤ (1 : ℝ) + ∑ j ∈ Finset.range (Nat.log 2 m + 1),
      (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ (3 + ν₀) *
        ∑ x ∈ bandGridCorners z m (2 ^ j),
          (F.pairMeasure (embeddedUniform ι (bandCell x (2 ^ j)))
            (embeddedUniform ι (bandCell x (2 ^ j))) -
           J.pairMeasure (embeddedUniform ι (bandCell x (2 ^ j)))
            (embeddedUniform ι (bandCell x (2 ^ j)))) / criticalA m
  linarith

private lemma pairMeasure_delta_col_nonneg {M_box : ℕ} (U L : Finset (cube M_box))
    (J : FiniteGraph (↥(U \ L) ⊕ Unit)) (p : ↥(U \ L) ⊕ Unit) (Q : Finset Site) :
    0 ≤ J.pairMeasure (fun v => if v = p then 1 else 0) (collapsedEmb U L Q) := by
  unfold FiniteGraph.pairMeasure
  refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
  have h1 : 0 ≤ (if u = p then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have h2 : 0 ≤ collapsedEmb U L Q v := by
    rcases v with b | ⟨⟩
    · exact uniformWeight_nonneg Q b.1.1
    · exact le_rfl
  exact mul_nonneg (mul_nonneg h1 h2) (fg_pair_nonneg J u v)

set_option maxHeartbeats 600000 in
private lemma freeBox_pair_le_plusPair {β : ℝ} (hβ_nn : 0 ≤ β)
    (hfree_lim : Tendsto (fun n : ℕ => boxLaw β (cube n) 0) atTop (𝓝 (fieldState β 0)))
    (hpair_free : ∀ x y : Site, plusPair β x y = stateCorr β 2 ![x, y])
    {Q : Finset Site} {M₀ : ℕ} (hQ_M₀ : Q ⊆ cube M₀) {a b : Site} (haQ : a ∈ Q) (hbQ : b ∈ Q) :
    boxExpect β Q 0 (fun σ => spin (σ a) * spin (σ b)) ≤ plusPair β a b := by
  let obs : (Site → Bool) → ℝ := fun σ => spin (σ a) * spin (σ b)
  have hs : Continuous spin := continuous_of_discreteTopology
  have hcont : Continuous obs :=
    (hs.comp (continuous_apply a)).mul (hs.comp (continuous_apply b))
  have hbnd : ∀ σ : Site → Bool, |obs σ| ≤ 1 := fun σ => by
    dsimp [obs]; cases σ a <;> cases σ b <;> norm_num [spin]
  have hlim : Tendsto (fun n : ℕ => boxExpect β (cube n) 0 obs) atTop (𝓝 (plusPair β a b)) := by
    have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hfree_lim
      (BoundedContinuousFunction.ofNormedAddCommGroup obs hcont 1 fun σ => by
        simpa [Real.norm_eq_abs] using hbnd σ)
    have heq : (fun n : ℕ => ∫ σ : Site → Bool, obs σ ∂(boxLaw β (cube n) 0 : Measure _)) =
        (fun n : ℕ => boxExpect β (cube n) 0 obs) :=
      funext fun n => integral_boxLaw_eq_boxExpect β (cube n) 0 obs hcont hbnd
    change Tendsto (fun n : ℕ => ∫ σ : Site → Bool, obs σ ∂(boxLaw β (cube n) 0 : Measure _))
      atTop (𝓝 (∫ σ : Site → Bool, obs σ ∂(fieldState β 0 : Measure _))) at ht
    rw [heq] at ht
    have hpp : plusPair β a b = ∫ σ : Site → Bool, obs σ ∂(fieldState β 0 : Measure _) := by
      rw [hpair_free a b]; unfold stateCorr
      have hprod : (fun σ : Site → Bool => ∏ i : Fin 2, spin (σ (![a, b] i))) = obs :=
        funext fun σ => by simp [obs, Fin.prod_univ_two]
      simp_rw [hprod]
      exact ht.limUnder_eq
    rwa [← hpp] at ht
  refine ge_of_tendsto hlim ?_
  refine Filter.eventually_atTop.mpr ⟨M₀, fun M hM => ?_⟩
  have hQM : Q ⊆ cube M := hQ_M₀.trans (fun z hz => by
    unfold cube at hz ⊢; rw [Fintype.mem_piFinset] at hz ⊢
    intro i; have := Finset.mem_Icc.mp (hz i); exact Finset.mem_Icc.mpr (by omega))
  -- Direct Griffiths II comparison on `cube M` between `J_Q` (couplings restricted to `Q`) and `J_M`.
  let J_Q : ↥(cube M) → ↥(cube M) → ℝ := fun u v =>
    if u.1 ∈ Q ∧ v.1 ∈ Q then coupling β u.1 v.1 else 0
  let J_M : ↥(cube M) → ↥(cube M) → ℝ := fun u v => coupling β u.1 v.1
  have hJQ_nn : ∀ u v, 0 ≤ J_Q u v := fun u v => by
    dsimp [J_Q]; split_ifs
    · unfold coupling; split_ifs; exact hβ_nn; exact le_rfl
    · exact le_rfl
  have hJQ_le : ∀ u v, J_Q u v ≤ J_M u v := fun u v => by
    dsimp [J_Q, J_M]; split_ifs
    · exact le_rfl
    · unfold coupling; split_ifs; exact hβ_nn; exact le_rfl
  let aM : ↥(cube M) := ⟨a, hQM haQ⟩
  let bM : ↥(cube M) := ⟨b, hQM hbQ⟩
  let e_ab : ↥(cube M) → ℕ := Pi.single aM 1 + Pi.single bM 1
  have hsp_ab : ∀ σ : ↥(cube M) → Bool, spinProd e_ab σ = spin (σ aM) * spin (σ bM) := fun σ => by
    dsimp [e_ab]; rw [spinProd_add, spinProd_single, spinProd_single]
  have hmono : gibbsMean J_Q 0 (spinProd e_ab) ≤ gibbsMean J_M 0 (spinProd e_ab) :=
    gibbsMean_spinProd_mono J_Q J_M hJQ_nn hJQ_le 0 0 (fun _ => le_rfl) (fun _ => le_rfl) e_ab
  have hrhs_M : gibbsMean J_M 0 (spinProd e_ab) = boxExpect β (cube M) 0 obs := by
    unfold boxExpect gibbsMean partitionFn
    congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hsp_ab σ]; dsimp only [obs]; unfold extend; rw [dif_pos (hQM haQ), dif_pos (hQM hbQ)]; rfl
  have hlhs_Q : gibbsMean J_Q 0 (spinProd e_ab) = boxExpect β Q 0 obs := by
    let eqv : (↥(cube M) → Bool) ≃ ((↥Q → Bool) × ({w : ↥(cube M) // w.1 ∉ Q} → Bool)) :=
      { toFun := fun σ => (fun q => σ ⟨q.1, hQM q.2⟩, fun w => σ w.1)
        invFun := fun p u => if hu : u.1 ∈ Q then p.1 ⟨u.1, hu⟩ else p.2 ⟨u, hu⟩
        left_inv := fun σ => funext fun u => by dsimp only; split_ifs <;> rfl
        right_inv := fun p => Prod.ext (funext fun q => by dsimp only; exact dif_pos q.2)
          (funext fun w => by dsimp only; exact dif_neg w.2) }
    have hwt : ∀ σ : ↥(cube M) → Bool,
        weight J_Q 0 σ = weight (fun u v : ↥Q => coupling β u.1 v.1) 0 (fun q => σ ⟨q.1, hQM q.2⟩) := by
      intro σ
      unfold weight interaction; congr 1
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]; congr 1
      have h1 : ∀ u : ↥(cube M), (∑ v : ↥(cube M), J_Q u v * (spin (σ u) * spin (σ v))) =
          if hu : u.1 ∈ Q then ∑ q : ↥Q, coupling β u.1 q.1 * (spin (σ u) * spin (σ ⟨q.1, hQM q.2⟩)) else 0 := by
        intro u
        by_cases hu : u.1 ∈ Q
        · rw [dif_pos hu]
          have hfilt : (∑ v : ↥(cube M), J_Q u v * (spin (σ u) * spin (σ v))) =
              ∑ v ∈ Finset.univ.filter (fun v : ↥(cube M) => v.1 ∈ Q),
                coupling β u.1 v.1 * (spin (σ u) * spin (σ v)) := by
            rw [← Finset.sum_subset (Finset.filter_subset (fun v : ↥(cube M) => v.1 ∈ Q) Finset.univ)]
            · refine Finset.sum_congr rfl fun v hv => by
                dsimp only [J_Q]; rw [if_pos ⟨hu, (Finset.mem_filter.mp hv).2⟩]
            · intro v _ hv
              have hvnot : v.1 ∉ Q := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              dsimp only [J_Q]; rw [if_neg (fun h => hvnot h.2), zero_mul]
          rw [hfilt]
          refine Finset.sum_bij (fun v hv => ⟨v.1, (Finset.mem_filter.mp hv).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun v₁ _ v₂ _ h => Subtype.ext (congrArg (fun q : ↥Q => q.1) h))
            (fun q _ => ⟨⟨q.1, hQM q.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, Subtype.ext rfl⟩)
            (fun _ _ => rfl)
        · rw [dif_neg hu]
          exact Finset.sum_eq_zero fun v _ => by dsimp only [J_Q]; rw [if_neg (fun h => hu h.1), zero_mul]
      simp_rw [h1]
      have hfilt2 : (∑ u : ↥(cube M), if hu : u.1 ∈ Q then
          ∑ q : ↥Q, coupling β u.1 q.1 * (spin (σ u) * spin (σ ⟨q.1, hQM q.2⟩)) else 0) =
          ∑ u ∈ Finset.univ.filter (fun u : ↥(cube M) => u.1 ∈ Q),
            ∑ q : ↥Q, coupling β u.1 q.1 * (spin (σ u) * spin (σ ⟨q.1, hQM q.2⟩)) := by
        rw [← Finset.sum_subset (Finset.filter_subset (fun u : ↥(cube M) => u.1 ∈ Q) Finset.univ)]
        · refine Finset.sum_congr rfl fun u hu => dif_pos (Finset.mem_filter.mp hu).2
        · intro u _ hu
          have hunot : u.1 ∉ Q := fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          exact dif_neg hunot
      rw [hfilt2]
      refine Finset.sum_bij (fun u hu => ⟨u.1, (Finset.mem_filter.mp hu).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun u₁ _ u₂ _ h => Subtype.ext (congrArg (fun q : ↥Q => q.1) h))
        (fun q _ => ⟨⟨q.1, hQM q.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, Subtype.ext rfl⟩)
        (fun _ _ => rfl)
    have hsum_f : ∀ (f : (↥Q → Bool) → ℝ),
        (∑ σ : ↥(cube M) → Bool, weight J_Q 0 σ * f (fun q => σ ⟨q.1, hQM q.2⟩)) =
        (Fintype.card ({w : ↥(cube M) // w.1 ∉ Q} → Bool) : ℝ) *
          (∑ τ : ↥Q → Bool, weight (fun u v : ↥Q => coupling β u.1 v.1) 0 τ * f τ) := by
      intro f
      rw [← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type]
      have hterm : ∀ τ : ↥Q → Bool, ∀ ξ : {w : ↥(cube M) // w.1 ∉ Q} → Bool,
          weight J_Q 0 (eqv.symm (τ, ξ)) * f (fun q => eqv.symm (τ, ξ) ⟨q.1, hQM q.2⟩) =
          weight (fun u v : ↥Q => coupling β u.1 v.1) 0 τ * f τ := fun τ ξ => by
        rw [hwt]
        have heq : (fun q : ↥Q => eqv.symm (τ, ξ) ⟨q.1, hQM q.2⟩) = τ :=
          funext fun q => by dsimp only [eqv]; exact dif_pos q.2
        rw [heq]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    unfold boxExpect gibbsMean partitionFn
    have hnum := hsum_f (fun τ => obs (extend Q τ))
    have hden := hsum_f (fun _ => (1 : ℝ))
    simp only [mul_one] at hden
    have hnum_eq : (∑ σ : ↥(cube M) → Bool, weight J_Q 0 σ * spinProd e_ab σ) =
        ∑ σ : ↥(cube M) → Bool, weight J_Q 0 σ * obs (extend Q (fun q => σ ⟨q.1, hQM q.2⟩)) :=
      Finset.sum_congr rfl fun σ _ => by
        rw [hsp_ab σ]; dsimp only [obs]; unfold extend; rw [dif_pos haQ, dif_pos hbQ]
    have hcard_pos : (0 : ℝ) < (Fintype.card ({w : ↥(cube M) // w.1 ∉ Q} → Bool) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [hnum_eq, hnum, hden, mul_div_mul_left _ _ hcard_pos.ne']; rfl
  rw [← hlhs_Q, ← hrhs_M]; exact hmono

private lemma bandLoss_le_add_of_cell_diff
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (F₁ J₁ : FiniteGraph V₁) (ι₁ : Site → Option V₁)
    (F₂ J₂ : FiniteGraph V₂) (ι₂ : Site → Option V₂)
    (y : Site) (m : ℕ) (hm1 : 1 ≤ m) {ν₀ D : ℝ} (hν : 0 < ν₀) (hD : 0 ≤ D)
    (hcell : ∀ j ∈ Finset.range (Nat.log 2 m + 1), ∀ x ∈ bandGridCorners y m (2 ^ j),
      let B := bandCell x (2 ^ j)
      let α₁ := embeddedUniform ι₁ B
      let α₂ := embeddedUniform ι₂ B
      (F₁.pairMeasure α₁ α₁ - J₁.pairMeasure α₁ α₁) / criticalA m -
      (F₂.pairMeasure α₂ α₂ - J₂.pairMeasure α₂ α₂) / criticalA m ≤ D) :
    bandLoss F₁ J₁ ι₁ y m ν₀ ≤
      bandLoss F₂ J₂ ι₂ y m ν₀ + (13 : ℝ) ^ 3 / (1 - (2 : ℝ) ^ (-ν₀)) * D := by
  unfold bandLoss
  have hdiff :
      (∑ j ∈ Finset.range (Nat.log 2 m + 1),
        (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ (3 + ν₀) *
          ∑ x ∈ bandGridCorners y m (2 ^ j),
            (F₁.pairMeasure (embeddedUniform ι₁ (bandCell x (2 ^ j)))
              (embeddedUniform ι₁ (bandCell x (2 ^ j))) -
             J₁.pairMeasure (embeddedUniform ι₁ (bandCell x (2 ^ j)))
              (embeddedUniform ι₁ (bandCell x (2 ^ j)))) / criticalA m) -
      (∑ j ∈ Finset.range (Nat.log 2 m + 1),
        (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ (3 + ν₀) *
          ∑ x ∈ bandGridCorners y m (2 ^ j),
            (F₂.pairMeasure (embeddedUniform ι₂ (bandCell x (2 ^ j)))
              (embeddedUniform ι₂ (bandCell x (2 ^ j))) -
             J₂.pairMeasure (embeddedUniform ι₂ (bandCell x (2 ^ j)))
              (embeddedUniform ι₂ (bandCell x (2 ^ j)))) / criticalA m) ≤
      (13 : ℝ) ^ 3 / (1 - (2 : ℝ) ^ (-ν₀)) * D := by
    rw [← Finset.sum_sub_distrib]
    have hterm_j : ∀ j ∈ Finset.range (Nat.log 2 m + 1),
        (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ (3 + ν₀) *
          (∑ x ∈ bandGridCorners y m (2 ^ j),
            (F₁.pairMeasure (embeddedUniform ι₁ (bandCell x (2 ^ j)))
              (embeddedUniform ι₁ (bandCell x (2 ^ j))) -
             J₁.pairMeasure (embeddedUniform ι₁ (bandCell x (2 ^ j)))
              (embeddedUniform ι₁ (bandCell x (2 ^ j)))) / criticalA m) -
        (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ (3 + ν₀) *
          (∑ x ∈ bandGridCorners y m (2 ^ j),
            (F₂.pairMeasure (embeddedUniform ι₂ (bandCell x (2 ^ j)))
              (embeddedUniform ι₂ (bandCell x (2 ^ j))) -
             J₂.pairMeasure (embeddedUniform ι₂ (bandCell x (2 ^ j)))
              (embeddedUniform ι₂ (bandCell x (2 ^ j)))) / criticalA m) ≤
        (13 : ℝ) ^ 3 * D * ((((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ ν₀) := by
      intro j hj
      have hj_le : j ≤ Nat.log 2 m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hu1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have hum : 2 ^ j ≤ m := (Nat.pow_le_pow_right (by norm_num) hj_le).trans (Nat.pow_log_le_self 2 (by omega))
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      have hsum_x : (∑ x ∈ bandGridCorners y m (2 ^ j),
          ((F₁.pairMeasure (embeddedUniform ι₁ (bandCell x (2 ^ j)))
              (embeddedUniform ι₁ (bandCell x (2 ^ j))) -
            J₁.pairMeasure (embeddedUniform ι₁ (bandCell x (2 ^ j)))
              (embeddedUniform ι₁ (bandCell x (2 ^ j)))) / criticalA m -
           (F₂.pairMeasure (embeddedUniform ι₂ (bandCell x (2 ^ j)))
              (embeddedUniform ι₂ (bandCell x (2 ^ j))) -
            J₂.pairMeasure (embeddedUniform ι₂ (bandCell x (2 ^ j)))
              (embeddedUniform ι₂ (bandCell x (2 ^ j)))) / criticalA m)) ≤
          ((bandGridCorners y m (2 ^ j)).card : ℝ) * D := by
        calc _ ≤ ∑ _x ∈ bandGridCorners y m (2 ^ j), D := Finset.sum_le_sum fun x hx => hcell j hj x hx
          _ = ((bandGridCorners y m (2 ^ j)).card : ℝ) * D := by rw [Finset.sum_const, nsmul_eq_mul]
      have hcard := bandGridCorners_card_le y hu1 hum
      have hpow_split : ((((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ (3 + ν₀)) *
          (13 * (m : ℝ) / ((2 ^ j : ℕ) : ℝ)) ^ 3 =
          (13 : ℝ) ^ 3 * ((((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ ν₀) := by
        have hpos_ratio : 0 < ((2 ^ j : ℕ) : ℝ) / (m : ℝ) := by positivity
        rw [Real.rpow_add hpos_ratio, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm1).ne'
        have hu_ne : ((2 ^ j : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr hu1).ne'
        field_simp [hm_ne, hu_ne]
      calc (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ (3 + ν₀) *
            (∑ x ∈ bandGridCorners y m (2 ^ j), _)
          ≤ (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ (3 + ν₀) *
              (((bandGridCorners y m (2 ^ j)).card : ℝ) * D) :=
            mul_le_mul_of_nonneg_left hsum_x (by positivity)
        _ ≤ (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ (3 + ν₀) *
              ((13 * (m : ℝ) / ((2 ^ j : ℕ) : ℝ)) ^ 3 * D) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hD) (by positivity)
        _ = ((((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ (3 + ν₀) * (13 * (m : ℝ) / ((2 ^ j : ℕ) : ℝ)) ^ 3) * D := by ring
        _ = (13 : ℝ) ^ 3 * D * ((((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ ν₀) := by rw [hpow_split]; ring
    calc (∑ j ∈ Finset.range (Nat.log 2 m + 1), _)
        ≤ ∑ j ∈ Finset.range (Nat.log 2 m + 1),
            (13 : ℝ) ^ 3 * D * ((((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ ν₀) :=
          Finset.sum_le_sum hterm_j
      _ = (13 : ℝ) ^ 3 * D *
            ∑ j ∈ Finset.range (Nat.log 2 m + 1), (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ ν₀ := by
          rw [Finset.mul_sum]
      _ ≤ (13 : ℝ) ^ 3 * D * (1 / (1 - (2 : ℝ) ^ (-ν₀))) :=
          mul_le_mul_of_nonneg_left (sum_geom_bandLoss_le m hm1 hν) (by positivity)
      _ = (13 : ℝ) ^ 3 / (1 - (2 : ℝ) ^ (-ν₀)) * D := by ring
  change (1 : ℝ) + (∑ j ∈ Finset.range (Nat.log 2 m + 1),
        (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ (3 + ν₀) *
          ∑ x ∈ bandGridCorners y m (2 ^ j),
            (F₁.pairMeasure (embeddedUniform ι₁ (bandCell x (2 ^ j)))
              (embeddedUniform ι₁ (bandCell x (2 ^ j))) -
             J₁.pairMeasure (embeddedUniform ι₁ (bandCell x (2 ^ j)))
              (embeddedUniform ι₁ (bandCell x (2 ^ j)))) / criticalA m) ≤
      (1 : ℝ) + (∑ j ∈ Finset.range (Nat.log 2 m + 1),
        (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ (3 + ν₀) *
          ∑ x ∈ bandGridCorners y m (2 ^ j),
            (F₂.pairMeasure (embeddedUniform ι₂ (bandCell x (2 ^ j)))
              (embeddedUniform ι₂ (bandCell x (2 ^ j))) -
             J₂.pairMeasure (embeddedUniform ι₂ (bandCell x (2 ^ j)))
              (embeddedUniform ι₂ (bandCell x (2 ^ j)))) / criticalA m) +
      (13 : ℝ) ^ 3 / (1 - (2 : ℝ) ^ (-ν₀)) * D
  linarith

/-! ### 4. Main Theorem: Discharging `B9` (`ordered_A3_therm_56_collapsed`) -/

set_option maxHeartbeats 1600000 in
/-- **Discharge of `B9` (`ordered_A3_therm_56_collapsed`, version 3 Lemma B.3):**
proved completely from `Stage1PublishedInputs Δ E δ`, `HuangPositivePrediction`, and
`HuangVisitMoments`. -/
theorem ordered_A3_therm_56_collapsed_of_huang {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hPosPred : HuangPositivePrediction) (hVisit : HuangVisitMoments) :
    OrderedA3Therm56Collapsed δ := by
  let pMinus : ℝ := (1 + 2 * Δ) / 2
  let pPlus : ℝ := (2 * Δ + 3 / 2) / 2
  have hpM1 : 1 < pMinus := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpM2 : pMinus < 2 * Δ := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpP1 : 2 * Δ < pPlus := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  have hpP2 : pPlus < 3 / 2 := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  obtain ⟨c_A, C_A, hc_A, hC_A, _, hA_ratio⟩ :=
    h.critical.critical_pair_bounds pMinus pPlus hpM1 hpM2 hpP1 hpP2
  have hA_pos : ∀ s : ℕ, 0 < criticalA s := h.critical.criticalA_pos
  obtain ⟨c_G, C_G, hc_G, hC_G, hG_ev⟩ := h.upstream.pair_near_critical
  obtain ⟨c_loc, _, C_loc, hc_loc, _, hC_loc, hloc_ev⟩ := h.upstream.local_est.exists_cstar
  obtain ⟨c_bc, P', C_band, ν₀, hc_bc, hP', hCb, hν₀, hbc_ev⟩ :=
    therm_ordered_band_and_pin_15m h hPosPred hVisit
  -- Absolute constants
  let cstar : ℝ := min 1 (min c_loc c_bc)
  have hcstar : 0 < cstar := lt_min zero_lt_one (lt_min hc_loc hc_bc)
  let C_3 : ℝ := C_loc * √(C_A * (32 : ℝ) ^ pPlus)
  have hC3_pos : 0 < C_3 := by positivity
  let C_4 : ℝ := C_G * c_A⁻¹ + C_3 ^ 2 * c_A⁻¹
  let C_0 : ℝ := max 1 (max C_3 (max (C_3 ^ 2) C_4))
  have hC0_ge1 : 1 ≤ C_0 := le_max_left _ _
  have hC3_le_C0 : C_3 ≤ C_0 := (le_max_left _ _).trans (le_max_right _ _)
  have hC3sq_le_C0 : C_3 ^ 2 ≤ C_0 := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC4_le_C0 : C_4 ≤ C_0 := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let C_shift : ℝ := (13 : ℝ) ^ 3 / (1 - (2 : ℝ) ^ (-ν₀)) * (C_3 ^ 2 * c_A⁻¹)
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-ν₀) := by
    have : (2 : ℝ) ^ (-ν₀) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    linarith
  have hCshift_nn : 0 ≤ C_shift := by positivity
  refine ⟨cstar, ν₀, C_0, hcstar, hν₀, hC0_ge1, fun M_loss hM_loss => ?_⟩
  let K_ub : ℝ := M_loss + C_shift
  have hKub_ge1 : 1 ≤ K_ub := by dsimp [K_ub]; linarith
  let C_M : ℝ := max (C_band * K_ub ^ P') ((C_band * K_ub ^ P') ^ 2)
  have hCM_ge1 : 1 ≤ C_M := by
    have h1 : 1 ≤ C_band * K_ub ^ P' := by
      have hK1 : 1 ≤ K_ub ^ P' := Real.one_le_rpow hKub_ge1 (by linarith)
      nlinarith
    exact h1.trans (le_max_left _ _)
  refine ⟨C_M, hCM_ge1, ?_⟩
  have hβ_nn_ev : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, 0 ≤ β :=
    eventually_mem_nhdsWithin.mono fun _ hβ => criticalCoupling_nonneg.trans hβ.le
  filter_upwards [hβ_nn_ev, hG_ev, hloc_ev, hbc_ev, h.upstream.free_state_exists,
    h.upstream.pair_eq_free, h.upstream.plus_trans_inv] with
    β hβ_nn hGβ hlocβ hbcβ hfree_lim hpair_free htrans
  refine ⟨hβ_nn, ?_⟩
  intro N M_box y r hr64 hrN hy_in U L ι_box F_box K_sub hK_nn hK_le J_box J_edge J_col embCol embBox
  have hr4 : 1 ≤ r / 4 := by omega
  have hLU : L ⊆ U := fun w hw => (mem_boxSubBdry_iff.mp hw).1
  let F_col := collapsedLocalFiniteGraph M_box (fun _ => max β 0) (fun _ => le_max_right _ _) U L
  let ι_col : Site → Option (↥(U \ L) ⊕ Unit) := fun z =>
    if hz : z ∈ cube M_box then
      if hUL : ⟨z, hz⟩ ∈ U \ L then some (Sum.inl ⟨⟨z, hz⟩, hUL⟩) else none
    else none
  have hJF_col : J_col.IsSubgraph F_col := by
    intro p q
    rcases p with a | ⟨⟩ <;> rcases q with b | ⟨⟩
    · exact Finset.sum_le_sum fun e _ => by split_ifs; exact hK_le e; exact le_rfl
    · exact Finset.sum_le_sum fun w _ =>
        Finset.sum_le_sum fun e _ => by split_ifs; exact hK_le e; exact le_rfl
    · exact Finset.sum_le_sum fun w _ =>
        Finset.sum_le_sum fun e _ => by split_ifs; exact hK_le e; exact le_rfl
    · exact le_rfl
  -- Helper: monotonicity of `criticalA`: `1 ≤ s ≤ t → criticalA t ≤ c_A⁻¹ * criticalA s`.
  have hA_mono : ∀ s t : ℕ, 1 ≤ s → s ≤ t → criticalA t ≤ c_A⁻¹ * criticalA s := by
    intro s t hs1 hst
    have hrat := (hA_ratio s t hs1 hst).1
    have hge1 : (1 : ℝ) ≤ (t : ℝ) / (s : ℝ) := by
      rw [one_le_div (Nat.cast_pos.mpr hs1)]; exact_mod_cast hst
    have hca : c_A * criticalA t ≤ criticalA s :=
      (le_div_iff₀ (hA_pos t)).mp
        ((le_mul_of_one_le_right hc_A.le (Real.one_le_rpow hge1 (by linarith))).trans hrat)
    calc criticalA t = c_A⁻¹ * (c_A * criticalA t) := by field_simp [hc_A.ne']
      _ ≤ c_A⁻¹ * criticalA s := mul_le_mul_of_nonneg_left hca (inv_nonneg.mpr hc_A.le)
  -- Helper: `F_col.pair (inl a) (inr ()) ≤ C_3 * √(criticalA r)` for `2 * supDist a.1.1 y ≤ r / 4`!
  have hF_ghost_ub : ∀ a : ↥(U \ L), 2 * supDist a.1.1 y ≤ r / 4 →
      F_col.pair (Sum.inl a) (Sum.inr ()) ≤ C_3 * √(criticalA r) := by
    intro a ha
    rw [(F_col_pair_ghost_and_pair_eq_plusBox hβ_nn hr64 hy_in).1 a]
    let Q := closedCube y (r / 4 - 1)
    let Qa := closedCube a.1.1 (r / 16)
    have hQa_sub : Qa ⊆ Q := by
      intro z hz
      have h1 := (mem_closedCube_iff_supDist_b3 a.1.1 z (r / 16)).mp hz
      have htri := supDist_triangle_b3 z a.1.1 y
      exact (mem_closedCube_iff_supDist_b3 y z (r / 4 - 1)).mpr (by omega)
    have hQa_nb : ∀ q ∈ Qa, neighbours q ⊆ Q := by
      intro q hq z hz
      have hadj : Adjacent q z := (Finset.mem_filter.mp hz).2
      have h1 := supDist_adj_eq_one_b3 hadj
      have h2 := (mem_closedCube_iff_supDist_b3 a.1.1 q (r / 16)).mp hq
      have htri1 := supDist_triangle_b3 z q a.1.1
      rw [supDist_symm_b3 z q] at htri1
      have htri2 := supDist_triangle_b3 z a.1.1 y
      exact (mem_closedCube_iff_supDist_b3 y z (r / 4 - 1)).mpr (by omega)
    have ha_self : a.1.1 ∈ Qa := (mem_closedCube_iff_supDist_b3 a.1.1 a.1.1 (r / 16)).mpr (by simp [supDist, supNorm])
    have hant := ((plusBox_pair_and_mean_antitone hβ_nn hQa_sub hQa_nb).2 a.1.1 ha_self).2
    have hr16_N : ((r / 16 : ℕ) : ℝ) ≤ c_loc * (N : ℝ) := by
      have h1 : ((r / 16 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : r / 16 ≤ r)
      have h2 : cstar ≤ c_loc := (min_le_right _ _).trans (min_le_left _ _)
      exact h1.trans (hrN.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)))
    have hloc := (hlocβ.1 a.1.1 (r / 16) (by omega) hr16_N).2
    have hAr16 : criticalA (r / 16) ≤ C_A * (32 : ℝ) ^ pPlus * criticalA r := by
      have hrat := (hA_ratio (r / 16) r (by omega) (by omega)).2
      have hdiv_le : (r : ℝ) / ((r / 16 : ℕ) : ℝ) ≤ 32 := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < r / 16))]
        exact_mod_cast (by omega : r ≤ 32 * (r / 16))
      have hpow : ((r : ℝ) / ((r / 16 : ℕ) : ℝ)) ^ pPlus ≤ (32 : ℝ) ^ pPlus :=
        Real.rpow_le_rpow (by positivity) hdiv_le (by linarith)
      have h2 := hrat.trans (mul_le_mul_of_nonneg_left hpow hC_A.le)
      exact (div_le_iff₀ (hA_pos r)).mp h2
    calc boxMean β Q (boundaryField β Q (fun _ => 1)) a.1.1
        ≤ boxMean β Qa (boundaryField β Qa (fun _ => 1)) a.1.1 := hant
      _ ≤ C_loc * √(criticalA (r / 16)) := hloc
      _ ≤ C_loc * √(C_A * (32 : ℝ) ^ pPlus * criticalA r) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hAr16) hC_loc.le
      _ = C_3 * √(criticalA r) := by
          rw [Real.sqrt_mul (by positivity)]; dsimp [C_3]; ring
  -- Pointwise Clause 3 (for both `F_col` and `J_col`)
  have hcl3_pw : ∀ a : ↥(U \ L), 2 * supDist a.1.1 y ≤ r / 4 →
      0 ≤ J_col.pair (Sum.inl a) (Sum.inr ()) ∧
      J_col.pair (Sum.inl a) (Sum.inr ()) ≤ C_3 * √(criticalA r) := fun a ha =>
    ⟨fg_pair_nonneg J_col _ _, (fg_pair_mono hJF_col _ _).trans (hF_ghost_ub a ha)⟩
  -- Pointwise Clause 5 (for both `J_col` vs `J_box`, and `F_col` vs `F_box`)
  have hcl5_pw_gen : ∀ (K' : BoxEdge M_box → ℝ) (hK'_nn : ∀ e, 0 ≤ K' e)
      (hK'_le : ∀ e, K' e ≤ max β 0),
      let G_box := boxSubFiniteGraph M_box K' hK'_nn
      let G_col := collapsedLocalFiniteGraph M_box K' hK'_nn U L
      ∀ a b : ↥(U \ L), 2 * supDist a.1.1 y ≤ r / 4 → 2 * supDist b.1.1 y ≤ r / 4 →
        G_col.pair (Sum.inl a) (Sum.inl b) ≤ G_box.pair a.1 b.1 + C_3 ^ 2 * criticalA r := by
    intro K' hK'_nn hK'_le G_box G_col a b ha hb
    have hGF : G_col.IsSubgraph F_col := by
      intro p q
      rcases p with u | ⟨⟩ <;> rcases q with v | ⟨⟩
      · exact Finset.sum_le_sum fun e _ => by split_ifs; exact hK'_le e; exact le_rfl
      · exact Finset.sum_le_sum fun w _ =>
          Finset.sum_le_sum fun e _ => by split_ifs; exact hK'_le e; exact le_rfl
      · exact Finset.sum_le_sum fun w _ =>
          Finset.sum_le_sum fun e _ => by split_ifs; exact hK'_le e; exact le_rfl
      · exact le_rfl
    have h1 := fg_collapsed_pair_le_box_add_ghost G_box (U \ L) G_col (fun _ _ => rfl) a b
    have hga : G_col.pair (Sum.inl a) (Sum.inr ()) ≤ C_3 * √(criticalA r) :=
      (fg_pair_mono hGF _ _).trans (hF_ghost_ub a ha)
    have hgb : G_col.pair (Sum.inl b) (Sum.inr ()) ≤ C_3 * √(criticalA r) :=
      (fg_pair_mono hGF _ _).trans (hF_ghost_ub b hb)
    have hprod : G_col.pair (Sum.inl a) (Sum.inr ()) * G_col.pair (Sum.inl b) (Sum.inr ()) ≤
        C_3 ^ 2 * criticalA r := by
      calc G_col.pair (Sum.inl a) (Sum.inr ()) * G_col.pair (Sum.inl b) (Sum.inr ())
          ≤ (C_3 * √(criticalA r)) * (C_3 * √(criticalA r)) :=
            mul_le_mul hga hgb (fg_pair_nonneg G_col _ _) (by positivity)
        _ = C_3 ^ 2 * (√(criticalA r) * √(criticalA r)) := by ring
        _ = C_3 ^ 2 * criticalA r := by rw [Real.mul_self_sqrt (hA_pos r).le]
    exact h1.trans (add_le_add le_rfl hprod)
  -- Pointwise lower comparison `J_box.pair a.1 b.1 ≤ J_col.pair (inl a) (inl b)`
  have hJ_box_le_col : ∀ a b : ↥(U \ L), J_box.pair a.1 b.1 ≤ J_col.pair (Sum.inl a) (Sum.inl b) := by
    intro a b
    refine fg_pair_le_collapsed_of_cut J_box (U \ L) L Finset.sdiff_disjoint ?_ J_col
      (fun _ _ => rfl) (fun _ => rfl) a b
    intro u hu w hwI hwL
    have hdu : supDist u.1 y ≤ r / 4 - 1 := (mem_boxSubU_sdiff_L_iff hr4 u).mp hu
    have hdw_gt : r / 4 < supDist w.1 y := by
      by_contra hle; push Not at hle
      have hdw_ne : supDist w.1 y ≠ r / 4 := fun h => hwL ((mem_boxSubBdry_iff_supDist hr4 w).mpr h)
      exact hwI ((mem_boxSubU_sdiff_L_iff hr4 w).mpr (by omega))
    have hnadj : ¬ Adjacent u.1 w.1 := fun hadj => by
      have h1 := supDist_adj_eq_one_b3 hadj
      have htri := supDist_triangle_b3 w.1 u.1 y
      rw [supDist_symm_b3 w.1 u.1] at htri
      omega
    exact boxSubFiniteGraph_zero_of_not_adj M_box K_sub hK_nn hnadj
  -- Helper: Clause 5 for general `K'` (`J` and `F`).
  have hcl5_gen : ∀ (K' : BoxEdge M_box → ℝ) (hK'_nn : ∀ e, 0 ≤ K' e)
      (hK'_le : ∀ e, K' e ≤ max β 0),
      let G_box := boxSubFiniteGraph M_box K' hK'_nn
      let G_col := collapsedLocalFiniteGraph M_box K' hK'_nn U L
      ∀ (Q₁ Q₂ : Finset Site),
        (∀ z ∈ Q₁, 2 * supDist z y ≤ r / 4) → (∀ z ∈ Q₂, 2 * supDist z y ≤ r / 4) →
        G_col.pairMeasure (embCol Q₁) (embCol Q₂) ≤
          G_box.pairMeasure (embBox Q₁) (embBox Q₂) + C_3 ^ 2 * criticalA r := by
    intro K' hK'_nn hK'_le G_box G_col Q₁ Q₂ hQ₁ hQ₂
    have hQ₁' : ∀ z ∈ Q₁, supDist z y ≤ r / 4 - 1 := fun z hz => by have := hQ₁ z hz; omega
    have hQ₂' : ∀ z ∈ Q₂, supDist z y ≤ r / 4 - 1 := fun z hz => by have := hQ₂ z hz; omega
    rw [pairMeasure_collapsedEmb_eq U L G_col Q₁ Q₂,
        pairMeasure_embBox_eq hr4 G_box Q₁ Q₂ hQ₁' hQ₂']
    have hterm : ∀ a b : ↥(U \ L),
        uniformWeight Q₁ a.1.1 * uniformWeight Q₂ b.1.1 * G_col.pair (Sum.inl a) (Sum.inl b) ≤
        uniformWeight Q₁ a.1.1 * uniformWeight Q₂ b.1.1 * G_box.pair a.1 b.1 +
          uniformWeight Q₁ a.1.1 * uniformWeight Q₂ b.1.1 * (C_3 ^ 2 * criticalA r) := by
      intro a b
      by_cases ha : a.1.1 ∈ Q₁
      · by_cases hb : b.1.1 ∈ Q₂
        · have hpw := hcl5_pw_gen K' hK'_nn hK'_le a b (hQ₁ a.1.1 ha) (hQ₂ b.1.1 hb)
          have hw_nn : 0 ≤ uniformWeight Q₁ a.1.1 * uniformWeight Q₂ b.1.1 :=
            mul_nonneg (uniformWeight_nonneg _ _) (uniformWeight_nonneg _ _)
          have hmul := mul_le_mul_of_nonneg_left hpw hw_nn
          linarith
        · unfold uniformWeight; simp [hb]
      · unfold uniformWeight; simp [ha]
    have hsum1 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
      Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hterm a b
    simp_rw [Finset.sum_add_distrib] at hsum1
    have hrem : (∑ a : ↥(U \ L), ∑ b : ↥(U \ L),
        uniformWeight Q₁ a.1.1 * uniformWeight Q₂ b.1.1 * (C_3 ^ 2 * criticalA r)) ≤
        C_3 ^ 2 * criticalA r := by
      have hfac : (∑ a : ↥(U \ L), ∑ b : ↥(U \ L),
          uniformWeight Q₁ a.1.1 * uniformWeight Q₂ b.1.1 * (C_3 ^ 2 * criticalA r)) =
          (∑ a : ↥(U \ L), uniformWeight Q₁ a.1.1) *
          (∑ b : ↥(U \ L), uniformWeight Q₂ b.1.1) * (C_3 ^ 2 * criticalA r) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hfac]
      have h1 : (∑ a : ↥(U \ L), uniformWeight Q₁ a.1.1) ≤ 1 := sum_uniformWeight_UL_le_one U L Q₁
      have h2 : (∑ b : ↥(U \ L), uniformWeight Q₂ b.1.1) ≤ 1 := sum_uniformWeight_UL_le_one U L Q₂
      have h1_nn : 0 ≤ ∑ a : ↥(U \ L), uniformWeight Q₁ a.1.1 :=
        Finset.sum_nonneg fun _ _ => uniformWeight_nonneg _ _
      have h2_nn : 0 ≤ ∑ b : ↥(U \ L), uniformWeight Q₂ b.1.1 :=
        Finset.sum_nonneg fun _ _ => uniformWeight_nonneg _ _
      have hprod1 : (∑ a : ↥(U \ L), uniformWeight Q₁ a.1.1) * (∑ b : ↥(U \ L), uniformWeight Q₂ b.1.1) ≤ 1 := by
        calc _ ≤ 1 * 1 := mul_le_mul h1 h2 h2_nn zero_le_one
          _ = 1 := one_mul 1
      have hC3Ar_nn : 0 ≤ C_3 ^ 2 * criticalA r := mul_nonneg (sq_nonneg C_3) (hA_pos r).le
      calc _ ≤ 1 * (C_3 ^ 2 * criticalA r) := mul_le_mul_of_nonneg_right hprod1 hC3Ar_nn
        _ = C_3 ^ 2 * criticalA r := one_mul _
    exact hsum1.trans (add_le_add le_rfl hrem)
  -- Helper: `bandLoss` comparison (`bandLoss F_col J_col ι_col y m ν₀ ≤ bandLoss F_box J_box ι_box y m ν₀ + C_shift`)!
  have hloss_cmp : ∀ m : ℕ, 1 ≤ m → 16 * m ≤ r / 4 →
      bandLoss F_col J_col ι_col y m ν₀ ≤ bandLoss F_box J_box ι_box y m ν₀ + C_shift := by
    intro m hm1 h16m
    refine bandLoss_le_add_of_cell_diff F_col J_col ι_col F_box J_box ι_box y m hm1 hν₀
      (mul_nonneg (sq_nonneg C_3) (inv_nonneg.mpr hc_A.le)) fun j hj x hx => ?_
    let B := bandCell x (2 ^ j)
    have hB_sub : B ⊆ bandSet y m := (Finset.mem_filter.mp hx).2.2
    have hB_dist : ∀ z ∈ B, 2 * supDist z y ≤ r / 4 := fun z hz => by
      have hz6 : z ∈ closedCube y (6 * m) := (Finset.mem_sdiff.mp (hB_sub hz)).1
      have := (mem_closedCube_iff_supDist_b3 y z (6 * m)).mp hz6
      omega
    have hB_dist' : ∀ z ∈ B, supDist z y ≤ r / 4 - 1 := fun z hz => by
      have := hB_dist z hz; omega
    dsimp only
    rw [embeddedUniform_col_eq U L B, embeddedUniform_box_eq M_box B]
    have hF_up : F_col.pairMeasure (embCol B) (embCol B) ≤
        F_box.pairMeasure (embBox B) (embBox B) + C_3 ^ 2 * criticalA r :=
      hcl5_gen (fun _ => max β 0) (fun _ => le_max_right _ _) (fun _ => le_rfl) B B hB_dist hB_dist
    have hJ_lo : J_box.pairMeasure (embBox B) (embBox B) ≤ J_col.pairMeasure (embCol B) (embCol B) := by
      rw [pairMeasure_embBox_eq hr4 J_box B B hB_dist' hB_dist',
          pairMeasure_collapsedEmb_eq U L J_col B B]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      exact mul_le_mul_of_nonneg_left (hJ_box_le_col a b)
        (mul_nonneg (uniformWeight_nonneg _ _) (uniformWeight_nonneg _ _))
    have hAr_le : criticalA r / criticalA m ≤ c_A⁻¹ :=
      (div_le_iff₀ (hA_pos m)).mpr (hA_mono m r hm1 (by omega))
    have hnum_le : (F_col.pairMeasure (embCol B) (embCol B) - J_col.pairMeasure (embCol B) (embCol B)) -
        (F_box.pairMeasure (embBox B) (embBox B) - J_box.pairMeasure (embBox B) (embBox B)) ≤
        C_3 ^ 2 * criticalA r := by linarith
    rw [← sub_div]
    calc _ ≤ (C_3 ^ 2 * criticalA r) / criticalA m :=
          div_le_div_of_nonneg_right hnum_le (hA_pos m).le
      _ = C_3 ^ 2 * (criticalA r / criticalA m) := by ring
      _ ≤ C_3 ^ 2 * c_A⁻¹ := mul_le_mul_of_nonneg_left hAr_le (sq_nonneg C_3)
  -- Now prove the 5 clauses of `ordered_A3_therm_56_collapsed`!
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- **Clause 1:** `J_edge.collapsedConnectProb U L (boxSubCube M_box y ϱ₀) ≤ C_M * (criticalA m)⁻¹ * ∑ a, Vm a * J_col.pair(a, g)^2`
    intro ϱ₀ m hϱm hm1 h16m hloss_box
    let B := boxSubCube M_box y ϱ₀
    have hB_sub : B ⊆ U \ L := fun w hw => by
      have hd := (mem_closedCube_iff_supDist_b3 y w.1 ϱ₀).mp (mem_boxSubCube_iff.mp hw)
      exact (mem_boxSubU_sdiff_L_iff hr4 w).mpr (by omega)
    let B_in : Finset (↥(U \ L) ⊕ Unit) :=
      Finset.univ.filter fun p => ∃ a : ↥(U \ L), p = Sum.inl a ∧ a.1 ∈ B
    have hB_in_ne : B_in.Nonempty := by
      have hyM : y ∈ cube M_box := hy_in ((mem_closedCube_iff_supDist_b3 y y r).mpr (by simp [supDist, supNorm]))
      have hyB : (⟨y, hyM⟩ : cube M_box) ∈ B := mem_boxSubCube_iff.mpr
        ((mem_closedCube_iff_supDist_b3 y y ϱ₀).mpr (by simp [supDist, supNorm]))
      exact ⟨Sum.inl ⟨⟨y, hyM⟩, hB_sub hyB⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨⟨y, hyM⟩, hB_sub hyB⟩, rfl, hyB⟩⟩
    have h15m_N : ((15 * m : ℕ) : ℝ) ≤ c_bc * (N : ℝ) := by
      have h1 : ((15 * m : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 15 * m ≤ r)
      have h2 : cstar ≤ c_bc := (min_le_right _ _).trans (min_le_right _ _)
      exact h1.trans (hrN.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)))
    have hHom := isHomogeneousInCube_F_col_15m hβ_nn hr64 hm1 h16m hy_in
    have hpin := (hbcβ F_col J_col ι_col y m hm1 h15m_N hHom hJF_col).2 B_in (Sum.inr ()) hB_in_ne
      (fun p hp => by
        obtain ⟨a, rfl, haB⟩ := (Finset.mem_filter.mp hp).2
        have hd := (mem_closedCube_iff_supDist_b3 y a.1.1 ϱ₀).mp (mem_boxSubCube_iff.mp haB)
        refine ⟨a.1.1, (mem_closedCube_iff_supDist_b3 y a.1.1 m).mpr (by omega), ?_⟩
        dsimp only [ι_col]; rw [dif_pos a.1.2, dif_pos a.2])
      (fun w _ hι => by
        by_cases hwM : w ∈ cube M_box
        · by_cases hwUL : (⟨w, hwM⟩ : cube M_box) ∈ U \ L
          · dsimp only [ι_col] at hι; rw [dif_pos hwM, dif_pos hwUL] at hι; cases Option.some.inj hι
          · dsimp only [ι_col] at hι; rw [dif_pos hwM, dif_neg hwUL] at hι; cases hι
        · dsimp only [ι_col] at hι; rw [dif_neg hwM] at hι; cases hι)
    have hK_le : bandLoss F_col J_col ι_col y m ν₀ ≤ K_ub :=
      (hloss_cmp m hm1 h16m).trans (add_le_add hloss_box le_rfl)
    have hKloss_nn : 0 ≤ bandLoss F_col J_col ι_col y m ν₀ := by
      have h1 := bandLoss_ge_one_b3 hJF_col ι_col y m ν₀ (hA_pos m)
      linarith
    have hKP_le : bandLoss F_col J_col ι_col y m ν₀ ^ P' ≤ K_ub ^ P' :=
      Real.rpow_le_rpow hKloss_nn hK_le (by linarith)
    have hVm_eq : embeddedUniform ι_col (bandSet y m) = embCol (bandSet y m) :=
      embeddedUniform_col_eq U L (bandSet y m)
    have hpm_g : J_col.pairMeasure (fun v => if v = Sum.inr () then 1 else 0) (embCol (bandSet y m)) =
        ∑ a : ↥(U \ L), uniformWeight (bandSet y m) a.1.1 * J_col.pair (Sum.inl a) (Sum.inr ()) := by
      unfold FiniteGraph.pairMeasure
      rw [Finset.sum_eq_single (Sum.inr ())]
      · simp only [↓reduceIte, one_mul]
        rw [sum_sum_unit]
        simp only [embCol, collapsedEmb, Sum.elim_inl, Sum.elim_inr, zero_mul, add_zero]
        exact Finset.sum_congr rfl fun a _ => by rw [fg_pair_symm]
      · intro p _ hp; dsimp only; rw [if_neg hp]; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hVm_eq, hpm_g] at hpin
    set S_pin := ∑ a : ↥(U \ L), uniformWeight (bandSet y m) a.1.1 * J_col.pair (Sum.inl a) (Sum.inr ())
    have hS_nn : 0 ≤ S_pin := Finset.sum_nonneg fun a _ =>
      mul_nonneg (uniformWeight_nonneg _ _) (fg_pair_nonneg J_col _ _)
    have hmB_ub : J_col.condMeanOnConst B_in true (fun τ => spin (τ (Sum.inr ()))) ≤
        (C_band * K_ub ^ P') * S_pin / √(criticalA m) := by
      calc J_col.condMeanOnConst B_in true (fun τ => spin (τ (Sum.inr ())))
          ≤ C_band * bandLoss F_col J_col ι_col y m ν₀ ^ P' * S_pin / √(criticalA m) := hpin
        _ ≤ C_band * K_ub ^ P' * S_pin / √(criticalA m) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKP_le (by linarith)) hS_nn)
              (Real.sqrt_nonneg _)
    have hmB_nn : 0 ≤ J_col.condMeanOnConst B_in true (fun τ => spin (τ (Sum.inr ()))) :=
      fg_condMeanOnConst_nonneg J_col B_in (Sum.inr ())
    -- Apply Cauchy–Schwarz to `S_pin ^ 2`:
    have hCS : S_pin ^ 2 ≤ ∑ a : ↥(U \ L), uniformWeight (bandSet y m) a.1.1 *
        (J_col.pair (Sum.inl a) (Sum.inr ())) ^ 2 := by
      have hcs0 := weighted_sq_sum_mul_le (Finset.univ : Finset ↥(U \ L))
        (fun a => uniformWeight (bandSet y m) a.1.1)
        (fun _ => (1 : ℝ))
        (fun a => J_col.pair (Sum.inl a) (Sum.inr ()))
        (fun a _ => uniformWeight_nonneg _ _)
      simp only [mul_one, one_pow] at hcs0
      have hsum_w_le1 : (∑ a : ↥(U \ L), uniformWeight (bandSet y m) a.1.1) ≤ 1 :=
        sum_uniformWeight_UL_le_one U L (bandSet y m)
      have hrhs_nn : 0 ≤ ∑ a : ↥(U \ L), uniformWeight (bandSet y m) a.1.1 *
          (J_col.pair (Sum.inl a) (Sum.inr ())) ^ 2 :=
        Finset.sum_nonneg fun a _ => mul_nonneg (uniformWeight_nonneg _ _) (sq_nonneg _)
      exact hcs0.trans ((mul_le_mul_of_nonneg_right hsum_w_le1 hrhs_nn).trans (by rw [one_mul]))
    have hprob := collapsedConnectProb_le_condMeanOnConst_sq K_sub hK_nn hLU hB_sub
    have hAinv_nn : 0 ≤ (criticalA m)⁻¹ := inv_nonneg.mpr (hA_pos m).le
    have hCM_nn : 0 ≤ C_M := zero_le_one.trans hCM_ge1
    calc J_edge.collapsedConnectProb U L B
        ≤ (J_col.condMeanOnConst B_in true (fun τ => spin (τ (Sum.inr ())))) ^ 2 := hprob
      _ ≤ ((C_band * K_ub ^ P') * S_pin / √(criticalA m)) ^ 2 := pow_le_pow_left₀ hmB_nn hmB_ub 2
      _ = (C_band * K_ub ^ P') ^ 2 * (criticalA m)⁻¹ * S_pin ^ 2 := by
          rw [div_pow, mul_pow, Real.sq_sqrt (hA_pos m).le]; ring
      _ ≤ C_M * (criticalA m)⁻¹ *
            ∑ a : ↥(U \ L), uniformWeight (bandSet y m) a.1.1 * (J_col.pair (Sum.inl a) (Sum.inr ())) ^ 2 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hAinv_nn)
            hCS (sq_nonneg _) (mul_nonneg hCM_nn hAinv_nn)
  · -- **Clause 2:** band-cut inequality on `J_col` via `therm_ordered_band_and_pin_15m` part (a)!
    intro m hm1 h16m hloss_box α_in α_out hαin_nn hαout_nn hαin_supp hαin_g hαout_supp
    have h15m_N : ((15 * m : ℕ) : ℝ) ≤ c_bc * (N : ℝ) := by
      have h1 : ((15 * m : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 15 * m ≤ r)
      have h2 : cstar ≤ c_bc := (min_le_right _ _).trans (min_le_right _ _)
      exact h1.trans (hrN.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)))
    have hHom := isHomogeneousInCube_F_col_15m hβ_nn hr64 hm1 h16m hy_in
    have hcut_pt := (hbcβ F_col J_col ι_col y m hm1 h15m_N hHom hJF_col).1
    have hVm_eq : embeddedUniform ι_col (bandSet y m) = embCol (bandSet y m) :=
      embeddedUniform_col_eq U L (bandSet y m)
    have hK_le : bandLoss F_col J_col ι_col y m ν₀ ≤ K_ub :=
      (hloss_cmp m hm1 h16m).trans (add_le_add hloss_box le_rfl)
    have hKloss_nn : 0 ≤ bandLoss F_col J_col ι_col y m ν₀ := by
      have h1 := bandLoss_ge_one_b3 hJF_col ι_col y m ν₀ (hA_pos m); linarith
    have hCK_le : C_band * bandLoss F_col J_col ι_col y m ν₀ ^ P' ≤ C_M :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hKloss_nn hK_le (by linarith)) (by linarith)).trans
        (le_max_left _ _)
    -- Sum `hcut_pt` over all `(p, q)` weighted by `α_in p * α_out q`!
    have hpw : ∀ p q : ↥(U \ L) ⊕ Unit,
        α_in p * α_out q * J_col.pair p q ≤
        C_M * (α_in p * J_col.pairMeasure (fun v => if v = p then 1 else 0) (embCol (bandSet y m))) *
          (α_out q * J_col.pairMeasure (fun v => if v = q then 1 else 0) (embCol (bandSet y m))) /
          criticalA m := by
      intro p q
      by_cases hp : α_in p = 0
      · simp [hp]
      · by_cases hq : α_out q = 0
        · simp [hq]
        · rcases p with a | ⟨⟩
          · have ha_le : supDist a.1.1 y ≤ m := by
              by_contra hgt; push Not at hgt; exact hp (hαin_supp a hgt)
            have hq_out : ∀ w ∈ closedCube y (8 * m - 1), ι_col w ≠ some q := by
              intro w hw hι
              have hd_w := (mem_closedCube_iff_supDist_b3 y w (8 * m - 1)).mp hw
              by_cases hwM : w ∈ cube M_box
              · by_cases hwUL : (⟨w, hwM⟩ : cube M_box) ∈ U \ L
                · dsimp only [ι_col] at hι; rw [dif_pos hwM, dif_pos hwUL] at hι
                  rcases q with b | ⟨⟩
                  · have hbw : b.1.1 = w := (congrArg (fun u : ↥(U \ L) => u.1.1)
                      (Sum.inl.inj (Option.some.inj hι))).symm
                    exact hq (hαout_supp b (by rw [hbw]; omega))
                  · cases Option.some.inj hι
                · dsimp only [ι_col] at hι; rw [dif_pos hwM, dif_neg hwUL] at hι; cases hι
              · dsimp only [ι_col] at hι; rw [dif_neg hwM] at hι; cases hι
            have h1 := hcut_pt a.1.1 (Sum.inl a) q
              ((mem_closedCube_iff_supDist_b3 y a.1.1 m).mpr ha_le)
              (by dsimp only [ι_col]; rw [dif_pos a.1.2, dif_pos a.2]) hq_out
            rw [hVm_eq] at h1
            have hpm_nn : 0 ≤ J_col.pairMeasure (fun v => if v = Sum.inl a then 1 else 0) (embCol (bandSet y m)) *
                J_col.pairMeasure (fun v => if v = q then 1 else 0) (embCol (bandSet y m)) :=
              mul_nonneg (pairMeasure_delta_col_nonneg U L J_col (Sum.inl a) (bandSet y m))
                (pairMeasure_delta_col_nonneg U L J_col q (bandSet y m))
            have h2 : J_col.pair (Sum.inl a) q ≤
                C_M * J_col.pairMeasure (fun v => if v = Sum.inl a then 1 else 0) (embCol (bandSet y m)) *
                  J_col.pairMeasure (fun v => if v = q then 1 else 0) (embCol (bandSet y m)) /
                  criticalA m := by
              have h1' : J_col.pair (Sum.inl a) q ≤
                  (C_band * bandLoss F_col J_col ι_col y m ν₀ ^ P') *
                    (J_col.pairMeasure (fun v => if v = Sum.inl a then 1 else 0) (embCol (bandSet y m)) *
                     J_col.pairMeasure (fun v => if v = q then 1 else 0) (embCol (bandSet y m))) /
                    criticalA m := by
                have heq : C_band * bandLoss F_col J_col ι_col y m ν₀ ^ P' *
                    J_col.pairMeasure (fun v => if v = Sum.inl a then 1 else 0) (embCol (bandSet y m)) *
                    J_col.pairMeasure (fun v => if v = q then 1 else 0) (embCol (bandSet y m)) / criticalA m =
                    (C_band * bandLoss F_col J_col ι_col y m ν₀ ^ P') *
                    (J_col.pairMeasure (fun v => if v = Sum.inl a then 1 else 0) (embCol (bandSet y m)) *
                     J_col.pairMeasure (fun v => if v = q then 1 else 0) (embCol (bandSet y m))) / criticalA m := by ring
                exact heq ▸ h1
              calc J_col.pair (Sum.inl a) q
                  ≤ (C_band * bandLoss F_col J_col ι_col y m ν₀ ^ P') *
                      (J_col.pairMeasure (fun v => if v = Sum.inl a then 1 else 0) (embCol (bandSet y m)) *
                       J_col.pairMeasure (fun v => if v = q then 1 else 0) (embCol (bandSet y m))) /
                      criticalA m := h1'
                _ ≤ C_M *
                      (J_col.pairMeasure (fun v => if v = Sum.inl a then 1 else 0) (embCol (bandSet y m)) *
                       J_col.pairMeasure (fun v => if v = q then 1 else 0) (embCol (bandSet y m))) /
                      criticalA m :=
                    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCK_le hpm_nn) (hA_pos m).le
                _ = _ := by ring
            have hmul := mul_le_mul_of_nonneg_left h2 (mul_nonneg (hαin_nn (Sum.inl a)) (hαout_nn q))
            calc α_in (Sum.inl a) * α_out q * J_col.pair (Sum.inl a) q
                ≤ α_in (Sum.inl a) * α_out q * (C_M *
                    J_col.pairMeasure (fun v => if v = Sum.inl a then 1 else 0) (embCol (bandSet y m)) *
                    J_col.pairMeasure (fun v => if v = q then 1 else 0) (embCol (bandSet y m)) /
                    criticalA m) := hmul
              _ = _ := by ring
          · exact absurd hαin_g hp
    have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) =>
      Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => hpw p q
    have hpm_lin1 : (∑ p : ↥(U \ L) ⊕ Unit,
        α_in p * J_col.pairMeasure (fun v => if v = p then 1 else 0) (embCol (bandSet y m))) =
        J_col.pairMeasure α_in (embCol (bandSet y m)) := by
      unfold FiniteGraph.pairMeasure
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single p (fun u _ hu => by simp [hu]) (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, one_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    have hpm_lin2 : (∑ q : ↥(U \ L) ⊕ Unit,
        α_out q * J_col.pairMeasure (fun v => if v = q then 1 else 0) (embCol (bandSet y m))) =
        J_col.pairMeasure (embCol (bandSet y m)) α_out := by
      unfold FiniteGraph.pairMeasure
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_eq_single q (fun u _ hu => by simp [hu]) (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, one_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [fg_pair_symm]; ring
    have hrhs_eq : (∑ p : ↥(U \ L) ⊕ Unit, ∑ q : ↥(U \ L) ⊕ Unit,
        C_M * (α_in p * J_col.pairMeasure (fun v => if v = p then 1 else 0) (embCol (bandSet y m))) *
          (α_out q * J_col.pairMeasure (fun v => if v = q then 1 else 0) (embCol (bandSet y m))) /
          criticalA m) =
        C_M * J_col.pairMeasure α_in (embCol (bandSet y m)) *
          J_col.pairMeasure (embCol (bandSet y m)) α_out / criticalA m := by
      rw [← hpm_lin1, ← hpm_lin2]
      symm
      rw [Finset.mul_sum, Finset.sum_div]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    exact hsum.trans (le_of_eq hrhs_eq)
  · -- **Clause 3:** `0 ≤ J_col.pair (inl a) (inr ()) ≤ C_0 * √(criticalA r)`
    intro a ha
    obtain ⟨h1, h2⟩ := hcl3_pw a ha
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right hC3_le_C0 (Real.sqrt_nonneg _))⟩
  · -- **Clause 4:** `0 ≤ J_col.pairMeasure (embCol Q₁) (embCol (bandSet y m)) ≤ C_0 * criticalA m`
    intro m Q₁ hm1 h16m hQ₁
    have hnn : 0 ≤ J_col.pairMeasure (embCol Q₁) (embCol (bandSet y m)) := by
      rw [pairMeasure_collapsedEmb_eq]
      exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (mul_nonneg (uniformWeight_nonneg _ _) (uniformWeight_nonneg _ _))
          (fg_pair_nonneg J_col _ _)
    refine ⟨hnn, ?_⟩
    -- Pointwise bound: for `a ∈ Q₁` (`supDist a y ≤ m`) and `b ∈ bandSet y m` (`2m ≤ supDist b y ≤ 6m`),
    -- `J_col.pair (inl a) (inl b) ≤ F_col.pair (inl a) (inl b) ≤ C_4 * criticalA m`.
    have hpw4 : ∀ a b : ↥(U \ L), a.1.1 ∈ Q₁ → b.1.1 ∈ bandSet y m →
        J_col.pair (Sum.inl a) (Sum.inl b) ≤ C_4 * criticalA m := by
      intro a b haQ hbBand
      have hda : supDist a.1.1 y ≤ m := hQ₁ a.1.1 haQ
      have hdb_le : supDist b.1.1 y ≤ 6 * m :=
        (mem_closedCube_iff_supDist_b3 y b.1.1 (6 * m)).mp (Finset.mem_sdiff.mp hbBand).1
      have hdb_ge : 2 * m ≤ supDist b.1.1 y := by
        have hnot := (Finset.mem_sdiff.mp hbBand).2
        by_contra hlt; push Not at hlt
        apply hnot; unfold openCube; rw [Fintype.mem_piFinset]
        intro i
        have hi : ((b.1.1 - y) i).natAbs < 2 * m :=
          (Finset.le_sup (f := fun j : Fin 3 => ((b.1.1 - y) j).natAbs) (Finset.mem_univ i)).trans_lt hlt
        have hsub : (b.1.1 - y) i = b.1.1 i - y i := rfl
        rw [hsub] at hi; exact Finset.mem_Ioo.mpr (by omega)
      have hab_ge : m ≤ supDist a.1.1 b.1.1 := by
        have htri := supDist_triangle_b3 b.1.1 a.1.1 y
        rw [supDist_symm_b3 b.1.1 a.1.1] at htri; omega
      have hab_le_N : supDist a.1.1 b.1.1 ≤ N := by
        have htri := supDist_triangle_b3 a.1.1 y b.1.1
        rw [supDist_symm_b3 y b.1.1] at htri
        have h1 : (r : ℝ) ≤ (N : ℝ) := hrN.trans
          ((mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans (by rw [one_mul]))
        have hr_le_N : r ≤ N := by exact_mod_cast h1
        omega
      -- Use `F_col.pair a b = plusBoxExpect β Q (σ_a σ_b) ≤ freeBoxPair β Q a b + m_a m_b`
      -- and `freeBoxPair β Q a b ≤ plusPair β a b ≤ C_G * criticalA (supDist a b) ≤ C_G * c_A⁻¹ * criticalA m`!
      have hJF_ab : J_col.pair (Sum.inl a) (Sum.inl b) ≤ F_col.pair (Sum.inl a) (Sum.inl b) :=
        fg_pair_mono hJF_col _ _
      have hF_split := fg_sum_pair_le_in_add_ghost F_col a b
      let F_in : FiniteGraph ↥(U \ L) :=
        { J := fun u v => F_col.J (Sum.inl u) (Sum.inl v)
          symm := fun u v => F_col.symm _ _
          nonneg := fun u v => F_col.nonneg _ _
          diag := fun u => F_col.diag _ }
      -- Bound `F_in.pair a b ≤ plusPair β a.1.1 b.1.1` (monotone limit of free cubes!)
      have hFin_le_plusPair : F_in.pair a b ≤ plusPair β a.1.1 b.1.1 := by
        let Q := closedCube y (r / 4 - 1)
        have hFin_eq_free : F_in.pair a b = boxExpect β Q 0 (fun σ => spin (σ a.1.1) * spin (σ b.1.1)) := by
          have hQ_sub : Q ⊆ cube M_box := fun z hz =>
            hy_in ((mem_closedCube_iff_supDist_b3 y z r).mpr
              (by have := (mem_closedCube_iff_supDist_b3 y z (r / 4 - 1)).mp hz; omega))
          let eqvQ : ↥(U \ L) ≃ ↥Q :=
            { toFun := fun u => ⟨u.1.1, (mem_closedCube_iff_supDist_b3 y u.1.1 (r / 4 - 1)).mpr
                ((mem_boxSubU_sdiff_L_iff hr4 u.1).mp u.2)⟩
              invFun := fun q => ⟨⟨q.1, hQ_sub q.2⟩, (mem_boxSubU_sdiff_L_iff hr4 ⟨q.1, hQ_sub q.2⟩).mpr
                ((mem_closedCube_iff_supDist_b3 y q.1 (r / 4 - 1)).mp q.2)⟩
              left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
              right_inv := fun _ => Subtype.ext rfl }
          let eqvSpin : (↥(U \ L) → Bool) ≃ (↥Q → Bool) := Equiv.arrowCongr eqvQ (Equiv.refl Bool)
          have hwt : ∀ σ : ↥(U \ L) → Bool,
              weight F_in.J 0 σ = weight (fun u v : ↥Q => coupling β u.1 v.1) 0 (eqvSpin σ) := fun σ => by
            unfold weight interaction; congr 1
            simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
            congr 1; rw [← Equiv.sum_comp eqvQ]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Equiv.sum_comp eqvQ]
            refine Finset.sum_congr rfl fun v _ => ?_
            have h1 : eqvSpin σ (eqvQ u) = σ u := by dsimp only [eqvSpin, Equiv.arrowCongr]; simp
            have h2 : eqvSpin σ (eqvQ v) = σ v := by dsimp only [eqvSpin, Equiv.arrowCongr]; simp
            rw [h1, h2]
            have hJuv : F_in.J u v = coupling β (eqvQ u).1 (eqvQ v).1 := by
              dsimp only [F_in, F_col, collapsedLocalFiniteGraph, coupling, eqvQ]
              rw [boxSubFiniteGraph_const_eq M_box (max β 0) (le_max_right _ _), max_eq_left hβ_nn]
              rfl
            rw [hJuv]
          unfold FiniteGraph.pair FiniteGraph.expect boxExpect gibbsMean partitionFn
          congr 1
          · rw [← Equiv.sum_comp eqvSpin]
            refine Finset.sum_congr rfl fun σ _ => ?_
            change weight F_in.J 0 σ * (spin (σ a) * spin (σ b)) =
                weight (fun u v : ↥Q => coupling β u.1 v.1) 0 (eqvSpin σ) *
                  (spin (extend Q (eqvSpin σ) a.1.1) * spin (extend Q (eqvSpin σ) b.1.1))
            rw [hwt σ]
            have haQ : a.1.1 ∈ Q := (eqvQ a).2
            have hbQ : b.1.1 ∈ Q := (eqvQ b).2
            have h1 : extend Q (eqvSpin σ) a.1.1 = σ a := by
              unfold extend; rw [dif_pos haQ]
              change σ (eqvQ.symm (eqvQ a)) = σ a; rw [eqvQ.symm_apply_apply]
            have h2 : extend Q (eqvSpin σ) b.1.1 = σ b := by
              unfold extend; rw [dif_pos hbQ]
              change σ (eqvQ.symm (eqvQ b)) = σ b; rw [eqvQ.symm_apply_apply]
            rw [h1, h2]
          · rw [← Equiv.sum_comp eqvSpin]
            exact Finset.sum_congr rfl fun σ _ => by
              change weight F_in.J 0 σ = weight (fun u v : ↥Q => coupling β u.1 v.1) 0 (eqvSpin σ)
              exact hwt σ
        rw [hFin_eq_free]
        have hQ_sub : Q ⊆ cube M_box := fun z hz =>
          hy_in ((mem_closedCube_iff_supDist_b3 y z r).mpr
            (by have := (mem_closedCube_iff_supDist_b3 y z (r / 4 - 1)).mp hz; omega))
        have haQ : a.1.1 ∈ Q := (mem_closedCube_iff_supDist_b3 y a.1.1 (r / 4 - 1)).mpr
          ((mem_boxSubU_sdiff_L_iff hr4 a.1).mp a.2)
        have hbQ : b.1.1 ∈ Q := (mem_closedCube_iff_supDist_b3 y b.1.1 (r / 4 - 1)).mpr
          ((mem_boxSubU_sdiff_L_iff hr4 b.1).mp b.2)
        exact freeBox_pair_le_plusPair hβ_nn hfree_lim hpair_free hQ_sub haQ hbQ
      have hG_ab : plusPair β a.1.1 b.1.1 ≤ C_G * criticalA (supDist a.1.1 b.1.1) := by
        have htrans_ab : plusPair β a.1.1 b.1.1 = plusPair β 0 (b.1.1 - a.1.1) := by
          have h1 := (htrans a.1.1 b.1.1 (-a.1.1)).1
          have h0 : a.1.1 + -a.1.1 = 0 := add_neg_cancel _
          have hsub : b.1.1 + -a.1.1 = b.1.1 - a.1.1 := (sub_eq_add_neg _ _).symm
          rw [h0, hsub] at h1
          exact h1.symm
        have hdist_eq : supNorm (b.1.1 - a.1.1) = supDist a.1.1 b.1.1 := by
          rw [supDist_symm_b3]; rfl
        have hmin_eq : min (supNorm (b.1.1 - a.1.1)) (firstExcessScale β δ) = supDist a.1.1 b.1.1 := by
          rw [hdist_eq]; exact Nat.min_eq_left hab_le_N
        have hne_ba : b.1.1 - a.1.1 ≠ 0 := fun h0 => by
          have hd0 : supDist a.1.1 b.1.1 = 0 := by rw [← hdist_eq, h0]; simp [supNorm]
          omega
        rw [htrans_ab, ← hmin_eq]
        exact (hGβ (b.1.1 - a.1.1) hne_ba).2
      have hga := hF_ghost_ub a (by omega)
      have hgb := hF_ghost_ub b (by omega)
      have hprod : F_col.pair (Sum.inl a) (Sum.inr ()) * F_col.pair (Sum.inl b) (Sum.inr ()) ≤
          C_3 ^ 2 * criticalA r := by
        calc _ ≤ (C_3 * √(criticalA r)) * (C_3 * √(criticalA r)) :=
              mul_le_mul hga hgb (fg_pair_nonneg F_col _ _) (by positivity)
          _ = C_3 ^ 2 * (√(criticalA r) * √(criticalA r)) := by ring
          _ = C_3 ^ 2 * criticalA r := by rw [Real.mul_self_sqrt (hA_pos r).le]
      have hA_ab := hA_mono m (supDist a.1.1 b.1.1) hm1 hab_ge
      have hA_r := hA_mono m r hm1 (by omega)
      calc J_col.pair (Sum.inl a) (Sum.inl b)
          ≤ F_col.pair (Sum.inl a) (Sum.inl b) := hJF_ab
        _ ≤ F_in.pair a b + F_col.pair (Sum.inl a) (Sum.inr ()) * F_col.pair (Sum.inl b) (Sum.inr ()) := hF_split
        _ ≤ C_G * criticalA (supDist a.1.1 b.1.1) + C_3 ^ 2 * criticalA r :=
            add_le_add (hFin_le_plusPair.trans hG_ab) hprod
        _ ≤ C_G * (c_A⁻¹ * criticalA m) + C_3 ^ 2 * (c_A⁻¹ * criticalA m) :=
            add_le_add (mul_le_mul_of_nonneg_left hA_ab hC_G.le) (mul_le_mul_of_nonneg_left hA_r (by positivity))
        _ = C_4 * criticalA m := by dsimp [C_4]; ring
    rw [pairMeasure_collapsedEmb_eq]
    have hsum4 : (∑ a : ↥(U \ L), ∑ b : ↥(U \ L),
        uniformWeight Q₁ a.1.1 * uniformWeight (bandSet y m) b.1.1 * J_col.pair (Sum.inl a) (Sum.inl b)) ≤
        (∑ a : ↥(U \ L), uniformWeight Q₁ a.1.1) * (∑ b : ↥(U \ L), uniformWeight (bandSet y m) b.1.1) *
          (C_4 * criticalA m) := by
      have hrhs_exp : (∑ a : ↥(U \ L), uniformWeight Q₁ a.1.1) *
          (∑ b : ↥(U \ L), uniformWeight (bandSet y m) b.1.1) * (C_4 * criticalA m) =
          ∑ a : ↥(U \ L), ∑ b : ↥(U \ L),
            uniformWeight Q₁ a.1.1 * uniformWeight (bandSet y m) b.1.1 * (C_4 * criticalA m) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hrhs_exp]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      by_cases ha : a.1.1 ∈ Q₁
      · by_cases hb : b.1.1 ∈ bandSet y m
        · exact mul_le_mul_of_nonneg_left (hpw4 a b ha hb)
            (mul_nonneg (uniformWeight_nonneg _ _) (uniformWeight_nonneg _ _))
        · unfold uniformWeight; simp [hb]
      · unfold uniformWeight; simp [ha]
    have h1 : (∑ a : ↥(U \ L), uniformWeight Q₁ a.1.1) ≤ 1 := sum_uniformWeight_UL_le_one U L Q₁
    have h2 : (∑ b : ↥(U \ L), uniformWeight (bandSet y m) b.1.1) ≤ 1 :=
      sum_uniformWeight_UL_le_one U L (bandSet y m)
    have h1_nn : 0 ≤ ∑ a : ↥(U \ L), uniformWeight Q₁ a.1.1 :=
      Finset.sum_nonneg fun _ _ => uniformWeight_nonneg _ _
    have h2_nn : 0 ≤ ∑ b : ↥(U \ L), uniformWeight (bandSet y m) b.1.1 :=
      Finset.sum_nonneg fun _ _ => uniformWeight_nonneg _ _
    have hC4_nn : 0 ≤ C_4 := add_nonneg (mul_nonneg hC_G.le (inv_nonneg.mpr hc_A.le))
      (mul_nonneg (sq_nonneg C_3) (inv_nonneg.mpr hc_A.le))
    calc _ ≤ (∑ a : ↥(U \ L), uniformWeight Q₁ a.1.1) *
            (∑ b : ↥(U \ L), uniformWeight (bandSet y m) b.1.1) * (C_4 * criticalA m) := hsum4
      _ ≤ (1 * 1) * (C_4 * criticalA m) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 h2_nn zero_le_one) (mul_nonneg hC4_nn (hA_pos m).le)
      _ = C_4 * criticalA m := by ring
      _ ≤ C_0 * criticalA m := mul_le_mul_of_nonneg_right hC4_le_C0 (hA_pos m).le
  · -- **Clause 5:** `0 ≤ J_box.pairMeasure ... ∧ 0 ≤ J_col.pairMeasure ... ∧ J_col.pairMeasure ≤ J_box.pairMeasure + C_0 * criticalA r`
    intro Q₁ Q₂ hQ₁ hQ₂
    have hbox_nn : 0 ≤ J_box.pairMeasure (embBox Q₁) (embBox Q₂) :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
        mul_nonneg (mul_nonneg (uniformWeight_nonneg _ _) (uniformWeight_nonneg _ _))
          (fg_pair_nonneg J_box u v)
    have hcol_nn : 0 ≤ J_col.pairMeasure (embCol Q₁) (embCol Q₂) := by
      rw [pairMeasure_collapsedEmb_eq]
      exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (mul_nonneg (uniformWeight_nonneg _ _) (uniformWeight_nonneg _ _))
          (fg_pair_nonneg J_col _ _)
    have h5 := hcl5_gen K_sub hK_nn hK_le Q₁ Q₂ hQ₁ hQ₂
    exact ⟨hbox_nn, hcol_nn, h5.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hC3sq_le_C0 (hA_pos r).le))⟩

end IsingOrderedGap.AppBB3Collapsed

