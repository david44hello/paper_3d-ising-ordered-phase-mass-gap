-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.AppA_LossMatrix
import all IsingOrderedGap.Proofs.AppA_Identities
import all IsingOrderedGap.Proofs.AppA_LossMatrix

/-!
# Proof of the two ghost-weighted two-copy bounds of Lemma A.6 (`join:pairtail`)

Discharges Clauses 2 and 3 of the two-copy loss estimate
directly from `LocalOrderedInputs.exists_sep_bound` (`Ordered` Theorem 2.5(iv)), the finite-graph
Markov property (`j3_markov_shell_decoupling`), zero-field spin-flip symmetry, and two-copy
Cauchy–Schwarz (`twoCopyMean_cs_and_moments`):
1. `a6_subgraph_factorization`: on any subgraph `J ≤ F` of a finite graph `F` homogeneous in
   `Q_{20 R}(z)`, any event depending only on `Q_{8 R}(z)` and any exterior event depending only
   on vertices outside `openCube z (16 * R)` factor up to `exp(±2 C_sep)`.
2. `a6_ghost_lower_bound` (Clause 2): for `g ∉ D` outside `Q_{20 R}(z)` and `Φ ≥ 0` depending
   only on `Q_{8 R}(z)`, `E_{(F-D)⊗(F-D)}[1_{p_g ≠ 0} Φ(p_D)] ≥ (1/2) exp(-4 C_sep) E[Φ(p_D)]`.
3. `a6_ghost_upper_bound` (Clause 3): for `s, g` outside `Q_{20 R}(z)`, `π ≥ 0` in `Q_R(z)`, and
   `ψ ≥ 0` depending only on `Q_{8 R}(z)`,
   `|E_{F⊗F}[q_π q_s 1_{p_g ≠ 0} ψ(p)]| ≤ exp(4 C_sep) p(1-p) √(G_F(π, π)) √(E[ψ(p)²])`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators ENNReal Classical

namespace IsingOrderedGap.AppAFull

/-! ### 1. Exact `assignmentMass` and finite-graph Markov ratio on `Q_{16 R}(z)` -/

private lemma assignmentMass_couplingLaw_eq_local (J_c : Site → Site → ℝ) (Λ S : Finset Site)
    (τ : Site → Bool) (hSΛ : S ⊆ Λ) :
    assignmentMass (couplingLaw J_c Λ 0 : Measure (Site → Bool)) S τ =
      gibbsMean (fun u v : Λ => J_c u.1 v.1) (fun _ => 0)
        (fun σ => if ∀ x ∈ S, extend Λ σ x = τ x then 1 else 0) ∧
    0 < assignmentMass (couplingLaw J_c Λ 0 : Measure (Site → Bool)) S τ := by
  classical
  let E : Set (Site → Bool) := {σ : Site → Bool | ∀ x ∈ S, σ x = τ x}
  have hZ := partitionFn_pos (fun u v : Λ => J_c u.1 v.1) (fun _ => 0)
  have hval : assignmentMass (couplingLaw J_c Λ 0 : Measure (Site → Bool)) S τ =
      gibbsMean (fun u v : Λ => J_c u.1 v.1) (fun _ => 0)
        (fun σ => if ∀ x ∈ S, extend Λ σ x = τ x then 1 else 0) := by
    unfold assignmentMass Measure.real
    change ((∑ σ : Λ → Bool,
        ENNReal.ofReal (weight (fun u v : Λ => J_c u.1 v.1) (fun _ => 0) σ /
          partitionFn (fun u v : Λ => J_c u.1 v.1) (fun _ => 0)) •
        Measure.dirac (extend Λ σ) : Measure (Site → Bool)) E).toReal = _
    rw [Measure.coe_finsetSum, Finset.sum_apply]
    have hterm : ∀ σ : Λ → Bool,
        (ENNReal.ofReal (weight (fun u v : Λ => J_c u.1 v.1) (fun _ => 0) σ /
          partitionFn (fun u v : Λ => J_c u.1 v.1) (fun _ => 0)) •
          Measure.dirac (extend Λ σ)) E =
        ENNReal.ofReal (if ∀ x ∈ S, extend Λ σ x = τ x then
          weight (fun u v : Λ => J_c u.1 v.1) (fun _ => 0) σ /
            partitionFn (fun u v : Λ => J_c u.1 v.1) (fun _ => 0) else 0) := by
      intro σ
      rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' (extend Λ σ)]
      · by_cases hσ : extend Λ σ ∈ E
        · have hcond : ∀ x ∈ S, extend Λ σ x = τ x := hσ
          simp only [hσ, Set.indicator_of_mem, Pi.one_apply, mul_one, if_pos hcond]
        · have hcond : ¬ ∀ x ∈ S, extend Λ σ x = τ x := hσ
          simp only [hσ, not_false_eq_true, Set.indicator_of_notMem, mul_zero, if_neg hcond, ENNReal.ofReal_zero]
      · have hEq : E = ⋂ x ∈ S, (fun σ : Site → Bool => σ x) ⁻¹' {τ x} := by ext σ; simp [E]
        rw [hEq]
        exact MeasurableSet.biInter (Finset.countable_toSet S) fun x _ =>
          (isOpen_discrete {τ x}).measurableSet.preimage (measurable_pi_apply x)
    rw [Finset.sum_congr rfl fun σ _ => hterm σ]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ => by
      split_ifs; exact div_nonneg (weight_pos _ _ σ).le hZ.le; exact le_rfl)]
    rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun σ _ => by
      split_ifs; exact div_nonneg (weight_pos _ _ σ).le hZ.le; exact le_rfl)]
    unfold gibbsMean
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => by
      by_cases hcond : ∀ x ∈ S, extend Λ σ x = τ x
      · simp only [if_pos hcond, mul_one]
      · simp only [if_neg hcond, mul_zero, zero_div]
  refine ⟨hval, ?_⟩
  rw [hval]
  unfold gibbsMean
  refine div_pos ?_ hZ
  let σ₀ : Λ → Bool := fun x => τ x.1
  have hσ₀ : ∀ x ∈ S, extend Λ σ₀ x = τ x := fun x hx => by simp [extend, hSΛ hx, σ₀]
  refine Finset.sum_pos' (fun σ _ => by
    dsimp only
    split_ifs
    · exact mul_nonneg (weight_pos _ _ σ).le zero_le_one
    · simp) ⟨σ₀, Finset.mem_univ σ₀, ?_⟩
  dsimp only
  rw [if_pos hσ₀, mul_one]
  exact weight_pos _ _ σ₀

private lemma mem_openCube_iff_supDist_lt (z x : Site) (R : ℕ) :
    x ∈ openCube z R ↔ supDist x z < R := by
  simp only [openCube, Fintype.mem_piFinset, Finset.mem_Ioo, supDist, supNorm]
  constructor
  · intro hx
    rcases Nat.eq_zero_or_pos R with rfl | hR
    · have h0 := hx 0; omega
    · refine (Finset.sup_lt_iff hR).mpr fun i _ => ?_
      have hi := hx i
      simp only [Pi.sub_apply]
      omega
  · intro hlt i
    have hi : ((x - z) i).natAbs < R :=
      lt_of_le_of_lt (Finset.le_sup (f := fun j : Fin 3 => ((x - z) j).natAbs) (Finset.mem_univ i)) hlt
    simp only [Pi.sub_apply] at hi
    omega

private lemma mem_closedCube_of_adjacent_openCube {z x y : Site} {R : ℕ}
    (hx : x ∈ openCube z R) (hadj : Adjacent x y) : y ∈ closedCube z R := by
  have hx' := (mem_openCube_iff_supDist_lt z x R).mp hx
  have hyx : supDist y x ≤ 1 := by
    unfold supDist supNorm
    refine Finset.sup_le fun i _ => ?_
    have hsum : ∑ j : Fin 3, |x j - y j| = 1 := hadj
    have hle : |x i - y i| ≤ ∑ j : Fin 3, |x j - y j| :=
      Finset.single_le_sum (f := fun j : Fin 3 => |x j - y j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    rw [hsum] at hle
    have hle' := abs_le.mp hle
    simp only [Pi.sub_apply]
    omega
  have htri : supDist y z ≤ supDist y x + supDist x z := by
    unfold supDist supNorm
    refine Finset.sup_le fun i _ => ?_
    have h1 : ((y - x) i).natAbs ≤ supDist y x :=
      Finset.le_sup (f := fun j : Fin 3 => ((y - x) j).natAbs) (Finset.mem_univ i)
    have h2 : ((x - z) i).natAbs ≤ supDist x z :=
      Finset.le_sup (f := fun j : Fin 3 => ((x - z) j).natAbs) (Finset.mem_univ i)
    have hadd : (y - z) i = (y - x) i + (x - z) i := by simp
    rw [hadd]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add h1 h2)
  have hle : supDist y z ≤ R := by omega
  exact AppA1Local261GProof.mem_closedCube_of_supDist_le hle

private lemma gibbsMean_iso_field {W₁ W₂ : Type*} [Fintype W₁] [DecidableEq W₁]
    [Fintype W₂] [DecidableEq W₂]
    (e : W₁ ≃ W₂) (K₁ : W₁ → W₁ → ℝ) (K₂ : W₂ → W₂ → ℝ) (g₁ : W₁ → ℝ) (g₂ : W₂ → ℝ)
    (f₁ : (W₁ → Bool) → ℝ) (f₂ : (W₂ → Bool) → ℝ)
    (hK : ∀ a b : W₁, K₂ (e a) (e b) = K₁ a b)
    (hg : ∀ a : W₁, g₂ (e a) = g₁ a)
    (hf : ∀ ξ : W₂ → Bool, f₂ ξ = f₁ (fun a => ξ (e a))) :
    (∑ ξ : W₂ → Bool, weight K₂ g₂ ξ * f₂ ξ) / partitionFn K₂ g₂ =
    (∑ ξ : W₁ → Bool, weight K₁ g₁ ξ * f₁ ξ) / partitionFn K₁ g₁ := by
  let eC : (W₂ → Bool) ≃ (W₁ → Bool) := Equiv.arrowCongr e.symm (Equiv.refl Bool)
  have hw : ∀ ξ : W₂ → Bool, weight K₂ g₂ ξ = weight K₁ g₁ (eC ξ) := by
    intro ξ; unfold weight interaction; congr 1; congr 1
    · congr 1
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun b _ => ?_
      have ha : eC ξ a = ξ (e a) := by simp [eC]
      have hb : eC ξ b = ξ (e b) := by simp [eC]
      rw [hK a b, ha, hb]
    · rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun a _ => ?_
      have ha : eC ξ a = ξ (e a) := by simp [eC]
      rw [hg a, ha]
  have hZ : partitionFn K₂ g₂ = partitionFn K₁ g₁ := by
    unfold partitionFn
    rw [← Equiv.sum_comp eC.symm]
    refine Finset.sum_congr rfl fun ξ _ => by simpa using hw (eC.symm ξ)
  rw [hZ]; congr 1
  rw [← Equiv.sum_comp eC.symm]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  have hw' := hw (eC.symm ξ); simp only [Equiv.apply_symm_apply] at hw'
  rw [hw', hf (eC.symm ξ)]
  congr 1; congr 1; funext a; simp [eC]

/-- Inner spin-assignment event on a finite lattice cube `B_lat` embedded via `ι`. -/
def innerCubeEvent {V : Type*} (ι : Site → Option V) (B_lat : Finset Site)
    (α : Site → Bool) (σ : V → Bool) : Prop :=
  ∀ x ∈ B_lat, ∀ v : V, ι x = some v → σ v = α x

private lemma subgraph_condMeanOn_eq_assignmentMass_ratio
    {V : Type*} [Fintype V] [DecidableEq V]
    (F J : FiniteGraph V) (ι : Site → Option V) (β : ℝ) (z : Site) (R : ℕ)
    (hR : 1 ≤ R) (hJF : J.IsSubgraph F) (hHom : IsHomogeneousInCube F ι β z (20 * R)) :
    let Λ := closedCube z (16 * R)
    let U := openCube z (16 * R)
    let D_lat := Λ \ U
    let B_lat := closedCube z (8 * R)
    let p_int : V → Prop := fun v => ∃ x ∈ U, ι x = some v
    let J_lat : Site → Site → ℝ := fun x y =>
      if Adjacent x y ∧ x ∈ Λ ∧ y ∈ Λ then
        match ι x, ι y with
        | some u, some v => J.J u v
        | _, _ => 0
      else 0
    IsCoupling 0 β J_lat ∧
    ∀ (α : Site → Bool) (η : {v : V // ¬ p_int v} → Bool),
      let τ : Site → Bool := fun x => if x ∈ B_lat then α x else AppA1Local261GProof.extSiteConfig ι p_int η x
      AppA1Local261GProof.condMeanOn J p_int (fun σ => if innerCubeEvent ι B_lat α σ then 1 else 0) η =
        assignmentMass (couplingLaw J_lat Λ 0 : Measure (Site → Bool)) (B_lat ∪ D_lat) τ /
          assignmentMass (couplingLaw J_lat Λ 0 : Measure (Site → Bool)) D_lat τ := by
  classical
  intro Λ U D_lat B_lat p_int J_lat
  have hΛ_sub : Λ ⊆ closedCube z (20 * R) :=
    AppA1Local261GProof.closedCube_mono z (by omega)
  have hU_sub_Λ : U ⊆ Λ := fun x hx =>
    AppA1Local261GProof.mem_closedCube_of_supDist_le (((mem_openCube_iff_supDist_lt z x (16 * R)).mp hx).le)
  have hB_sub_U : B_lat ⊆ U := fun x hx => by
    rw [mem_openCube_iff_supDist_lt]
    have hle : supDist x z ≤ 8 * R := by
      simp only [B_lat, closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hx
      unfold supDist supNorm
      refine Finset.sup_le fun i _ => ?_
      have := hx i; simp only [Pi.sub_apply]; omega
    omega
  have hB_sub_Λ : B_lat ⊆ Λ := hB_sub_U.trans hU_sub_Λ
  have hD_sub_Λ : D_lat ⊆ Λ := Finset.sdiff_subset
  have hBD_sub_Λ : B_lat ∪ D_lat ⊆ Λ := Finset.union_subset hB_sub_Λ hD_sub_Λ
  have hDisj_BD : Disjoint B_lat D_lat := by
    rw [Finset.disjoint_left]
    intro x hxB hxD
    exact (Finset.mem_sdiff.mp hxD).2 (hB_sub_U hxB)
  have hβ_nn : 0 ≤ β := by
    have hz_in : z ∈ closedCube z (20 * R) :=
      AppA1Local261GProof.mem_closedCube_of_supDist_le (by simp [supDist, supNorm])
    have hz1_in : z + Pi.single 0 1 ∈ closedCube z (20 * R) := by
      refine AppA1Local261GProof.mem_closedCube_of_supDist_le ?_
      unfold supDist supNorm
      refine Finset.sup_le fun i _ => ?_
      by_cases hi : i = 0
      · subst hi; simp [Pi.single_eq_same]; omega
      · simp [Pi.single_eq_of_ne hi]
    have hadj : Adjacent z (z + Pi.single 0 1) := by
      unfold Adjacent; rw [Fin.sum_univ_three]; simp [Pi.single_eq_same, Pi.single_eq_of_ne]
    let vz := (ι z).get (hHom.emb_some z hz_in)
    let vz1 := (ι (z + Pi.single 0 1)).get (hHom.emb_some _ hz1_in)
    have hιz : ι z = some vz := (Option.some_get _).symm
    have hιz1 : ι (z + Pi.single 0 1) = some vz1 := (Option.some_get _).symm
    have hzz : supDist z z = 0 := by
      unfold supDist supNorm
      simp only [sub_self, Pi.zero_apply, Int.natAbs_zero, Finset.sup_const]
      rfl
    have hF := hHom.interior_bonds z (by rw [hzz]; omega) vz hιz vz1
    have hex : ∃ y ∈ closedCube z (20 * R), ι y = some vz1 ∧ Adjacent z y :=
      ⟨z + Pi.single 0 1, hz1_in, hιz1, hadj⟩
    rw [if_pos hex] at hF
    rw [← hF]
    exact F.nonneg vz vz1
  have hIsCoup : IsCoupling 0 β J_lat := by
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      dsimp [J_lat]
      have hadj : Adjacent x y ↔ Adjacent y x := by simp only [Adjacent, abs_sub_comm]
      by_cases hcond : Adjacent x y ∧ x ∈ Λ ∧ y ∈ Λ
      · have hcond' : Adjacent y x ∧ y ∈ Λ ∧ x ∈ Λ := ⟨hadj.mp hcond.1, hcond.2.2, hcond.2.1⟩
        rw [if_pos hcond, if_pos hcond']
        cases hx : ι x <;> cases hy : ι y <;> simp [J.symm]
      · have hcond' : ¬ (Adjacent y x ∧ y ∈ Λ ∧ x ∈ Λ) := fun h => hcond ⟨hadj.mpr h.1, h.2.2, h.2.1⟩
        rw [if_neg hcond, if_neg hcond']
    · intro x y hnot
      dsimp [J_lat]; rw [if_neg (fun h => hnot h.1)]
    · intro x y hadj
      dsimp [J_lat]
      by_cases hmem : x ∈ Λ ∧ y ∈ Λ
      · rw [if_pos ⟨hadj, hmem⟩]
        have hx_some := hHom.emb_some x (hΛ_sub hmem.1)
        have hy_some := hHom.emb_some y (hΛ_sub hmem.2)
        cases hιx : ι x with
        | none => simp [hιx] at hx_some
        | some vx =>
          cases hιy : ι y with
          | none => simp [hιy] at hy_some
          | some vy =>
            refine ⟨J.nonneg vx vy, (hJF vx vy).trans ?_⟩
            have hx_lt : supDist x z < 20 * R := by
              have hx' : supDist x z ≤ 16 * R := by
                have h := hmem.1
                simp only [Λ, closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at h
                unfold supDist supNorm
                refine Finset.sup_le fun i _ => ?_
                have := h i; simp only [Pi.sub_apply]; omega
              omega
            rw [hHom.interior_bonds x hx_lt vx hιx vy]
            rw [if_pos ⟨y, hΛ_sub hmem.2, hιy, hadj⟩]
      · rw [if_neg (fun h => hmem h.2)]
        exact ⟨le_rfl, hβ_nn⟩
  refine ⟨hIsCoup, ?_⟩
  intro α η τ
  let E_in : (V → Bool) → Prop := innerCubeEvent ι B_lat α
  -- Build bijection `embU : U ≃ {v : V // p_int v}`.
  let toV : U → {v : V // p_int v} := fun x =>
    let hs := hHom.emb_some x.1 (hΛ_sub (hU_sub_Λ x.2))
    ⟨(ι x.1).get hs, ⟨x.1, x.2, (Option.some_get hs).symm⟩⟩
  have htoV_some : ∀ x : U, ι x.1 = some (toV x).1 := fun x =>
    (Option.some_get (hHom.emb_some x.1 (hΛ_sub (hU_sub_Λ x.2)))).symm
  have hbij : Function.Bijective toV := by
    refine ⟨?_, ?_⟩
    · intro x₁ x₂ heq
      have hval : (toV x₁).1 = (toV x₂).1 := congrArg Subtype.val heq
      have hι : ι x₁.1 = ι x₂.1 := by rw [htoV_some x₁, htoV_some x₂, hval]
      exact Subtype.ext (hHom.emb_inj x₁.1 (hΛ_sub (hU_sub_Λ x₁.2)) x₂.1 (hΛ_sub (hU_sub_Λ x₂.2)) hι)
    · rintro ⟨v, x, hxU, hιx⟩
      refine ⟨⟨x, hxU⟩, Subtype.ext ?_⟩
      have h1 := htoV_some ⟨x, hxU⟩
      rw [hιx] at h1
      exact Option.some.inj h1.symm
  let embU : U ≃ {v : V // p_int v} := Equiv.ofBijective toV hbij
  have hemb_some : ∀ x : U, ι x.1 = some (embU x).1 := htoV_some
  -- Key property: every neighbor of `x ∈ U` in `J` lies in `Λ`.
  have hJ_eq_U : ∀ x y : U, J_lat x.1 y.1 = J.J (embU x).1 (embU y).1 := by
    intro x y
    dsimp [J_lat]
    by_cases hadj : Adjacent x.1 y.1
    · rw [if_pos ⟨hadj, hU_sub_Λ x.2, hU_sub_Λ y.2⟩, hemb_some x, hemb_some y]
    · rw [if_neg (fun h => hadj h.1)]
      have hx_lt : supDist x.1 z < 20 * R := lt_trans ((mem_openCube_iff_supDist_lt z x.1 (16 * R)).mp x.2) (by omega)
      have hF0 : F.J (embU x).1 (embU y).1 = 0 := by
        rw [hHom.interior_bonds x.1 hx_lt (embU x).1 (hemb_some x) (embU y).1]
        refine if_neg ?_
        rintro ⟨y', hy', hιy', hadj'⟩
        have hy_eq : y' = y.1 := hHom.emb_inj y' hy' y.1 (hΛ_sub (hU_sub_Λ y.2)) (hιy'.trans (hemb_some y).symm)
        rw [hy_eq] at hadj'
        exact hadj hadj'
      exact (le_antisymm ((hJF _ _).trans hF0.le) (J.nonneg _ _)).symm
  -- Rewrite the RHS ratio using `assignmentMass_couplingLaw_eq_local` and `sum_weight_split` on `Λ`.
  rw [(assignmentMass_couplingLaw_eq_local J_lat Λ (B_lat ∪ D_lat) τ hBD_sub_Λ).1,
    (assignmentMass_couplingLaw_eq_local J_lat Λ D_lat τ hD_sub_Λ).1]
  unfold gibbsMean
  have hZΛ := partitionFn_pos (fun u v : Λ => J_lat u.1 v.1) (fun _ => 0)
  rw [div_div_div_cancel_right₀ hZΛ.ne']
  -- Split `Λ` into `p_U (u : Λ) := u.1 ∈ U` and `¬ p_U` (`u.1 ∈ D_lat`).
  let p_U : Λ → Prop := fun u => u.1 ∈ U
  have hJΛ_symm : ∀ u v : Λ, J_lat u.1 v.1 = J_lat v.1 u.1 := fun u v => hIsCoup.symm u.1 v.1
  let τ_out : {u : Λ // ¬ p_U u} → Bool := fun u => τ u.1.1
  let F_B : ({u : Λ // p_U u} → Bool) → ℝ := fun ξ =>
    if ∀ x : B_lat, ξ ⟨⟨x.1, hB_sub_Λ x.2⟩, hB_sub_U x.2⟩ = α x.1 then 1 else 0
  let G_D : ({u : Λ // ¬ p_U u} → Bool) → ℝ := fun ξ_out =>
    if ξ_out = τ_out then 1 else 0
  have hnum_eq :
      (∑ σ : Λ → Bool, weight (fun u v : Λ => J_lat u.1 v.1) (fun _ => 0) σ *
        (if ∀ x ∈ B_lat ∪ D_lat, extend Λ σ x = τ x then (1 : ℝ) else 0)) =
      outerWeight p_U (fun u v : Λ => J_lat u.1 v.1) (fun _ => 0) τ_out *
        ∑ ξ : {u : Λ // p_U u} → Bool,
          weight (fun u v : {u : Λ // p_U u} => J_lat u.1.1 v.1.1)
            (inducedField p_U (fun u v : Λ => J_lat u.1 v.1) (fun _ => 0) τ_out) ξ * F_B ξ := by
    have hsplit := sum_weight_split p_U (fun u v : Λ => J_lat u.1 v.1) hJΛ_symm (fun _ => 0) F_B G_D
    have hfn : ∀ σ : Λ → Bool,
        (if ∀ x ∈ B_lat ∪ D_lat, extend Λ σ x = τ x then (1 : ℝ) else 0) =
        F_B (fun u => σ u.1) * G_D (fun u => σ u.1) := by
      intro σ
      dsimp [F_B, G_D]
      have hiff_B : (∀ x : B_lat, σ ⟨x.1, hB_sub_Λ x.2⟩ = α x.1) ↔
          (∀ x ∈ B_lat, extend Λ σ x = τ x) := by
        constructor
        · intro h x hx; simp [extend, hB_sub_Λ hx, τ, hx, h ⟨x, hx⟩]
        · intro h ⟨x, hx⟩; have h1 := h x hx; simpa [extend, hB_sub_Λ hx, τ, hx] using h1
      have hiff_D : ((fun u : {u : Λ // ¬ p_U u} => σ u.1) = τ_out) ↔
          (∀ x ∈ D_lat, extend Λ σ x = τ x) := by
        constructor
        · intro h x hx
          have hxΛ : x ∈ Λ := hD_sub_Λ hx
          have hxU : ¬ p_U ⟨x, hxΛ⟩ := (Finset.mem_sdiff.mp hx).2
          have h1 := congrFun h ⟨⟨x, hxΛ⟩, hxU⟩
          simpa [extend, hxΛ, τ_out] using h1
        · intro h
          funext ⟨⟨x, hxΛ⟩, hxU⟩
          have hxD : x ∈ D_lat := Finset.mem_sdiff.mpr ⟨hxΛ, hxU⟩
          have h1 := h x hxD
          simpa [extend, hxΛ, τ_out] using h1
      have hiff_BD : (∀ x ∈ B_lat ∪ D_lat, extend Λ σ x = τ x) ↔
          ((∀ x ∈ B_lat, extend Λ σ x = τ x) ∧ (∀ x ∈ D_lat, extend Λ σ x = τ x)) := by
        simp [Finset.mem_union, or_imp, forall_and]
      by_cases h1 : ∀ x : B_lat, σ ⟨x.1, hB_sub_Λ x.2⟩ = α x.1 <;>
        by_cases h2 : (fun u : {u : Λ // ¬ p_U u} => σ u.1) = τ_out
      · have h1' := hiff_B.mp h1; have h2' := hiff_D.mp h2
        have hbd : ∀ x ∈ B_lat ∪ D_lat, extend Λ σ x = τ x := hiff_BD.mpr ⟨h1', h2'⟩
        simp only [if_pos h1, if_pos h2, if_pos hbd, mul_one]
      · have hbd : ¬ ∀ x ∈ B_lat ∪ D_lat, extend Λ σ x = τ x := fun h => h2 (hiff_D.mpr (hiff_BD.mp h).2)
        simp only [if_pos h1, if_neg h2, if_neg hbd, mul_zero]
      · have hbd : ¬ ∀ x ∈ B_lat ∪ D_lat, extend Λ σ x = τ x := fun h => h1 (hiff_B.mpr (hiff_BD.mp h).1)
        simp only [if_neg h1, if_pos h2, if_neg hbd, zero_mul]
      · have hbd : ¬ ∀ x ∈ B_lat ∪ D_lat, extend Λ σ x = τ x := fun h => h1 (hiff_B.mpr (hiff_BD.mp h).1)
        simp only [if_neg h1, if_neg h2, if_neg hbd, zero_mul]
    simp_rw [hfn]
    rw [hsplit]
    rw [Finset.sum_eq_single τ_out (fun b _ hb => by simp [G_D, hb]) (fun h => absurd (Finset.mem_univ _) h)]
    simp [G_D]
  have hden_eq :
      (∑ σ : Λ → Bool, weight (fun u v : Λ => J_lat u.1 v.1) (fun _ => 0) σ *
        (if ∀ x ∈ D_lat, extend Λ σ x = τ x then (1 : ℝ) else 0)) =
      outerWeight p_U (fun u v : Λ => J_lat u.1 v.1) (fun _ => 0) τ_out *
        ∑ ξ : {u : Λ // p_U u} → Bool,
          weight (fun u v : {u : Λ // p_U u} => J_lat u.1.1 v.1.1)
            (inducedField p_U (fun u v : Λ => J_lat u.1 v.1) (fun _ => 0) τ_out) ξ := by
    have hsplit := sum_weight_split p_U (fun u v : Λ => J_lat u.1 v.1) hJΛ_symm (fun _ => 0) (fun _ => 1) G_D
    have hfn : ∀ σ : Λ → Bool,
        (if ∀ x ∈ D_lat, extend Λ σ x = τ x then (1 : ℝ) else 0) =
        1 * G_D (fun u => σ u.1) := by
      intro σ
      rw [one_mul]; dsimp [G_D]
      have hiff_D : ((fun u : {u : Λ // ¬ p_U u} => σ u.1) = τ_out) ↔
          (∀ x ∈ D_lat, extend Λ σ x = τ x) := by
        constructor
        · intro h x hx
          have hxΛ : x ∈ Λ := hD_sub_Λ hx
          have hxU : ¬ p_U ⟨x, hxΛ⟩ := (Finset.mem_sdiff.mp hx).2
          have h1 := congrFun h ⟨⟨x, hxΛ⟩, hxU⟩
          simpa [extend, hxΛ, τ_out] using h1
        · intro h
          funext ⟨⟨x, hxΛ⟩, hxU⟩
          have hxD : x ∈ D_lat := Finset.mem_sdiff.mpr ⟨hxΛ, hxU⟩
          have h1 := h x hxD
          simpa [extend, hxΛ, τ_out] using h1
      by_cases h2 : (fun u : {u : Λ // ¬ p_U u} => σ u.1) = τ_out
      · have h2' := hiff_D.mp h2; simp only [if_pos h2, if_pos h2']
      · have h2' : ¬ ∀ x ∈ D_lat, extend Λ σ x = τ x := fun h => h2 (hiff_D.mpr h)
        simp only [if_neg h2, if_neg h2']
    simp_rw [hfn]
    rw [hsplit]
    rw [Finset.sum_eq_single τ_out (fun b _ hb => by simp [G_D, hb]) (fun h => absurd (Finset.mem_univ _) h)]
    simp [G_D]
  have hOW_pos : 0 < outerWeight p_U (fun u v : Λ => J_lat u.1 v.1) (fun _ => 0) τ_out := Real.exp_pos _
  rw [hnum_eq, hden_eq, mul_div_mul_left _ _ hOW_pos.ne']
  -- Now transport `{u : Λ // p_U u} ≃ U ≃ {v : V // p_int v}`.
  let eUL : {u : Λ // p_U u} ≃ U :=
    { toFun := fun u => ⟨u.1.1, u.2⟩
      invFun := fun x => ⟨⟨x.1, hU_sub_Λ x.2⟩, x.2⟩
      left_inv := fun u => by ext; rfl
      right_inv := fun x => by ext; rfl }
  let eUV : {u : Λ // p_U u} ≃ {v : V // p_int v} := eUL.trans embU
  let eCfg : ({v : V // p_int v} → Bool) ≃ ({u : Λ // p_U u} → Bool) :=
    Equiv.arrowCongr eUV.symm (Equiv.refl Bool)
  -- Check induced field equality under `eUV`.
  have hfield_eq : ∀ u : {u : Λ // p_U u},
      inducedField p_int J.J (fun _ => 0) η (eUV u) =
      inducedField p_U (fun a b : Λ => J_lat a.1 b.1) (fun _ => 0) τ_out u := by
    intro u
    unfold inducedField
    simp only [zero_add]
    let x : U := eUL u
    have hxU : x.1 ∈ U := x.2
    have hιx : ι x.1 = some (eUV u).1 := hemb_some x
    have hx_lt : supDist x.1 z < 20 * R :=
      lt_trans ((mem_openCube_iff_supDist_lt z x.1 (16 * R)).mp hxU) (by omega)
    -- Restrict LHS sum over `w : {v // ¬ p_int v}` to those `w` with `∃ y ∈ D_lat, ι y = some w.1`.
    let S_V : Finset {v : V // ¬ p_int v} := Finset.univ.filter fun w => ∃ y ∈ D_lat, ι y = some w.1
    have hLHS_sub :
        (∑ w : {v : V // ¬ p_int v}, J.J (eUV u).1 w.1 * spin (η w)) =
        ∑ w ∈ S_V, J.J (eUV u).1 w.1 * spin (η w) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun w _ hw => ?_
      have hno : ¬ ∃ y ∈ D_lat, ι y = some w.1 := by simpa [S_V] using hw
      have hF0 : F.J (eUV u).1 w.1 = 0 := by
        rw [hHom.interior_bonds x.1 hx_lt (eUV u).1 hιx w.1]
        refine if_neg ?_
        rintro ⟨y, _, hιy, hadj⟩
        have hyΛ : y ∈ Λ := mem_closedCube_of_adjacent_openCube hxU hadj
        have hy_notU : y ∉ U := fun hyU => w.2 ⟨y, hyU, hιy⟩
        exact hno ⟨y, Finset.mem_sdiff.mpr ⟨hyΛ, hy_notU⟩, hιy⟩
      have hJ0 : J.J (eUV u).1 w.1 = 0 := le_antisymm ((hJF _ _).trans hF0.le) (J.nonneg _ _)
      rw [hJ0, zero_mul]
    rw [hLHS_sub]
    -- Bijection between `{w : Λ // ¬ p_U w}` and `S_V` via `ι`.
    refine (Finset.sum_bij (fun (w : {w : Λ // ¬ p_U w}) _ =>
        let hs := hHom.emb_some w.1.1 (hΛ_sub w.1.2)
        have hnp : ¬ p_int ((ι w.1.1).get hs) := by
          rintro ⟨y, hyU, hιy⟩
          have heq := hHom.emb_inj y (hΛ_sub (hU_sub_Λ hyU)) w.1.1 (hΛ_sub w.1.2)
            (hιy.trans (Option.some_get hs))
          exact w.2 (show w.1.1 ∈ U from heq ▸ hyU)
        (⟨(ι w.1.1).get hs, hnp⟩ : {v : V // ¬ p_int v})) ?_ ?_ ?_ ?_).symm
    · intro w _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.1.1, Finset.mem_sdiff.mpr ⟨w.1.2, w.2⟩,
        (Option.some_get _).symm⟩
    · intro w₁ _ w₂ _ heq
      have hval : (ι w₁.1.1).get (hHom.emb_some w₁.1.1 (hΛ_sub w₁.1.2)) =
          (ι w₂.1.1).get (hHom.emb_some w₂.1.1 (hΛ_sub w₂.1.2)) := congrArg Subtype.val heq
      have hι : ι w₁.1.1 = ι w₂.1.1 := by
        rw [← Option.some_get (hHom.emb_some w₁.1.1 (hΛ_sub w₁.1.2)),
          ← Option.some_get (hHom.emb_some w₂.1.1 (hΛ_sub w₂.1.2)), hval]
      exact Subtype.ext (Subtype.ext (hHom.emb_inj w₁.1.1 (hΛ_sub w₁.1.2) w₂.1.1 (hΛ_sub w₂.1.2) hι))
    · intro w hw
      obtain ⟨y, hyD, hιy⟩ := (Finset.mem_filter.mp hw).2
      have hyΛ : y ∈ Λ := (Finset.mem_sdiff.mp hyD).1
      have hyU : ¬ p_U ⟨y, hyΛ⟩ := (Finset.mem_sdiff.mp hyD).2
      refine ⟨⟨⟨y, hyΛ⟩, hyU⟩, Finset.mem_univ _, Subtype.ext ?_⟩
      have h1 : some ((ι y).get (hHom.emb_some y (hΛ_sub hyΛ))) = some w.1 :=
        (Option.some_get _).trans hιy
      exact Option.some.inj h1
    · intro w _
      set vw : {v : V // ¬ p_int v} :=
        ⟨(ι w.1.1).get (hHom.emb_some w.1.1 (hΛ_sub w.1.2)), _⟩
      have hιw : ι w.1.1 = some vw.1 := (Option.some_get _).symm
      have hJw : J_lat u.1.1 w.1.1 = J.J (eUV u).1 vw.1 := by
        dsimp [J_lat]
        have hιu : ι u.1.1 = some (eUV u).1 := hιx
        by_cases hadj : Adjacent u.1.1 w.1.1
        · rw [if_pos ⟨hadj, u.1.2, w.1.2⟩, hιu, hιw]
        · rw [if_neg (fun h => hadj h.1)]
          have hF0 : F.J (eUV u).1 vw.1 = 0 := by
            rw [hHom.interior_bonds x.1 hx_lt (eUV u).1 hιx vw.1]
            refine if_neg ?_
            rintro ⟨y', hy', hιy', hadj'⟩
            have hy_eq := hHom.emb_inj y' hy' w.1.1 (hΛ_sub w.1.2) (hιy'.trans hιw.symm)
            rw [hy_eq] at hadj'
            exact hadj hadj'
          exact (le_antisymm ((hJF _ _).trans hF0.le) (J.nonneg _ _)).symm
      have hτw : τ_out w = η vw := by
        have hw_notB : w.1.1 ∉ B_lat := fun hwB => w.2 (hB_sub_U hwB)
        dsimp [τ_out, τ, AppA1Local261GProof.extSiteConfig, AppA1Local261GProof.pullConfig]
        rw [if_neg hw_notB, hιw]
        simp [vw.2]
      rw [hJw, hτw]
  -- Compare indicator `E_in` under `eUV`.
  have hFB_eq : ∀ ξ : {v : V // p_int v} → Bool,
      (if E_in ((Equiv.piEquivPiSubtypeProd p_int (fun _ => Bool)).symm (ξ, η)) then (1 : ℝ) else 0) =
      F_B (fun a => ξ (eUV a)) := by
    intro ξ
    dsimp [E_in, innerCubeEvent, F_B]
    have hiff : (∀ x ∈ B_lat, ∀ v : V, ι x = some v →
          (Equiv.piEquivPiSubtypeProd p_int (fun _ => Bool)).symm (ξ, η) v = α x) ↔
        (∀ x : B_lat, ξ (eUV ⟨⟨x.1, hB_sub_Λ x.2⟩, hB_sub_U x.2⟩) = α x.1) := by
      constructor
      · intro h ⟨x, hx⟩
        have h1 : eUV ⟨⟨x, hB_sub_Λ hx⟩, hB_sub_U hx⟩ = embU ⟨x, hB_sub_U hx⟩ := rfl
        rw [h1]
        have h2 := h x hx (embU ⟨x, hB_sub_U hx⟩).1 (hemb_some ⟨x, hB_sub_U hx⟩)
        simpa [Equiv.piEquivPiSubtypeProd, (embU ⟨x, hB_sub_U hx⟩).2] using h2
      · intro h x hx v hιx
        have hv_eq : (⟨v, ⟨x, hB_sub_U hx, hιx⟩⟩ : {v : V // p_int v}) = embU ⟨x, hB_sub_U hx⟩ := by
          apply Subtype.ext
          have h1 := hemb_some ⟨x, hB_sub_U hx⟩
          rw [hιx] at h1
          exact Option.some.inj h1
        have h2 := h ⟨x, hx⟩
        have h3 : eUV ⟨⟨x, hB_sub_Λ hx⟩, hB_sub_U hx⟩ = embU ⟨x, hB_sub_U hx⟩ := rfl
        rw [h3] at h2
        have hpv : p_int v := ⟨x, hB_sub_U hx, hιx⟩
        have hjoin : (Equiv.piEquivPiSubtypeProd p_int (fun _ => Bool)).symm (ξ, η) v = ξ ⟨v, hpv⟩ := by
          simp [Equiv.piEquivPiSubtypeProd, hpv]
        rw [hjoin, hv_eq]
        exact h2
    simp only [hiff]
  unfold AppA1Local261GProof.condMeanOn gibbsMean
  exact gibbsMean_iso_field eUV
    (fun a b : {u : Λ // p_U u} => J_lat a.1.1 b.1.1)
    (fun a b : {v : V // p_int v} => J.J a.1 b.1)
    (inducedField p_U (fun a b : Λ => J_lat a.1 b.1) (fun _ => 0) τ_out)
    (inducedField p_int J.J (fun _ => 0) η)
    F_B
    (fun ξ => if E_in ((Equiv.piEquivPiSubtypeProd p_int (fun _ => Bool)).symm (ξ, η)) then 1 else 0)
    (fun a b => (hJ_eq_U (eUL a) (eUL b)).symm)
    hfield_eq
    hFB_eq

/-! ### 2. Concrete `(J3)` Factorization on Subgraphs `J ≤ F` -/

private lemma exp_factor_combine {c P₀ A B C : ℝ} (hB : 0 ≤ B)
    (h1_lo : Real.exp (-c) * P₀ ≤ A) (h1_hi : A ≤ Real.exp c * P₀)
    (h2_lo : Real.exp (-c) * P₀ * B ≤ C) (h2_hi : C ≤ Real.exp c * P₀ * B) :
    Real.exp (-(2 * c)) * A * B ≤ C ∧ C ≤ Real.exp (2 * c) * A * B := by
  constructor
  · have hstep1 : Real.exp (-(2 * c)) * A ≤ Real.exp (-(2 * c)) * (Real.exp c * P₀) :=
      mul_le_mul_of_nonneg_left h1_hi (Real.exp_pos _).le
    have hstep2 := mul_le_mul_of_nonneg_right hstep1 hB
    have hex : Real.exp (-(2 * c)) * Real.exp c = Real.exp (-c) := by
      rw [← Real.exp_add]; congr 1; ring
    have heq : Real.exp (-(2 * c)) * (Real.exp c * P₀) * B = Real.exp (-c) * P₀ * B := by
      rw [← mul_assoc, hex]
    linarith
  · have hstep1 : Real.exp (2 * c) * (Real.exp (-c) * P₀) ≤ Real.exp (2 * c) * A :=
      mul_le_mul_of_nonneg_left h1_lo (Real.exp_pos _).le
    have hstep2 := mul_le_mul_of_nonneg_right hstep1 hB
    have hex : Real.exp (2 * c) * Real.exp (-c) = Real.exp c := by
      rw [← Real.exp_add]; congr 1; ring
    have heq : Real.exp (2 * c) * (Real.exp (-c) * P₀) * B = Real.exp c * P₀ * B := by
      rw [← mul_assoc, hex]
    linarith

private lemma ite_dec_eq {p : Prop} {d1 d2 : Decidable p} {α : Type*} (a b : α) :
    @ite α p d1 a b = @ite α p d2 a b := by
  cases d1 <;> cases d2 <;> simp_all

set_option maxHeartbeats 800000 in
/-- **Concrete `(J3)` Factorization on Subgraphs `J ≤ F`:**
From `LocalOrderedInputs.exists_sep_bound`, there exist `cstar > 0` and `C_sep > 0` such that
eventually for `β ↓ β_c`, for every `F` homogeneous in `Q_{20 R}(z)` (`1 ≤ R`, `20 R ≤ cstar N`),
every subgraph `J ≤ F`, every inner assignment `α` on `Q_{8 R}(z)`, and every exterior event
`E_out` depending only on vertices outside `openCube z (16 * R)`:
`exp(-2 C_sep) P_J(E_in α) P_J(E_out) ≤ P_J(E_in α ∧ E_out) ≤ exp(2 C_sep) P_J(E_in α) P_J(E_out)`. -/
theorem a6_subgraph_factorization {δ : ℝ} (hloc : LocalOrderedInputs δ) :
    ∃ cstar C_sep : ℝ, 0 < cstar ∧ 0 < C_sep ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        let N := firstExcessScale β δ
        ∀ {V : Type} [Fintype V] [DecidableEq V] (F J : FiniteGraph V) (ι : Site → Option V)
          (z : Site) (R : ℕ),
          1 ≤ R → ((20 * R : ℕ) : ℝ) ≤ cstar * (N : ℝ) →
          IsHomogeneousInCube F ι β z (20 * R) → J.IsSubgraph F →
          let p_int : V → Prop := fun v => ∃ x ∈ openCube z (16 * R), ι x = some v
          ∀ (α : Site → Bool) (E_out : (V → Bool) → Prop),
            (∀ σ₁ σ₂ : V → Bool, (∀ v, ¬ p_int v → σ₁ v = σ₂ v) → (E_out σ₁ ↔ E_out σ₂)) →
            Real.exp (-(2 * C_sep)) *
                J.expect (fun σ => if innerCubeEvent ι (closedCube z (8 * R)) α σ then 1 else 0) *
                J.expect (fun σ => if E_out σ then 1 else 0) ≤
              J.expect (fun σ => if innerCubeEvent ι (closedCube z (8 * R)) α σ ∧ E_out σ then 1 else 0) ∧
            J.expect (fun σ => if innerCubeEvent ι (closedCube z (8 * R)) α σ ∧ E_out σ then 1 else 0) ≤
              Real.exp (2 * C_sep) *
                J.expect (fun σ => if innerCubeEvent ι (closedCube z (8 * R)) α σ then 1 else 0) *
                J.expect (fun σ => if E_out σ then 1 else 0) := by
  classical
  obtain ⟨cstar_sep, hcstar_sep, hsep_all⟩ := hloc.exists_sep_bound
  obtain ⟨C_sep, hC_sep, hsep_ev⟩ := hsep_all 1 2 zero_lt_one two_pos
  refine ⟨cstar_sep, C_sep, hcstar_sep, hC_sep, ?_⟩
  filter_upwards [hsep_ev] with β hsepβ
  intro N V _ _ F J ι z R hR h20R hHom hJF p_int α E_out hEout_dep
  let E_in : (V → Bool) → Prop := innerCubeEvent ι (closedCube z (8 * R)) α
  let Λ := closedCube z (16 * R)
  let U := openCube z (16 * R)
  let D_lat := Λ \ U
  let B_lat := closedCube z (8 * R)
  let J_lat : Site → Site → ℝ := fun x y =>
    if Adjacent x y ∧ x ∈ Λ ∧ y ∈ Λ then
      match ι x, ι y with
      | some u, some v => J.J u v
      | _, _ => 0
    else 0
  obtain ⟨hIsCoup, hmarkov⟩ := subgraph_condMeanOn_eq_assignmentMass_ratio F J ι β z R hR hJF hHom
  have hB_sub_U : B_lat ⊆ U := fun x hx => by
    rw [mem_openCube_iff_supDist_lt]
    have hle : supDist x z ≤ 8 * R := by
      simp only [B_lat, closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hx
      unfold supDist supNorm; refine Finset.sup_le fun i _ => ?_
      have := hx i; simp only [Pi.sub_apply]; omega
    omega
  have hU_sub_Λ : U ⊆ Λ := fun x hx =>
    AppA1Local261GProof.mem_closedCube_of_supDist_le (((mem_openCube_iff_supDist_lt z x (16 * R)).mp hx).le)
  have hB_sub_Λ : B_lat ⊆ Λ := hB_sub_U.trans hU_sub_Λ
  have hD_sub_Λ : D_lat ⊆ Λ := Finset.sdiff_subset
  have hDisj : Disjoint B_lat D_lat := by
    rw [Finset.disjoint_left]; intro x hxB hxD; exact (Finset.mem_sdiff.mp hxD).2 (hB_sub_U hxB)
  have hL_le : ((8 * R : ℕ) : ℝ) ≤ cstar_sep * (N : ℝ) :=
    (Nat.cast_le.mpr (by omega : 8 * R ≤ 20 * R)).trans h20R
  have hdiam_B : ∀ b₁ ∈ B_lat, ∀ b₂ ∈ B_lat, (supDist b₁ b₂ : ℝ) ≤ 2 * ((8 * R : ℕ) : ℝ) := by
    intro b₁ hb₁ b₂ hb₂
    have h1 : supDist b₁ b₂ ≤ 16 * R := by
      simp only [B_lat, closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hb₁ hb₂
      unfold supDist supNorm; refine Finset.sup_le fun i _ => ?_
      have := hb₁ i; have := hb₂ i; simp only [Pi.sub_apply]; omega
    have : (supDist b₁ b₂ : ℝ) ≤ ((16 * R : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at this ⊢; linarith
  have hdist_BD : ∀ b ∈ B_lat, ∀ d ∈ D_lat, 1 * ((8 * R : ℕ) : ℝ) ≤ (supDist b d : ℝ) := by
    intro b hb d hd
    have hd_ge : 16 * R ≤ supDist d z := by
      have hd_notU := (Finset.mem_sdiff.mp hd).2
      rw [mem_openCube_iff_supDist_lt] at hd_notU; omega
    have hb_le : supDist b z ≤ 8 * R := by
      simp only [B_lat, closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hb
      unfold supDist supNorm; refine Finset.sup_le fun i _ => ?_
      have := hb i; simp only [Pi.sub_apply]; omega
    have htri : supDist d z ≤ supDist b d + supDist b z := by
      unfold supDist supNorm; refine Finset.sup_le fun i _ => ?_
      have h1 : ((b - d) i).natAbs ≤ supDist b d :=
        Finset.le_sup (f := fun j : Fin 3 => ((b - d) j).natAbs) (Finset.mem_univ i)
      have h2 : ((b - z) i).natAbs ≤ supDist b z :=
        Finset.le_sup (f := fun j : Fin 3 => ((b - z) j).natAbs) (Finset.mem_univ i)
      have h3 : (d - z) i = (b - z) i + (-(b - d) i) := by simp
      have hneg : (-(b - d) i).natAbs = ((b - d) i).natAbs := Int.natAbs_neg _
      rw [h3]
      calc ((b - z) i + -(b - d) i).natAbs
          ≤ ((b - z) i).natAbs + (-(b - d) i).natAbs := Int.natAbs_add_le _ _
        _ = ((b - z) i).natAbs + ((b - d) i).natAbs := by rw [hneg]
        _ ≤ supDist b z + supDist b d := Nat.add_le_add h2 h1
        _ = supDist b d + supDist b z := Nat.add_comm _ _
    have hge : 8 * R ≤ supDist b d := by omega
    have : ((8 * R : ℕ) : ℝ) ≤ (supDist b d : ℝ) := by exact_mod_cast hge
    linarith
  let P₀ : ℝ := assignmentMass (couplingLaw J_lat Λ 0 : Measure (Site → Bool)) B_lat α
  have hP₀_pos : 0 < P₀ := (assignmentMass_couplingLaw_eq_local J_lat Λ B_lat α hB_sub_Λ).2
  have hcond : ∀ η : {v : V // ¬ p_int v} → Bool,
      Real.exp (-C_sep) * P₀ ≤
        AppA1Local261GProof.condMeanOn J p_int (fun σ => if E_in σ then 1 else 0) η ∧
      AppA1Local261GProof.condMeanOn J p_int (fun σ => if E_in σ then 1 else 0) η ≤
        Real.exp C_sep * P₀ := by
    intro η
    rw [hmarkov α η]
    let τ : Site → Bool := fun x => if x ∈ B_lat then α x else AppA1Local261GProof.extSiteConfig ι p_int η x
    have hlog := hsepβ J_lat hIsCoup Λ B_lat D_lat 0 τ hB_sub_Λ hD_sub_Λ hDisj (8 * R) (by omega)
      hL_le hdiam_B hdist_BD
    have hPB_eq : assignmentMass (couplingLaw J_lat Λ 0 : Measure (Site → Bool)) B_lat τ = P₀ := by
      unfold P₀ assignmentMass
      congr 1; ext σ; simp only [Set.mem_setOf_eq]
      exact forall_congr' fun x => imp_congr_right fun hx => by simp [τ, hx]
    have hPD_pos : 0 < assignmentMass (couplingLaw J_lat Λ 0 : Measure (Site → Bool)) D_lat τ :=
      (assignmentMass_couplingLaw_eq_local J_lat Λ D_lat τ hD_sub_Λ).2
    have hPBD_pos : 0 < assignmentMass (couplingLaw J_lat Λ 0 : Measure (Site → Bool)) (B_lat ∪ D_lat) τ :=
      (assignmentMass_couplingLaw_eq_local J_lat Λ (B_lat ∪ D_lat) τ (Finset.union_subset hB_sub_Λ hD_sub_Λ)).2
    unfold logOdds at hlog
    rw [hPB_eq, abs_le] at hlog
    have hrat_pos : 0 < assignmentMass (couplingLaw J_lat Λ 0 : Measure (Site → Bool)) (B_lat ∪ D_lat) τ /
        (P₀ * assignmentMass (couplingLaw J_lat Λ 0 : Measure (Site → Bool)) D_lat τ) :=
      div_pos hPBD_pos (mul_pos hP₀_pos hPD_pos)
    have hlo : Real.exp (-C_sep) ≤
        assignmentMass (couplingLaw J_lat Λ 0 : Measure (Site → Bool)) (B_lat ∪ D_lat) τ /
          (P₀ * assignmentMass (couplingLaw J_lat Λ 0 : Measure (Site → Bool)) D_lat τ) := by
      have h1 := Real.exp_le_exp.mpr hlog.1
      rwa [Real.exp_log hrat_pos] at h1
    have hhi' : assignmentMass (couplingLaw J_lat Λ 0 : Measure (Site → Bool)) (B_lat ∪ D_lat) τ /
        (P₀ * assignmentMass (couplingLaw J_lat Λ 0 : Measure (Site → Bool)) D_lat τ) ≤ Real.exp C_sep :=
      (Real.log_le_iff_le_exp hrat_pos).mp hlog.2
    constructor
    · rw [le_div_iff₀ (mul_pos hP₀_pos hPD_pos)] at hlo
      change Real.exp (-C_sep) * P₀ ≤
        assignmentMass (couplingLaw J_lat Λ 0 : Measure (Site → Bool)) (B_lat ∪ D_lat) τ /
          assignmentMass (couplingLaw J_lat Λ 0 : Measure (Site → Bool)) D_lat τ
      rw [le_div_iff₀ hPD_pos]; linarith
    · rw [div_le_iff₀ (mul_pos hP₀_pos hPD_pos)] at hhi'
      change assignmentMass (couplingLaw J_lat Λ 0 : Measure (Site → Bool)) (B_lat ∪ D_lat) τ /
          assignmentMass (couplingLaw J_lat Λ 0 : Measure (Site → Bool)) D_lat τ ≤ Real.exp C_sep * P₀
      rw [div_le_iff₀ hPD_pos]; linarith
  have hEin_dep : ∀ σ₁ σ₂ : V → Bool, (∀ v, p_int v → σ₁ v = σ₂ v) → (E_in σ₁ ↔ E_in σ₂) := by
    intro σ₁ σ₂ hEq
    refine forall_congr' fun x => imp_congr_right fun hx => forall_congr' fun v => imp_congr_right fun hιx => ?_
    rw [hEq v ⟨x, hB_sub_U hx, hιx⟩]
  obtain ⟨⟨h1_lo, h1_hi⟩, ⟨h2_lo, h2_hi⟩, _⟩ :=
    j3_markov_shell_decoupling J p_int E_in E_out hEin_dep hEout_dep hP₀_pos hC_sep.le hcond
  have hPout_nn : 0 ≤ J.expect (fun σ => if E_out σ then 1 else 0) := by
    unfold FiniteGraph.expect gibbsMean
    exact div_nonneg (Finset.sum_nonneg fun σ _ =>
      mul_nonneg (weight_pos _ _ σ).le (by dsimp only; split_ifs <;> positivity))
      (partitionFn_pos _ _).le
  exact exp_factor_combine hPout_nn h1_lo h1_hi h2_lo h2_hi

/-! ### 3. Discharge of Clause 2 and Clause 3 of `lowtemp_A_5_ordered_5_2_two_copy_loss` -/

private lemma expect_single_spin_eq_half {V : Type*} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (g : V) (b : Bool) :
    J.expect (fun σ => if σ g = b then 1 else 0) = 1 / 2 := by
  have hflip : Function.Involutive (fun (σ : V → Bool) v => !σ v) := fun σ => by funext v; simp
  have hEq : J.expect (fun σ => if σ g = b then 1 else 0) =
      J.expect (fun σ => if σ g = !b then 1 else 0) := by
    unfold FiniteGraph.expect gibbsMean
    congr 1
    rw [← Equiv.sum_comp hflip.toPerm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hw : weight J.J (fun _ => 0) (fun v => !σ v) = weight J.J (fun _ => 0) σ := by
      have h1 := weight_flip J.J (fun _ => (0 : ℝ)) σ
      have h0 : (fun _ : V => -(0 : ℝ)) = fun _ => 0 := by funext _; norm_num
      rwa [h0] at h1
    have hb : ((!σ g) = b) ↔ (σ g = !b) := by cases σ g <;> cases b <;> decide
    simp only [Function.Involutive.coe_toPerm, hw, hb]
  have hsum : J.expect (fun σ => if σ g = b then 1 else 0) +
      J.expect (fun σ => if σ g = !b then 1 else 0) = 1 := by
    unfold FiniteGraph.expect gibbsMean
    rw [← add_div, ← Finset.sum_add_distrib]
    have h1 : ∀ σ : V → Bool,
        weight J.J (fun _ => 0) σ * (if σ g = b then (1 : ℝ) else 0) +
        weight J.J (fun _ => 0) σ * (if σ g = !b then (1 : ℝ) else 0) =
        weight J.J (fun _ => 0) σ := fun σ => by
      cases σ g <;> cases b <;> simp
    simp_rw [h1]
    exact div_self (partitionFn_pos J.J (fun _ => 0)).ne'
  linarith

private lemma expect_pair_signs_eq {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (s g : V) (b c : Bool) :
    F.expect (fun σ => if σ s = b ∧ σ g = c then 1 else 0) =
      (if (b == c) = true then signMatchProb F s g else 1 - signMatchProb F s g) / 2 := by
  have hflip : Function.Involutive (fun (σ : V → Bool) v => !σ v) := fun σ => by funext v; simp
  have hEq : F.expect (fun σ => if σ s = b ∧ σ g = c then 1 else 0) =
      F.expect (fun σ => if σ s = !b ∧ σ g = !c then 1 else 0) := by
    unfold FiniteGraph.expect gibbsMean
    congr 1
    rw [← Equiv.sum_comp hflip.toPerm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hw : weight F.J (fun _ => 0) (fun v => !σ v) = weight F.J (fun _ => 0) σ := by
      have h1 := weight_flip F.J (fun _ => (0 : ℝ)) σ
      have h0 : (fun _ : V => -(0 : ℝ)) = fun _ => 0 := by funext _; norm_num
      rwa [h0] at h1
    have hbc : ((!σ s) = b ∧ (!σ g) = c) ↔ (σ s = !b ∧ σ g = !c) := by
      cases σ s <;> cases σ g <;> cases b <;> cases c <;> decide
    simp only [Function.Involutive.coe_toPerm, hw, hbc]
  have hsum : F.expect (fun σ => if σ s = b ∧ σ g = c then 1 else 0) +
      F.expect (fun σ => if σ s = !b ∧ σ g = !c then 1 else 0) =
      if (b == c) = true then signMatchProb F s g else 1 - signMatchProb F s g := by
    have h1 : F.expect (fun σ => if σ s = b ∧ σ g = c then 1 else 0) +
        F.expect (fun σ => if σ s = !b ∧ σ g = !c then 1 else 0) =
        F.expect (fun σ => if (σ s == σ g) = (b == c) then 1 else 0) := by
      unfold FiniteGraph.expect gibbsMean
      rw [← add_div, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      cases hs : σ s <;> cases hg : σ g <;> cases b <;> cases c <;> simp [hs, hg]
    rw [h1]
    cases hbc : (b == c)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hcomp : F.expect (fun σ => if (σ s == σ g) = true then 1 else 0) +
          F.expect (fun σ => if (σ s == σ g) = false then 1 else 0) = 1 := by
        unfold FiniteGraph.expect gibbsMean
        rw [← add_div, ← Finset.sum_add_distrib]
        have : ∀ σ : V → Bool,
            weight F.J (fun _ => 0) σ * (if (σ s == σ g) = true then (1 : ℝ) else 0) +
            weight F.J (fun _ => 0) σ * (if (σ s == σ g) = false then (1 : ℝ) else 0) =
            weight F.J (fun _ => 0) σ := fun σ => by cases (σ s == σ g) <;> simp
        simp_rw [this]
        exact div_self (partitionFn_pos F.J (fun _ => 0)).ne'
      unfold signMatchProb; linarith
    · simp [signMatchProb]
  linarith

/-- Partition a two-copy expectation over inner assignments on `B_lat` for an observable depending
only on `B_lat` and a product of exterior events. -/
private lemma twoCopyMean_partition_inner {V : Type*} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (ι : Site → Option V) (B_lat : Finset Site)
    (hB_some : ∀ x ∈ B_lat, (ι x).isSome)
    (H : (V → Bool) × (V → Bool) → ℝ)
    (hH_dep : ∀ p₁ p₂ : (V → Bool) × (V → Bool),
      (∀ x ∈ B_lat, ∀ v, ι x = some v → p₁.1 v = p₂.1 v ∧ p₁.2 v = p₂.2 v) → H p₁ = H p₂)
    (E₁ E₂ : (V → Bool) → Prop) [DecidablePred E₁] [DecidablePred E₂] :
    let liftA (α : B_lat → Bool) : Site → Bool := fun x => if hx : x ∈ B_lat then α ⟨x, hx⟩ else true
    let E_in (α : B_lat → Bool) (σ : V → Bool) : Prop :=
      innerCubeEvent ι B_lat (liftA α) σ
    let H_val (α₁ α₂ : B_lat → Bool) : ℝ :=
      H (fun v => if h : ∃ x ∈ B_lat, ι x = some v then α₁ ⟨h.choose, h.choose_spec.1⟩ else true,
         fun v => if h : ∃ x ∈ B_lat, ι x = some v then α₂ ⟨h.choose, h.choose_spec.1⟩ else true)
    (∀ x ∈ B_lat, ∀ y ∈ B_lat, ι x = ι y → x = y) →
    twoCopyMean J.J (fun _ => 0)
      (fun p => (if E₁ p.1 ∧ E₂ p.2 then 1 else 0) * H p) =
    ∑ α₁ : B_lat → Bool, ∑ α₂ : B_lat → Bool,
      H_val α₁ α₂ *
        J.expect (fun σ => if E_in α₁ σ ∧ E₁ σ then 1 else 0) *
        J.expect (fun τ => if E_in α₂ τ ∧ E₂ τ then 1 else 0) := by
  classical
  intro liftA E_in H_val hB_inj
  -- For each `σ`, there is a unique `α : B_lat → Bool` with `E_in α σ`, namely `α_of σ x = σ (ι x).get`.
  let α_of (σ : V → Bool) : B_lat → Bool := fun x => σ ((ι x.1).get (hB_some x.1 x.2))
  have hEin_iff : ∀ (α : B_lat → Bool) (σ : V → Bool), E_in α σ ↔ α = α_of σ := by
    intro α σ
    constructor
    · intro h
      funext ⟨x, hx⟩
      have h1 := h x hx ((ι x).get (hB_some x hx)) (Option.some_get _).symm
      simpa [liftA, hx, α_of] using h1.symm
    · rintro rfl x hx v hιx
      have hv : v = (ι x).get (hB_some x hx) := Option.some.inj (hιx.symm.trans (Option.some_get _).symm)
      simp [liftA, hx, α_of, hv]
  have hH_eq : ∀ p : (V → Bool) × (V → Bool), H p = H_val (α_of p.1) (α_of p.2) := by
    intro p
    refine hH_dep p _ fun x hx v hιx => ?_
    have hex : ∃ y ∈ B_lat, ι y = some v := ⟨x, hx, hιx⟩
    have hv_ch : v = (ι hex.choose).get (hB_some hex.choose hex.choose_spec.1) :=
      Option.some.inj (hex.choose_spec.2.symm.trans (Option.some_get _).symm)
    constructor
    · dsimp only; rw [dif_pos hex]; dsimp only [α_of]; exact congrArg p.1 hv_ch
    · dsimp only; rw [dif_pos hex]; dsimp only [α_of]; exact congrArg p.2 hv_ch
  unfold twoCopyMean FiniteGraph.expect gibbsMean
  have hZ := partitionFn_pos J.J (fun _ => 0)
  rw [Fintype.sum_prod_type]
  have hRHS :
      (∑ α₁ : B_lat → Bool, ∑ α₂ : B_lat → Bool,
        H_val α₁ α₂ *
          ((∑ σ : V → Bool, weight J.J (fun _ => 0) σ * (if E_in α₁ σ ∧ E₁ σ then 1 else 0)) / partitionFn J.J (fun _ => 0)) *
          ((∑ τ : V → Bool, weight J.J (fun _ => 0) τ * (if E_in α₂ τ ∧ E₂ τ then 1 else 0)) / partitionFn J.J (fun _ => 0))) =
      (∑ σ : V → Bool, ∑ τ : V → Bool,
        weight J.J (fun _ => 0) σ * weight J.J (fun _ => 0) τ *
          ((if E₁ σ ∧ E₂ τ then 1 else 0) * H (σ, τ))) /
        (partitionFn J.J (fun _ => 0) * partitionFn J.J (fun _ => 0)) := by
    have hdiv : ∀ a b c Z : ℝ, a * (b / Z) * (c / Z) = (a * b * c) / (Z * Z) :=
      fun _ _ _ _ => by ring
    simp_rw [hdiv, ← Finset.sum_div]
    congr 1
    have hfactor : ∀ α₁ α₂ : B_lat → Bool,
        H_val α₁ α₂ *
          (∑ σ : V → Bool, weight J.J (fun _ => 0) σ * (if E_in α₁ σ ∧ E₁ σ then 1 else 0)) *
          (∑ τ : V → Bool, weight J.J (fun _ => 0) τ * (if E_in α₂ τ ∧ E₂ τ then 1 else 0)) =
        ∑ σ : V → Bool, ∑ τ : V → Bool,
          weight J.J (fun _ => 0) σ * weight J.J (fun _ => 0) τ *
            (if E_in α₁ σ ∧ E_in α₂ τ ∧ E₁ σ ∧ E₂ τ then H_val α₁ α₂ else 0) := by
      intro α₁ α₂
      have hmul1 : H_val α₁ α₂ *
          (∑ σ : V → Bool, weight J.J (fun _ => 0) σ * (if E_in α₁ σ ∧ E₁ σ then 1 else 0)) =
          ∑ σ : V → Bool, H_val α₁ α₂ * (weight J.J (fun _ => 0) σ * (if E_in α₁ σ ∧ E₁ σ then 1 else 0)) :=
        Finset.mul_sum _ _ _
      rw [hmul1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      by_cases h1 : E_in α₁ σ <;> by_cases h2 : E_in α₂ τ <;>
        by_cases h3 : E₁ σ <;> by_cases h4 : E₂ τ
      · simp only [if_pos (And.intro h1 h3), if_pos (And.intro h2 h4),
          if_pos (And.intro h1 (And.intro h2 (And.intro h3 h4)))]; ring
      · simp only [if_pos (And.intro h1 h3), if_neg (fun h : E_in α₂ τ ∧ E₂ τ => h4 h.2),
          if_neg (fun h : E_in α₁ σ ∧ E_in α₂ τ ∧ E₁ σ ∧ E₂ τ => h4 h.2.2.2)]; ring
      · simp only [if_neg (fun h : E_in α₁ σ ∧ E₁ σ => h3 h.2), if_pos (And.intro h2 h4),
          if_neg (fun h : E_in α₁ σ ∧ E_in α₂ τ ∧ E₁ σ ∧ E₂ τ => h3 h.2.2.1)]; ring
      · simp only [if_neg (fun h : E_in α₁ σ ∧ E₁ σ => h3 h.2),
          if_neg (fun h : E_in α₂ τ ∧ E₂ τ => h4 h.2),
          if_neg (fun h : E_in α₁ σ ∧ E_in α₂ τ ∧ E₁ σ ∧ E₂ τ => h3 h.2.2.1)]; ring
      · simp only [if_pos (And.intro h1 h3), if_neg (fun h : E_in α₂ τ ∧ E₂ τ => h2 h.1),
          if_neg (fun h : E_in α₁ σ ∧ E_in α₂ τ ∧ E₁ σ ∧ E₂ τ => h2 h.2.1)]; ring
      · simp only [if_pos (And.intro h1 h3), if_neg (fun h : E_in α₂ τ ∧ E₂ τ => h2 h.1),
          if_neg (fun h : E_in α₁ σ ∧ E_in α₂ τ ∧ E₁ σ ∧ E₂ τ => h2 h.2.1)]; ring
      · simp only [if_neg (fun h : E_in α₁ σ ∧ E₁ σ => h3 h.2),
          if_neg (fun h : E_in α₂ τ ∧ E₂ τ => h2 h.1),
          if_neg (fun h : E_in α₁ σ ∧ E_in α₂ τ ∧ E₁ σ ∧ E₂ τ => h2 h.2.1)]; ring
      · simp only [if_neg (fun h : E_in α₁ σ ∧ E₁ σ => h3 h.2),
          if_neg (fun h : E_in α₂ τ ∧ E₂ τ => h2 h.1),
          if_neg (fun h : E_in α₁ σ ∧ E_in α₂ τ ∧ E₁ σ ∧ E₂ τ => h2 h.2.1)]; ring
      · simp only [if_neg (fun h : E_in α₁ σ ∧ E₁ σ => h1 h.1), if_pos (And.intro h2 h4),
          if_neg (fun h : E_in α₁ σ ∧ E_in α₂ τ ∧ E₁ σ ∧ E₂ τ => h1 h.1)]; ring
      · simp only [if_neg (fun h : E_in α₁ σ ∧ E₁ σ => h1 h.1),
          if_neg (fun h : E_in α₂ τ ∧ E₂ τ => h4 h.2),
          if_neg (fun h : E_in α₁ σ ∧ E_in α₂ τ ∧ E₁ σ ∧ E₂ τ => h1 h.1)]; ring
      · simp only [if_neg (fun h : E_in α₁ σ ∧ E₁ σ => h1 h.1), if_pos (And.intro h2 h4),
          if_neg (fun h : E_in α₁ σ ∧ E_in α₂ τ ∧ E₁ σ ∧ E₂ τ => h1 h.1)]; ring
      · simp only [if_neg (fun h : E_in α₁ σ ∧ E₁ σ => h1 h.1),
          if_neg (fun h : E_in α₂ τ ∧ E₂ τ => h4 h.2),
          if_neg (fun h : E_in α₁ σ ∧ E_in α₂ τ ∧ E₁ σ ∧ E₂ τ => h1 h.1)]; ring
      · simp only [if_neg (fun h : E_in α₁ σ ∧ E₁ σ => h1 h.1),
          if_neg (fun h : E_in α₂ τ ∧ E₂ τ => h2 h.1),
          if_neg (fun h : E_in α₁ σ ∧ E_in α₂ τ ∧ E₁ σ ∧ E₂ τ => h1 h.1)]; ring
      · simp only [if_neg (fun h : E_in α₁ σ ∧ E₁ σ => h1 h.1),
          if_neg (fun h : E_in α₂ τ ∧ E₂ τ => h2 h.1),
          if_neg (fun h : E_in α₁ σ ∧ E_in α₂ τ ∧ E₁ σ ∧ E₂ τ => h1 h.1)]; ring
      · simp only [if_neg (fun h : E_in α₁ σ ∧ E₁ σ => h1 h.1),
          if_neg (fun h : E_in α₂ τ ∧ E₂ τ => h2 h.1),
          if_neg (fun h : E_in α₁ σ ∧ E_in α₂ τ ∧ E₁ σ ∧ E₂ τ => h1 h.1)]; ring
      · simp only [if_neg (fun h : E_in α₁ σ ∧ E₁ σ => h1 h.1),
          if_neg (fun h : E_in α₂ τ ∧ E₂ τ => h2 h.1),
          if_neg (fun h : E_in α₁ σ ∧ E_in α₂ τ ∧ E₁ σ ∧ E₂ τ => h1 h.1)]; ring
    simp_rw [hfactor]
    conv_lhs => arg 2; ext α₁; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext σ; arg 2; ext α₁; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext σ; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_eq_single (α_of σ) (fun α₁ _ hne => Finset.sum_eq_zero fun α₂ _ => by
        have hnot : ¬ E_in α₁ σ := fun h => hne ((hEin_iff α₁ σ).mp h)
        simp [hnot]) (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single (α_of τ) (fun α₂ _ hne => by
        have hnot : ¬ E_in α₂ τ := fun h => hne ((hEin_iff α₂ τ).mp h)
        simp [hnot]) (fun h => absurd (Finset.mem_univ _) h)]
    have h1 : E_in (α_of σ) σ := (hEin_iff _ _).mpr rfl
    have h2 : E_in (α_of τ) τ := (hEin_iff _ _).mpr rfl
    rw [hH_eq (σ, τ)]
    by_cases h3 : E₁ σ <;> by_cases h4 : E₂ τ <;> simp [h1, h2, h3, h4]
  exact hRHS.symm

private lemma clause2_real_combine {c Hval E1 E2 T1 T2 F1 F2 : ℝ}
    (hH : 0 ≤ Hval) (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2)
    (ht1 : Real.exp (-(2 * c)) * (1 / 2 : ℝ) * E1 ≤ T1)
    (ht2 : Real.exp (-(2 * c)) * (1 / 2 : ℝ) * E2 ≤ T2)
    (hf1 : Real.exp (-(2 * c)) * (1 / 2 : ℝ) * E1 ≤ F1)
    (hf2 : Real.exp (-(2 * c)) * (1 / 2 : ℝ) * E2 ≤ F2) :
    (2 * Real.exp (4 * c))⁻¹ * (Hval * E1 * E2) ≤ Hval * T1 * T2 + Hval * F1 * F2 := by
  have hex : Real.exp (-(2 * c)) * Real.exp (-(2 * c)) = Real.exp (-(4 * c)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hprod_t : Real.exp (-(4 * c)) * (1 / 4 : ℝ) * (E1 * E2) ≤ T1 * T2 := by
    have hm := mul_le_mul ht1 ht2 (mul_nonneg (by positivity) hE2)
      (le_trans (mul_nonneg (by positivity) hE1) ht1)
    have heq : Real.exp (-(4 * c)) * (1 / 4 : ℝ) * (E1 * E2) =
        (Real.exp (-(2 * c)) * (1 / 2 : ℝ) * E1) * (Real.exp (-(2 * c)) * (1 / 2 : ℝ) * E2) := by
      rw [← hex]; ring
    linarith
  have hprod_f : Real.exp (-(4 * c)) * (1 / 4 : ℝ) * (E1 * E2) ≤ F1 * F2 := by
    have hm := mul_le_mul hf1 hf2 (mul_nonneg (by positivity) hE2)
      (le_trans (mul_nonneg (by positivity) hE1) hf1)
    have heq : Real.exp (-(4 * c)) * (1 / 4 : ℝ) * (E1 * E2) =
        (Real.exp (-(2 * c)) * (1 / 2 : ℝ) * E1) * (Real.exp (-(2 * c)) * (1 / 2 : ℝ) * E2) := by
      rw [← hex]; ring
    linarith
  have hsum_tf : Real.exp (-(4 * c)) * (1 / 2 : ℝ) * (E1 * E2) ≤ T1 * T2 + F1 * F2 := by linarith
  have hinv : (2 * Real.exp (4 * c))⁻¹ = Real.exp (-(4 * c)) * (1 / 2 : ℝ) := by
    rw [mul_inv, Real.exp_neg]; ring
  rw [hinv]
  have hmul := mul_le_mul_of_nonneg_left hsum_tf hH
  linarith

private lemma clause3_real_combine {c p Hval A1 A2 E1 E2 : ℝ} {b₁ b₂ c_sgn : Bool}
    (hne : b₁ ≠ b₂) (hH : 0 ≤ Hval) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2)
    (hf1 : A1 ≤ Real.exp (2 * c) * E1 * ((if (b₁ == c_sgn) = true then p else 1 - p) / 2))
    (hf2 : A2 ≤ Real.exp (2 * c) * E2 * ((if (b₂ == c_sgn) = true then p else 1 - p) / 2)) :
    Hval * A1 * A2 ≤ Real.exp (4 * c) * (p * (1 - p) / 4) * (Hval * E1 * E2) := by
  have hex : Real.exp (2 * c) * Real.exp (2 * c) = Real.exp (4 * c) := by
    rw [← Real.exp_add]; congr 1; ring
  have hprod_p :
      ((if (b₁ == c_sgn) = true then p else 1 - p) / 2) *
      ((if (b₂ == c_sgn) = true then p else 1 - p) / 2) = p * (1 - p) / 4 := by
    cases b₁ <;> cases b₂ <;> cases c_sgn <;> simp_all <;> ring
  have hmul := mul_le_mul hf1 hf2 hA2 (le_trans hA1 hf1)
  have hstep : A1 * A2 ≤ Real.exp (4 * c) * (p * (1 - p) / 4) * (E1 * E2) := by
    refine hmul.trans_eq ?_
    calc (Real.exp (2 * c) * E1 * ((if (b₁ == c_sgn) = true then p else 1 - p) / 2)) *
          (Real.exp (2 * c) * E2 * ((if (b₂ == c_sgn) = true then p else 1 - p) / 2))
        = (Real.exp (2 * c) * Real.exp (2 * c)) *
          (((if (b₁ == c_sgn) = true then p else 1 - p) / 2) *
           ((if (b₂ == c_sgn) = true then p else 1 - p) / 2)) * (E1 * E2) := by ring
      _ = _ := by rw [hex, hprod_p]
  have hmulH := mul_le_mul_of_nonneg_left hstep hH
  linarith

private lemma pqQ_mul_pqP_eq_zero {a b c d : Bool} (h : ¬ (a ≠ b ∧ c = d)) :
    ((spin a - spin b) / 2) * (if (spin c + spin d) / 2 ≠ 0 then (1 : ℝ) else 0) = 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [spin]

private lemma pqP_ne_zero_split (a b : Bool) :
    (if (spin a + spin b) / 2 ≠ 0 then (1 : ℝ) else 0) =
      (if a = true ∧ b = true then 1 else 0) + (if a = false ∧ b = false then 1 else 0) := by
  cases a <;> cases b <;> norm_num [spin]

set_option maxHeartbeats 800000 in
/-- **Discharge of Clauses 2 & 3 of `lowtemp_A_5_ordered_5_2_two_copy_loss` (`Lemma A.6`):**
Both ghost-weighted two-copy estimates follow directly from `LocalOrderedInputs.exists_sep_bound`
with `C_ghost = 2 * Real.exp (4 * C_sep)`! -/
theorem a6_ghost_bounds_of_local {δ : ℝ} (hloc : LocalOrderedInputs δ) :
    ∃ cstar C_ghost : ℝ, 0 < cstar ∧ 1 ≤ C_ghost ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        let N := firstExcessScale β δ
        ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V) (ι : Site → Option V)
          (z : Site) (R : ℕ),
          1 ≤ R → ((20 * R : ℕ) : ℝ) ≤ cstar * (N : ℝ) →
          IsHomogeneousInCube F ι β z (20 * R) →
          -- Clause 2: lower bound on `F - D` with `1_{p_g ≠ 0}` for any `Φ ≥ 0` depending only on `Q_{8 R}(z)`
          (∀ (D : Finset V) (g : V),
            (∀ x ∈ closedCube z (20 * R), ι x ≠ some g) → g ∉ D →
            ∀ Φ : (V → ℝ) → ℝ, (∀ q, 0 ≤ Φ q) →
              (∀ q₁ q₂, (∀ x ∈ closedCube z (8 * R), ∀ vx, ι x = some vx → q₁ vx = q₂ vx) →
                Φ q₁ = Φ q₂) →
              C_ghost⁻¹ * twoCopyMean (F.deleteVertices D).J (fun _ => 0)
                  (fun p => Φ (pqPDeleted D p.1 p.2)) ≤
                twoCopyMean (F.deleteVertices D).J (fun _ => 0)
                  (fun p => (if pqPDeleted D p.1 p.2 g ≠ 0 then 1 else 0) *
                    Φ (pqPDeleted D p.1 p.2))) ∧
          -- Clause 3: upper bound on `F` with `q_π * q_s * 1_{p_g ≠ 0} * ψ(p)`
          (∀ (π : V → ℝ) (s g : V),
            (∀ v, 0 ≤ π v) →
            (∀ v, π v ≠ 0 → ∃ x ∈ closedCube z R, ι x = some v) →
            (∀ x ∈ closedCube z (20 * R), ι x ≠ some s ∧ ι x ≠ some g) →
            ∀ ψ : (V → ℝ) → ℝ, (∀ q, 0 ≤ ψ q) → (∀ q, ψ (-q) = ψ q) →
              (∀ q₁ q₂, (∀ x ∈ closedCube z (8 * R), ∀ vx, ι x = some vx → q₁ vx = q₂ vx) →
                ψ q₁ = ψ q₂) →
              |twoCopyMean F.J (fun _ => 0)
                (fun p => (∑ i : V, π i * pqQ p.1 p.2 i) * pqQ p.1 p.2 s *
                  ((if pqP p.1 p.2 g ≠ 0 then 1 else 0) * ψ (pqP p.1 p.2)))| ≤
                C_ghost * (signMatchProb F s g * (1 - signMatchProb F s g)) *
                  √(F.pairMeasure π π) *
                  √(twoCopyMean F.J (fun _ => 0) (fun p => ψ (pqP p.1 p.2) ^ 2))) := by
  classical
  obtain ⟨cstar, C_sep, hcstar, hC_sep, hfac_ev⟩ := a6_subgraph_factorization hloc
  let C_ghost : ℝ := 2 * Real.exp (4 * C_sep)
  have hCg_ge1 : 1 ≤ C_ghost := by
    dsimp [C_ghost]
    have h1 : (1 : ℝ) ≤ Real.exp (4 * C_sep) := Real.one_le_exp (by linarith)
    linarith
  refine ⟨cstar, C_ghost, hcstar, hCg_ge1, ?_⟩
  filter_upwards [hfac_ev] with β hfacβ
  intro N V _ _ F ι z R hR h20R hHom
  let B_lat := closedCube z (8 * R)
  have hB_sub20 : B_lat ⊆ closedCube z (20 * R) :=
    AppA1Local261GProof.closedCube_mono z (by omega)
  have hB_some : ∀ x ∈ B_lat, (ι x).isSome := fun x hx => hHom.emb_some x (hB_sub20 hx)
  have hB_inj : ∀ x ∈ B_lat, ∀ y ∈ B_lat, ι x = ι y → x = y :=
    fun x hx y hy => hHom.emb_inj x (hB_sub20 hx) y (hB_sub20 hy)
  let p_int : V → Prop := fun v => ∃ x ∈ openCube z (16 * R), ι x = some v
  have h16_sub20 : ∀ x ∈ openCube z (16 * R), x ∈ closedCube z (20 * R) := fun x hx =>
    AppA1Local261GProof.mem_closedCube_of_supDist_le
      (((mem_openCube_iff_supDist_lt z x (16 * R)).mp hx).le.trans (by omega))
  constructor
  · -- Clause 2: lower bound on `J = F.deleteVertices D`.
    intro D g hg_out hgD Φ hΦ_nn hΦ_dep
    let J := F.deleteVertices D
    have hJF : J.IsSubgraph F := fun u w => by
      dsimp [J, FiniteGraph.deleteVertices]; split_ifs
      · exact F.nonneg u w
      · exact le_rfl
    have hg_not_int : ¬ p_int g := fun ⟨x, hxU, hιx⟩ => hg_out x (h16_sub20 x hxU) hιx
    let H : (V → Bool) × (V → Bool) → ℝ := fun p => Φ (pqPDeleted D p.1 p.2)
    have hH_dep : ∀ p₁ p₂ : (V → Bool) × (V → Bool),
        (∀ x ∈ B_lat, ∀ v, ι x = some v → p₁.1 v = p₂.1 v ∧ p₁.2 v = p₂.2 v) → H p₁ = H p₂ := by
      intro p₁ p₂ hEq
      refine hΦ_dep _ _ fun x hx vx hιx => ?_
      dsimp [pqPDeleted, pqP]
      have ⟨h1, h2⟩ := hEq x hx vx hιx
      rw [h1, h2]
    -- `pqPDeleted D σ τ g ≠ 0 ↔ (σ g = true ∧ τ g = true) ∨ (σ g = false ∧ τ g = false)`.
    have hsplit_g : ∀ p : (V → Bool) × (V → Bool),
        (if pqPDeleted D p.1 p.2 g ≠ 0 then (1 : ℝ) else 0) =
        (if p.1 g = true ∧ p.2 g = true then 1 else 0) +
        (if p.1 g = false ∧ p.2 g = false then 1 else 0) := by
      intro ⟨σ, τ⟩
      have hp_eq : pqPDeleted D σ τ g = pqP σ τ g := if_neg hgD
      rw [hp_eq]
      exact pqP_ne_zero_split (σ g) (τ g)
    have hLHS_eq :
        twoCopyMean J.J (fun _ => 0) (fun p => (if pqPDeleted D p.1 p.2 g ≠ 0 then 1 else 0) * H p) =
        twoCopyMean J.J (fun _ => 0) (fun p => (if p.1 g = true ∧ p.2 g = true then 1 else 0) * H p) +
        twoCopyMean J.J (fun _ => 0) (fun p => (if p.1 g = false ∧ p.2 g = false then 1 else 0) * H p) := by
      unfold twoCopyMean
      rw [← add_div, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only; rw [hsplit_g p]; ring
    have hpart_all := twoCopyMean_partition_inner J ι B_lat hB_some H hH_dep
      (fun _ => True) (fun _ => True) hB_inj
    have hpart_t := twoCopyMean_partition_inner J ι B_lat hB_some H hH_dep
      (fun σ => σ g = true) (fun τ => τ g = true) hB_inj
    have hpart_f := twoCopyMean_partition_inner J ι B_lat hB_some H hH_dep
      (fun σ => σ g = false) (fun τ => τ g = false) hB_inj
    have htot_eq : twoCopyMean J.J (fun _ => 0) H =
        twoCopyMean J.J (fun _ => 0) (fun p => (if True ∧ True then 1 else 0) * H p) := by
      congr 1; funext p; simp
    rw [htot_eq, hpart_all, hLHS_eq, hpart_t, hpart_f, ← Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun α₁ _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun α₂ _ => ?_
    let liftA (α : B_lat → Bool) : Site → Bool := fun x => if hx : x ∈ B_lat then α ⟨x, hx⟩ else true
    have hfac_b : ∀ (α : B_lat → Bool) (b : Bool),
        Real.exp (-(2 * C_sep)) * (1 / 2 : ℝ) *
          J.expect (fun σ => if innerCubeEvent ι B_lat (liftA α) σ then 1 else 0) ≤
        J.expect (fun σ => if innerCubeEvent ι B_lat (liftA α) σ ∧ σ g = b then 1 else 0) := by
      intro α b
      have hdep : ∀ σ₁ σ₂ : V → Bool, (∀ v, ¬ p_int v → σ₁ v = σ₂ v) → (σ₁ g = b ↔ σ₂ g = b) :=
        fun σ₁ σ₂ hEq => by rw [hEq g hg_not_int]
      have hf := (hfacβ F J ι z R hR h20R hHom hJF (liftA α) (fun σ => σ g = b) hdep).1
      have hf' : Real.exp (-(2 * C_sep)) *
          J.expect (fun σ => if innerCubeEvent ι B_lat (liftA α) σ then 1 else 0) *
          J.expect (fun σ => if σ g = b then 1 else 0) ≤
          J.expect (fun σ => if innerCubeEvent ι B_lat (liftA α) σ ∧ σ g = b then 1 else 0) := by
        refine le_trans (le_of_eq ?_) (hf.trans (le_of_eq ?_))
        · congr 1; congr 1; funext σ; exact ite_dec_eq 1 0
        · congr 1; funext σ; exact ite_dec_eq 1 0
      rw [expect_single_spin_eq_half J g b] at hf'
      linarith
    have hE_nn : ∀ (α : B_lat → Bool),
        0 ≤ J.expect (fun σ => if innerCubeEvent ι B_lat (liftA α) σ then 1 else 0) := by
      intro α; unfold FiniteGraph.expect gibbsMean
      exact div_nonneg (Finset.sum_nonneg fun σ _ =>
        mul_nonneg (weight_pos _ _ σ).le (by dsimp only; split_ifs <;> positivity))
        (partitionFn_pos _ _).le
    have htrue_simp : ∀ (α : B_lat → Bool),
        J.expect (fun σ => if innerCubeEvent ι B_lat (fun x => if hx : x ∈ B_lat then α ⟨x, hx⟩ else true) σ ∧ True then 1 else 0) =
        J.expect (fun σ => if innerCubeEvent ι B_lat (fun x => if hx : x ∈ B_lat then α ⟨x, hx⟩ else true) σ then 1 else 0) := by
      intro α; congr 1; funext σ; simp
    dsimp only
    simp_rw [htrue_simp]
    have ht1 := hfac_b α₁ true
    have ht2 := hfac_b α₂ true
    have hf1 := hfac_b α₁ false
    have hf2 := hfac_b α₂ false
    exact clause2_real_combine (hΦ_nn _) (hE_nn α₁) (hE_nn α₂) ht1 ht2 hf1 hf2
  · -- Clause 3: upper bound on `F` with `q_π * q_s * 1_{p_g ≠ 0} * ψ(p)`.
    intro π s g hπ_nn hπ_supp hsg_out ψ hψ_nn _hψ_ev hψ_dep
    have hs_not_int : ¬ p_int s := fun ⟨x, hxU, hιx⟩ => (hsg_out x (h16_sub20 x hxU)).1 hιx
    have hg_not_int : ¬ p_int g := fun ⟨x, hxU, hιx⟩ => (hsg_out x (h16_sub20 x hxU)).2 hιx
    let H : (V → Bool) × (V → Bool) → ℝ := fun p => |(∑ i : V, π i * pqQ p.1 p.2 i) * ψ (pqP p.1 p.2)|
    have hH_nn : ∀ p, 0 ≤ H p := fun _ => abs_nonneg _
    have hH_dep : ∀ p₁ p₂ : (V → Bool) × (V → Bool),
        (∀ x ∈ B_lat, ∀ v, ι x = some v → p₁.1 v = p₂.1 v ∧ p₁.2 v = p₂.2 v) → H p₁ = H p₂ := by
      intro p₁ p₂ hEq
      dsimp [H]
      congr 1
      have hsum_eq : (∑ i : V, π i * pqQ p₁.1 p₁.2 i) = ∑ i : V, π i * pqQ p₂.1 p₂.2 i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hπ0 : π i = 0
        · simp [hπ0]
        · obtain ⟨x, hxR, hιx⟩ := hπ_supp i hπ0
          have hxB : x ∈ B_lat := AppA1Local261GProof.closedCube_mono z (by omega) hxR
          have ⟨h1, h2⟩ := hEq x hxB i hιx
          simp [pqQ, h1, h2]
      have hψ_eq : ψ (pqP p₁.1 p₁.2) = ψ (pqP p₂.1 p₂.2) :=
        hψ_dep _ _ fun x hx vx hιx => by
          have ⟨h1, h2⟩ := hEq x hx vx hιx; simp [pqP, h1, h2]
      rw [hsum_eq, hψ_eq]
    -- Triangle inequality: `|E[q_π q_s 1_{p_g ≠ 0} ψ(p)]| ≤ E[1_{σ_s ≠ τ_s ∧ σ_g = τ_g} * H]`.
    have htri :
        |twoCopyMean F.J (fun _ => 0)
          (fun p => (∑ i : V, π i * pqQ p.1 p.2 i) * pqQ p.1 p.2 s *
            ((if pqP p.1 p.2 g ≠ 0 then 1 else 0) * ψ (pqP p.1 p.2)))| ≤
        twoCopyMean F.J (fun _ => 0)
          (fun p => (if p.1 s ≠ p.2 s ∧ p.1 g = p.2 g then 1 else 0) * H p) := by
      unfold twoCopyMean
      have hZZ_pos : 0 < partitionFn F.J (fun _ => 0) * partitionFn F.J (fun _ => 0) :=
        mul_pos (partitionFn_pos _ _) (partitionFn_pos _ _)
      rw [abs_div, abs_of_pos hZZ_pos]
      refine div_le_div_of_nonneg_right ?_ hZZ_pos.le
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [abs_mul, abs_of_pos (mul_pos (weight_pos _ _ p.1) (weight_pos _ _ p.2))]
      refine mul_le_mul_of_nonneg_left ?_ (mul_pos (weight_pos _ _ p.1) (weight_pos _ _ p.2)).le
      dsimp only
      by_cases hcond : p.1 s ≠ p.2 s ∧ p.1 g = p.2 g
      · rw [if_pos hcond, one_mul]
        have hqs : |pqQ p.1 p.2 s| ≤ 1 := by
          dsimp [pqQ]; cases p.1 s <;> cases p.2 s <;> norm_num [spin]
        have hpg : |if pqP p.1 p.2 g ≠ 0 then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
        calc |(∑ i : V, π i * pqQ p.1 p.2 i) * pqQ p.1 p.2 s *
                ((if pqP p.1 p.2 g ≠ 0 then 1 else 0) * ψ (pqP p.1 p.2))|
            = |pqQ p.1 p.2 s| * |if pqP p.1 p.2 g ≠ 0 then (1 : ℝ) else 0| * H p := by
                dsimp [H]; rw [abs_mul, abs_mul, abs_mul, abs_mul]; ring
          _ ≤ 1 * 1 * H p := by gcongr
          _ = H p := by ring
      · rw [if_neg hcond, zero_mul]
        have hzero : pqQ p.1 p.2 s * (if pqP p.1 p.2 g ≠ 0 then (1 : ℝ) else 0) = 0 :=
          pqQ_mul_pqP_eq_zero hcond
        have hrew : (∑ i : V, π i * pqQ p.1 p.2 i) * pqQ p.1 p.2 s *
              ((if pqP p.1 p.2 g ≠ 0 then 1 else 0) * ψ (pqP p.1 p.2)) =
            (∑ i : V, π i * pqQ p.1 p.2 i) *
              (pqQ p.1 p.2 s * (if pqP p.1 p.2 g ≠ 0 then 1 else 0)) * ψ (pqP p.1 p.2) := by ring
        rw [hrew, hzero, mul_zero, zero_mul, abs_zero]
    -- Split `σ_s ≠ τ_s ∧ σ_g = τ_g` into the 4 disjoint exterior sign pairs `(b₁, b₂, c)` with `b₁ ≠ b₂`.
    have h4split_bool : ∀ a b c d : Bool,
        (if a ≠ b ∧ c = d then (1 : ℝ) else 0) =
        (if (a = true ∧ c = true) ∧ (b = false ∧ d = true) then 1 else 0) +
        (if (a = false ∧ c = true) ∧ (b = true ∧ d = true) then 1 else 0) +
        (if (a = true ∧ c = false) ∧ (b = false ∧ d = false) then 1 else 0) +
        (if (a = false ∧ c = false) ∧ (b = true ∧ d = false) then 1 else 0) := by
      intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> norm_num
    have h4split : ∀ p : (V → Bool) × (V → Bool),
        (if p.1 s ≠ p.2 s ∧ p.1 g = p.2 g then (1 : ℝ) else 0) =
        (if (p.1 s = true ∧ p.1 g = true) ∧ (p.2 s = false ∧ p.2 g = true) then 1 else 0) +
        (if (p.1 s = false ∧ p.1 g = true) ∧ (p.2 s = true ∧ p.2 g = true) then 1 else 0) +
        (if (p.1 s = true ∧ p.1 g = false) ∧ (p.2 s = false ∧ p.2 g = false) then 1 else 0) +
        (if (p.1 s = false ∧ p.1 g = false) ∧ (p.2 s = true ∧ p.2 g = false) then 1 else 0) :=
      fun p => h4split_bool (p.1 s) (p.2 s) (p.1 g) (p.2 g)
    -- Bound each of the 4 terms by `Real.exp (4 * C_sep) * (p * (1 - p) / 4) * twoCopyMean F.J 0 H`.
    have hF_refl : F.IsSubgraph F := fun _ _ => le_rfl
    have hterm_ub : ∀ (b₁ b₂ c : Bool), b₁ ≠ b₂ →
        twoCopyMean F.J (fun _ => 0)
          (fun p => (if (p.1 s = b₁ ∧ p.1 g = c) ∧ (p.2 s = b₂ ∧ p.2 g = c) then 1 else 0) * H p) ≤
        Real.exp (4 * C_sep) * (signMatchProb F s g * (1 - signMatchProb F s g) / 4) *
          twoCopyMean F.J (fun _ => 0) H := by
      intro b₁ b₂ c hne
      have hpart := twoCopyMean_partition_inner F ι B_lat hB_some H hH_dep
        (fun σ => σ s = b₁ ∧ σ g = c) (fun τ => τ s = b₂ ∧ τ g = c) hB_inj
      have hpart_all := twoCopyMean_partition_inner F ι B_lat hB_some H hH_dep
        (fun _ => True) (fun _ => True) hB_inj
      have htot_eq : twoCopyMean F.J (fun _ => 0) H =
          twoCopyMean F.J (fun _ => 0) (fun p => (if True ∧ True then 1 else 0) * H p) := by
        congr 1; funext p; simp
      rw [hpart, htot_eq, hpart_all, Finset.mul_sum]
      refine Finset.sum_le_sum fun α₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun α₂ _ => ?_
      let liftA (α : B_lat → Bool) : Site → Bool := fun x => if hx : x ∈ B_lat then α ⟨x, hx⟩ else true
      have hdep1 : ∀ σ₁ σ₂ : V → Bool, (∀ v, ¬ p_int v → σ₁ v = σ₂ v) →
          (σ₁ s = b₁ ∧ σ₁ g = c ↔ σ₂ s = b₁ ∧ σ₂ g = c) := fun σ₁ σ₂ hEq => by
        rw [hEq s hs_not_int, hEq g hg_not_int]
      have hdep2 : ∀ σ₁ σ₂ : V → Bool, (∀ v, ¬ p_int v → σ₁ v = σ₂ v) →
          (σ₁ s = b₂ ∧ σ₁ g = c ↔ σ₂ s = b₂ ∧ σ₂ g = c) := fun σ₁ σ₂ hEq => by
        rw [hEq s hs_not_int, hEq g hg_not_int]
      have hf1 := (hfacβ F F ι z R hR h20R hHom hF_refl (liftA α₁) (fun σ => σ s = b₁ ∧ σ g = c) hdep1).2
      have hf2 := (hfacβ F F ι z R hR h20R hHom hF_refl (liftA α₂) (fun τ => τ s = b₂ ∧ τ g = c) hdep2).2
      have hf1' : F.expect (fun σ => if innerCubeEvent ι B_lat (liftA α₁) σ ∧ (σ s = b₁ ∧ σ g = c) then 1 else 0) ≤
          Real.exp (2 * C_sep) *
            F.expect (fun σ => if innerCubeEvent ι B_lat (liftA α₁) σ then 1 else 0) *
            F.expect (fun σ => if σ s = b₁ ∧ σ g = c then 1 else 0) := by
        refine le_trans (le_of_eq ?_) (hf1.trans (le_of_eq ?_))
        · congr 1; funext σ; exact ite_dec_eq 1 0
        · congr 1; congr 1; funext σ; exact ite_dec_eq 1 0
      have hf2' : F.expect (fun τ => if innerCubeEvent ι B_lat (liftA α₂) τ ∧ (τ s = b₂ ∧ τ g = c) then 1 else 0) ≤
          Real.exp (2 * C_sep) *
            F.expect (fun τ => if innerCubeEvent ι B_lat (liftA α₂) τ then 1 else 0) *
            F.expect (fun τ => if τ s = b₂ ∧ τ g = c then 1 else 0) := by
        refine le_trans (le_of_eq ?_) (hf2.trans (le_of_eq ?_))
        · congr 1; funext τ; exact ite_dec_eq 1 0
        · congr 1; congr 1; funext τ; exact ite_dec_eq 1 0
      rw [expect_pair_signs_eq F s g b₁ c] at hf1'
      rw [expect_pair_signs_eq F s g b₂ c] at hf2'
      have htrue_simp : ∀ (α : B_lat → Bool),
          F.expect (fun σ => if innerCubeEvent ι B_lat (fun x => if hx : x ∈ B_lat then α ⟨x, hx⟩ else true) σ ∧ True then 1 else 0) =
          F.expect (fun σ => if innerCubeEvent ι B_lat (fun x => if hx : x ∈ B_lat then α ⟨x, hx⟩ else true) σ then 1 else 0) := by
        intro α; congr 1; funext σ; simp
      dsimp only
      simp_rw [htrue_simp]
      have hE1_nn : 0 ≤ F.expect (fun σ => if innerCubeEvent ι B_lat (liftA α₁) σ ∧
          (σ s = b₁ ∧ σ g = c) then 1 else 0) := by
        unfold FiniteGraph.expect gibbsMean
        exact div_nonneg (Finset.sum_nonneg fun σ _ =>
          mul_nonneg (weight_pos _ _ σ).le (by dsimp only; split_ifs <;> positivity))
          (partitionFn_pos _ _).le
      have hE2_nn : 0 ≤ F.expect (fun τ => if innerCubeEvent ι B_lat (liftA α₂) τ ∧
          (τ s = b₂ ∧ τ g = c) then 1 else 0) := by
        unfold FiniteGraph.expect gibbsMean
        exact div_nonneg (Finset.sum_nonneg fun τ _ =>
          mul_nonneg (weight_pos _ _ τ).le (by dsimp only; split_ifs <;> positivity))
          (partitionFn_pos _ _).le
      exact clause3_real_combine hne (hH_nn _) hE1_nn hE2_nn hf1' hf2'
    have hsum4 :
        twoCopyMean F.J (fun _ => 0)
          (fun p => (if p.1 s ≠ p.2 s ∧ p.1 g = p.2 g then 1 else 0) * H p) ≤
        Real.exp (4 * C_sep) * (signMatchProb F s g * (1 - signMatchProb F s g)) *
          twoCopyMean F.J (fun _ => 0) H := by
      have heq4 :
          twoCopyMean F.J (fun _ => 0)
            (fun p => (if p.1 s ≠ p.2 s ∧ p.1 g = p.2 g then 1 else 0) * H p) =
          twoCopyMean F.J (fun _ => 0)
            (fun p => (if (p.1 s = true ∧ p.1 g = true) ∧ (p.2 s = false ∧ p.2 g = true) then 1 else 0) * H p) +
          twoCopyMean F.J (fun _ => 0)
            (fun p => (if (p.1 s = false ∧ p.1 g = true) ∧ (p.2 s = true ∧ p.2 g = true) then 1 else 0) * H p) +
          twoCopyMean F.J (fun _ => 0)
            (fun p => (if (p.1 s = true ∧ p.1 g = false) ∧ (p.2 s = false ∧ p.2 g = false) then 1 else 0) * H p) +
          twoCopyMean F.J (fun _ => 0)
            (fun p => (if (p.1 s = false ∧ p.1 g = false) ∧ (p.2 s = true ∧ p.2 g = false) then 1 else 0) * H p) := by
        unfold twoCopyMean
        simp_rw [← add_div, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun p _ => ?_
        rw [h4split p]; ring
      rw [heq4]
      have h1 := hterm_ub true false true (by decide)
      have h2 := hterm_ub false true true (by decide)
      have h3 := hterm_ub true false false (by decide)
      have h4 := hterm_ub false true false (by decide)
      linarith
    -- Apply two-copy Cauchy–Schwarz (`twoCopyMean_cs_and_moments F`).
    obtain ⟨hcs, hmom2, _⟩ := twoCopyMean_cs_and_moments F
    have hH_cs : twoCopyMean F.J (fun _ => 0) H ≤
        √(F.pairMeasure π π) * √(twoCopyMean F.J (fun _ => 0) (fun p => ψ (pqP p.1 p.2) ^ 2)) := by
      have h1 := hcs (fun p => ∑ i : V, π i * pqQ p.1 p.2 i) (fun p => ψ (pqP p.1 p.2))
      rw [hmom2 π] at h1
      have hhalf : √((1 / 2 : ℝ) * F.pairMeasure π π) ≤ √(F.pairMeasure π π) := by
        refine Real.sqrt_le_sqrt ?_
        have hpm_nn : 0 ≤ F.pairMeasure π π := by
          have := hmom2 π
          have hsq : 0 ≤ twoCopyMean F.J (fun _ => 0) (fun p => (∑ i : V, π i * pqQ p.1 p.2 i) ^ 2) := by
            unfold twoCopyMean
            exact div_nonneg (Finset.sum_nonneg fun p _ =>
              mul_nonneg (mul_nonneg (weight_pos _ _ p.1).le (weight_pos _ _ p.2).le) (sq_nonneg _))
              (mul_pos (partitionFn_pos _ _) (partitionFn_pos _ _)).le
          linarith
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right hhalf (Real.sqrt_nonneg _))
    have hp_nn : 0 ≤ signMatchProb F s g * (1 - signMatchProb F s g) := by
      have hp0 : 0 ≤ signMatchProb F s g := by
        unfold signMatchProb FiniteGraph.expect gibbsMean
        exact div_nonneg (Finset.sum_nonneg fun σ _ =>
          mul_nonneg (weight_pos _ _ σ).le (by dsimp only; split_ifs <;> positivity))
          (partitionFn_pos _ _).le
      have hp1 : signMatchProb F s g ≤ 1 := by
        unfold signMatchProb FiniteGraph.expect
        exact (gibbsMean_mono F.J (fun _ => 0) fun σ => by split_ifs <;> norm_num).trans_eq
          (gibbsMean_const F.J (fun _ => 0) 1)
      exact mul_nonneg hp0 (sub_nonneg.mpr hp1)
    have hexp_le_Cg : Real.exp (4 * C_sep) ≤ C_ghost := by
      dsimp [C_ghost]; linarith [Real.exp_pos (4 * C_sep)]
    calc |twoCopyMean F.J (fun _ => 0)
            (fun p => (∑ i : V, π i * pqQ p.1 p.2 i) * pqQ p.1 p.2 s *
              ((if pqP p.1 p.2 g ≠ 0 then 1 else 0) * ψ (pqP p.1 p.2)))|
        ≤ Real.exp (4 * C_sep) * (signMatchProb F s g * (1 - signMatchProb F s g)) *
            twoCopyMean F.J (fun _ => 0) H := htri.trans hsum4
      _ ≤ Real.exp (4 * C_sep) * (signMatchProb F s g * (1 - signMatchProb F s g)) *
            (√(F.pairMeasure π π) * √(twoCopyMean F.J (fun _ => 0) (fun p => ψ (pqP p.1 p.2) ^ 2))) :=
          mul_le_mul_of_nonneg_left hH_cs (mul_nonneg (Real.exp_pos _).le hp_nn)
      _ ≤ C_ghost * (signMatchProb F s g * (1 - signMatchProb F s g)) *
            √(F.pairMeasure π π) * √(twoCopyMean F.J (fun _ => 0) (fun p => ψ (pqP p.1 p.2) ^ 2)) := by
          have hsq_nn : 0 ≤ √(F.pairMeasure π π) *
              √(twoCopyMean F.J (fun _ => 0) (fun p => ψ (pqP p.1 p.2) ^ 2)) :=
            mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          have h1 : Real.exp (4 * C_sep) * (signMatchProb F s g * (1 - signMatchProb F s g)) ≤
              C_ghost * (signMatchProb F s g * (1 - signMatchProb F s g)) :=
            mul_le_mul_of_nonneg_right hexp_le_Cg hp_nn
          have h2 := mul_le_mul_of_nonneg_right h1 hsq_nn
          linarith

end IsingOrderedGap.AppAFull
