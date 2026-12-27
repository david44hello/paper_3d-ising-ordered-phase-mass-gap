-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.AppA_A6GhostBounds
import all IsingOrderedGap.Proofs.AppA_Identities
import all IsingOrderedGap.Proofs.AppA_A6GhostBounds

/-!
# Proof of the `Q_{3r}(z)` Marginal Density Transfer in Lemma A.7 (`join:bond`)

Version 3 Lemma A.7 (lines 643–647) constructs the Radon–Nikodym density `D` of the
`Q_{3r}(z)` spin law under a finite graph `F` homogeneous in `Q_{C₂ r}(z)` with respect to the
infinite-volume free state `μ = couplingState (coupling β) = fieldState β 0`, proving:
1. `D` depends only on the boundary `closedCube z (3 * r) \ openCube z (3 * r)` (Markov property),
2. `F.expect (Φ ∘ pullConfig ι) = ∫ τ, Φ τ * D τ ∂μ` for every `Φ` depending only on `Q_{3r}(z)`,
3. `|D τ - 1| ≤ C_dens * √(criticalA (C₂ * r) / criticalA (3 * r))` for all `τ`,
directly from `LocalOrderedInputs.exists_cstar` part (iii), `LocalOrderedInputs.exists_sep_bound`,
`CriticalTheoryInputs.critical_pair_bounds`, `OrderedUpstreamInputs.free_state_exists`, and
`homogeneous_condMean_eq_boxExpect`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators ENNReal

namespace IsingOrderedGap.AppAFull

/-! ### 1. Convergence, positivity, and Markov factorization of `assignmentMass` under `fieldState β 0` -/

private lemma isClopen_cyl (S : Finset Site) (τ : Site → Bool) :
    IsClopen {σ : Site → Bool | ∀ x ∈ S, σ x = τ x} := by
  have hEq : {σ : Site → Bool | ∀ x ∈ S, σ x = τ x} =
      ⋂ x ∈ S, (fun σ : Site → Bool => σ x) ⁻¹' {τ x} := by ext σ; simp
  rw [hEq]
  refine ⟨?_, ?_⟩
  · exact isClosed_biInter fun x _ => (isClosed_discrete {τ x}).preimage (continuous_apply x)
  · exact isOpen_biInter_finset fun x _ => (isOpen_discrete {τ x}).preimage (continuous_apply x)

private lemma mem_cube_iff_supNorm_a7 {x : Site} {n : ℕ} : x ∈ cube n ↔ supNorm x ≤ n := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc, supNorm, Finset.sup_le_iff,
    Finset.mem_univ, forall_true_left]
  exact forall_congr' fun _ => by omega

private lemma card_neighbours_le_27 (v : Site) : (neighbours v).card ≤ 27 := by
  refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
  rw [Fintype.card_piFinset]
  have h1 : ∀ i : Fin 3, (Finset.Icc (v i - 1) (v i + 1)).card = 3 := fun i => by
    rw [Int.card_Icc]; omega
  simp [h1]

private lemma continuous_cylIndicator (S : Finset Site) (τ : Site → Bool) :
    Continuous (fun σ : Site → Bool => if ∀ x ∈ S, σ x = τ x then (1 : ℝ) else 0) := by
  have hcl := isClopen_cyl S τ
  have hcont : Continuous (Set.indicator {σ : Site → Bool | ∀ x ∈ S, σ x = τ x} (fun _ => (1 : ℝ))) :=
    continuous_const.indicator fun x hx => by rw [hcl.frontier_eq] at hx; exact False.elim hx
  refine hcont.congr fun σ => ?_
  by_cases h : ∀ x ∈ S, σ x = τ x <;> simp [Set.indicator, h]

private lemma assignmentMass_eq_integral (μ : Measure (Site → Bool)) [IsProbabilityMeasure μ]
    (S : Finset Site) (τ : Site → Bool) :
    assignmentMass μ S τ = ∫ σ, (if ∀ x ∈ S, σ x = τ x then (1 : ℝ) else 0) ∂μ := by
  unfold assignmentMass
  have hmeas : MeasurableSet {σ : Site → Bool | ∀ x ∈ S, σ x = τ x} := (isClopen_cyl S τ).isOpen.measurableSet
  have hind : (fun σ : Site → Bool => if ∀ x ∈ S, σ x = τ x then (1 : ℝ) else 0) =
      Set.indicator {σ : Site → Bool | ∀ x ∈ S, σ x = τ x} (fun _ => (1 : ℝ)) := by
    funext σ; by_cases h : ∀ x ∈ S, σ x = τ x <;> simp [Set.indicator, h]
  rw [hind, integral_indicator_const _ hmeas, smul_eq_mul, mul_one]

private lemma tendsto_assignmentMass_boxLaw {β : ℝ}
    (hfree : Tendsto (fun n : ℕ => boxLaw β (cube n) 0) atTop (𝓝 (fieldState β 0)))
    (S : Finset Site) (τ : Site → Bool) :
    Tendsto (fun n : ℕ => assignmentMass (boxLaw β (cube n) 0 : Measure (Site → Bool)) S τ) atTop
      (𝓝 (assignmentMass (fieldState β 0 : Measure (Site → Bool)) S τ)) := by
  let F : (Site → Bool) → ℝ := fun σ => if ∀ x ∈ S, σ x = τ x then (1 : ℝ) else 0
  have hcont : Continuous F := continuous_cylIndicator S τ
  let f : BoundedContinuousFunction (Site → Bool) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup F hcont 1 fun σ => by
      dsimp [F]; split_ifs <;> norm_num
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hfree) f
  have hlhs : (fun n : ℕ => ∫ σ, f σ ∂(boxLaw β (cube n) 0 : Measure (Site → Bool))) =
      fun n => assignmentMass (boxLaw β (cube n) 0 : Measure (Site → Bool)) S τ := by
    funext n; exact (assignmentMass_eq_integral _ S τ).symm
  have hrhs : (∫ σ, f σ ∂(fieldState β 0 : Measure (Site → Bool))) =
      assignmentMass (fieldState β 0 : Measure (Site → Bool)) S τ :=
    (assignmentMass_eq_integral _ S τ).symm
  rwa [hlhs, hrhs] at ht

/-- Exact Markov factorization on `boxLaw β Λ 0` for an open cube `U` with `U ∪ outerBoundary U ⊆ Λ`:
conditioning on the boundary `D = outerBoundary U` fixes the law on `U` to `boxExpect β U (boundaryField β U (spin ∘ τ))`. -/
private lemma boxLaw_markov_openCube {β : ℝ} {Λ U B D : Finset Site}
    (hB_sub : B ⊆ U) (hU_sub : U ⊆ Λ) (hD_sub : D ⊆ Λ) (hDisj : Disjoint U D)
    (hsep_bdry : ∀ u ∈ U, ∀ v ∈ Λ, Adjacent u v → v ∈ U ∨ v ∈ D)
    (hD_eq_outer : ∀ u ∈ U, ∀ v : Site, Adjacent u v → v ∉ U → v ∈ D)
    (τ : Site → Bool) :
    assignmentMass (boxLaw β Λ 0 : Measure (Site → Bool)) (B ∪ D) τ =
      assignmentMass (boxLaw β Λ 0 : Measure (Site → Bool)) D τ *
        boxExpect β U (boundaryField β U (fun y => spin (τ y)))
          (fun σ => if ∀ x ∈ B, σ x = τ x then 1 else 0) := by
  classical
  have hBD_sub : B ∪ D ⊆ Λ := Finset.union_subset (hB_sub.trans hU_sub) hD_sub
  change assignmentMass (couplingLaw (coupling β) Λ 0 : Measure (Site → Bool)) (B ∪ D) τ =
    assignmentMass (couplingLaw (coupling β) Λ 0 : Measure (Site → Bool)) D τ * _
  rw [(assignmentMass_couplingLaw_eq_local (coupling β) Λ (B ∪ D) τ hBD_sub).1,
    (assignmentMass_couplingLaw_eq_local (coupling β) Λ D τ hD_sub).1]
  let p_U : Λ → Prop := fun u => u.1 ∈ U
  have hJ_symm : ∀ u v : Λ, coupling β u.1 v.1 = coupling β v.1 u.1 := fun u v => by
    have hadj : Adjacent u.1 v.1 ↔ Adjacent v.1 u.1 := by simp only [Adjacent, abs_sub_comm]
    simp only [coupling, hadj]
  -- Bijection `eU : {u : Λ // p_U u} ≃ U`.
  let eU : {u : Λ // p_U u} ≃ U :=
    { toFun := fun u => ⟨u.1.1, u.2⟩
      invFun := fun x => ⟨⟨x.1, hU_sub x.2⟩, x.2⟩
      left_inv := fun _ => by ext; rfl
      right_inv := fun _ => by ext; rfl }
  let eCfg : (U → Bool) ≃ ({u : Λ // p_U u} → Bool) :=
    Equiv.arrowCongr eU.symm (Equiv.refl Bool)
  -- For any exterior configuration `η : {u : Λ // ¬ p_U u} → Bool` agreeing with `τ` on `D`,
  -- the induced field on `{u : Λ // p_U u}` equals `boundaryField β U (spin ∘ τ)`.
  have hind_eq : ∀ (η : {u : Λ // ¬ p_U u} → Bool),
      (∀ x : Site, (hx : x ∈ D) → η ⟨⟨x, hD_sub hx⟩, Finset.disjoint_right.mp hDisj hx⟩ = τ x) →
      ∀ u : {u : Λ // p_U u},
        inducedField p_U (fun a b : Λ => coupling β a.1 b.1) (fun _ => 0) η u =
          boundaryField β U (fun y => spin (τ y)) u.1.1 := by
    intro η hη u
    unfold inducedField boundaryField
    simp only [zero_add, Finset.mul_sum]
    let S_nb : Finset {v : Λ // ¬ p_U v} := Finset.univ.filter fun v => Adjacent u.1.1 v.1.1
    have hLHS_sub :
        (∑ v : {v : Λ // ¬ p_U v}, coupling β u.1.1 v.1.1 * spin (η v)) =
        ∑ v ∈ S_nb, coupling β u.1.1 v.1.1 * spin (η v) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv => ?_
      have hna : ¬ Adjacent u.1.1 v.1.1 := by simpa [S_nb] using hv
      simp [coupling, hna]
    rw [hLHS_sub]
    refine Finset.sum_bij (fun (v : {v : Λ // ¬ p_U v}) _ => v.1.1) ?_ ?_ ?_ ?_
    · intro v hv
      have hadj : Adjacent u.1.1 v.1.1 := (Finset.mem_filter.mp hv).2
      refine Finset.mem_sdiff.mpr ⟨?_, v.2⟩
      exact (AppA1Local261GProof.mem_neighbours_iff_adjacent u.1.1 v.1.1).mpr hadj
    · intro v₁ _ v₂ _ heq; exact Subtype.ext (Subtype.ext heq)
    · intro y hy
      have ⟨hnb, hyU⟩ := Finset.mem_sdiff.mp hy
      have hadj : Adjacent u.1.1 y := (AppA1Local261GProof.mem_neighbours_iff_adjacent u.1.1 y).mp hnb
      have hyD : y ∈ D := hD_eq_outer u.1.1 u.2 y hadj hyU
      refine ⟨⟨⟨y, hD_sub hyD⟩, hyU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
    · intro v hv
      have hadj : Adjacent u.1.1 v.1.1 := (Finset.mem_filter.mp hv).2
      have hvD : v.1.1 ∈ D := hD_eq_outer u.1.1 u.2 v.1.1 hadj v.2
      have hv_eq : η v = τ v.1.1 := hη v.1.1 hvD
      simp [coupling, hadj, hv_eq]
  -- Apply `sum_weight_split` to both `B ∪ D` and `D`.
  let F_B : ({u : Λ // p_U u} → Bool) → ℝ := fun ξ =>
    if ∀ x : B, ξ ⟨⟨x.1, hU_sub (hB_sub x.2)⟩, hB_sub x.2⟩ = τ x.1 then 1 else 0
  let G_D : ({u : Λ // ¬ p_U u} → Bool) → ℝ := fun η =>
    if ∀ x : Site, (hx : x ∈ D) → η ⟨⟨x, hD_sub hx⟩, Finset.disjoint_right.mp hDisj hx⟩ = τ x then 1 else 0
  have hBD_fn : ∀ σ : Λ → Bool,
      (if ∀ x ∈ B ∪ D, extend Λ σ x = τ x then (1 : ℝ) else 0) =
      F_B (fun u => σ u.1) * G_D (fun u => σ u.1) := by
    intro σ
    dsimp [F_B, G_D]
    have hiff_B : (∀ x : B, σ ⟨x.1, hU_sub (hB_sub x.2)⟩ = τ x.1) ↔ (∀ x ∈ B, extend Λ σ x = τ x) := by
      constructor
      · intro h x hx; simpa [extend, hU_sub (hB_sub hx)] using h ⟨x, hx⟩
      · intro h ⟨x, hx⟩; simpa [extend, hU_sub (hB_sub hx)] using h x hx
    have hiff_D : (∀ x : Site, (hx : x ∈ D) → σ ⟨x, hD_sub hx⟩ = τ x) ↔ (∀ x ∈ D, extend Λ σ x = τ x) := by
      constructor
      · intro h x hx; simpa [extend, hD_sub hx] using h x hx
      · intro h x hx; simpa [extend, hD_sub hx] using h x hx
    have hiff_BD : (∀ x ∈ B ∪ D, extend Λ σ x = τ x) ↔
        ((∀ x ∈ B, extend Λ σ x = τ x) ∧ (∀ x ∈ D, extend Λ σ x = τ x)) := by
      simp [Finset.mem_union, or_imp, forall_and]
    by_cases h1 : ∀ x ∈ B, extend Λ σ x = τ x <;>
      by_cases h2 : ∀ x ∈ D, extend Λ σ x = τ x
    · have hB1 := hiff_B.mpr h1; have hD1 := hiff_D.mpr h2; have hBD1 := hiff_BD.mpr ⟨h1, h2⟩
      rw [if_pos hBD1, if_pos hB1, if_pos hD1, mul_one]
    · have hD0 : ¬ (∀ x : Site, (hx : x ∈ D) → σ ⟨x, hD_sub hx⟩ = τ x) := fun h => h2 (hiff_D.mp h)
      have hBD0 : ¬ (∀ x ∈ B ∪ D, extend Λ σ x = τ x) := fun h => h2 (hiff_BD.mp h).2
      rw [if_neg hBD0, if_neg hD0, mul_zero]
    · have hB0 : ¬ (∀ x : B, σ ⟨x.1, hU_sub (hB_sub x.2)⟩ = τ x.1) := fun h => h1 (hiff_B.mp h)
      have hBD0 : ¬ (∀ x ∈ B ∪ D, extend Λ σ x = τ x) := fun h => h1 (hiff_BD.mp h).1
      rw [if_neg hBD0, if_neg hB0, zero_mul]
    · have hB0 : ¬ (∀ x : B, σ ⟨x.1, hU_sub (hB_sub x.2)⟩ = τ x.1) := fun h => h1 (hiff_B.mp h)
      have hBD0 : ¬ (∀ x ∈ B ∪ D, extend Λ σ x = τ x) := fun h => h1 (hiff_BD.mp h).1
      rw [if_neg hBD0, if_neg hB0, zero_mul]
  have hD_fn : ∀ σ : Λ → Bool,
      (if ∀ x ∈ D, extend Λ σ x = τ x then (1 : ℝ) else 0) =
      1 * G_D (fun u => σ u.1) := by
    intro σ; rw [one_mul]; dsimp [G_D]
    have hiff_D : (∀ x : Site, (hx : x ∈ D) → σ ⟨x, hD_sub hx⟩ = τ x) ↔ (∀ x ∈ D, extend Λ σ x = τ x) := by
      constructor
      · intro h x hx; simpa [extend, hD_sub hx] using h x hx
      · intro h x hx; simpa [extend, hD_sub hx] using h x hx
    by_cases h2 : ∀ x ∈ D, extend Λ σ x = τ x
    · rw [if_pos h2, if_pos (hiff_D.mpr h2)]
    · have hD0 : ¬ (∀ x : Site, (hx : x ∈ D) → σ ⟨x, hD_sub hx⟩ = τ x) := fun h => h2 (hiff_D.mp h)
      rw [if_neg h2, if_neg hD0]
  have hnum_in : ∀ (η : {u : Λ // ¬ p_U u} → Bool),
      (∀ x : Site, (hx : x ∈ D) → η ⟨⟨x, hD_sub hx⟩, Finset.disjoint_right.mp hDisj hx⟩ = τ x) →
      (∑ ξ : {u : Λ // p_U u} → Bool,
        weight (fun a b : {u : Λ // p_U u} => coupling β a.1.1 b.1.1)
          (inducedField p_U (fun a b : Λ => coupling β a.1 b.1) (fun _ => 0) η) ξ * F_B ξ) =
      (∑ ξ : {u : Λ // p_U u} → Bool,
        weight (fun a b : {u : Λ // p_U u} => coupling β a.1.1 b.1.1)
          (inducedField p_U (fun a b : Λ => coupling β a.1 b.1) (fun _ => 0) η) ξ) *
        boxExpect β U (boundaryField β U (fun y => spin (τ y)))
          (fun σ => if ∀ x ∈ B, σ x = τ x then 1 else 0) := by
    intro η hη
    have hw_eq : ∀ ξ : U → Bool,
        weight (fun a b : {u : Λ // p_U u} => coupling β a.1.1 b.1.1)
          (inducedField p_U (fun a b : Λ => coupling β a.1 b.1) (fun _ => 0) η) (eCfg ξ) =
        weight (fun a b : U => coupling β a.1 b.1)
          (fun a : U => boundaryField β U (fun y => spin (τ y)) a.1) ξ := by
      intro ξ
      unfold weight interaction
      congr 1; congr 1
      · congr 1
        rw [← Equiv.sum_comp eU.symm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Equiv.sum_comp eU.symm]
        refine Finset.sum_congr rfl fun b _ => ?_
        have ha : eCfg ξ (eU.symm a) = ξ a := by simp [eCfg]
        have hb : eCfg ξ (eU.symm b) = ξ b := by simp [eCfg]
        rw [ha, hb]; rfl
      · rw [← Equiv.sum_comp eU.symm]
        refine Finset.sum_congr rfl fun a _ => ?_
        have ha : eCfg ξ (eU.symm a) = ξ a := by simp [eCfg]
        rw [ha, hind_eq η hη (eU.symm a)]; rfl
    have hFB_eq : ∀ ξ : U → Bool,
        F_B (eCfg ξ) = (if ∀ x ∈ B, extend U ξ x = τ x then (1 : ℝ) else 0) := by
      intro ξ
      dsimp [F_B]
      have hiff : (∀ x : B, eCfg ξ ⟨⟨x.1, hU_sub (hB_sub x.2)⟩, hB_sub x.2⟩ = τ x.1) ↔
          (∀ x ∈ B, extend U ξ x = τ x) := by
        constructor
        · intro h x hx
          have h1 := h ⟨x, hx⟩
          have h2 : eCfg ξ ⟨⟨x, hU_sub (hB_sub hx)⟩, hB_sub hx⟩ = ξ ⟨x, hB_sub hx⟩ := by
            simp [eCfg, eU]
          rw [h2] at h1; simp [extend, hB_sub hx, h1]
        · intro h ⟨x, hx⟩
          have h1 := h x hx
          have h2 : eCfg ξ ⟨⟨x, hU_sub (hB_sub hx)⟩, hB_sub hx⟩ = ξ ⟨x, hB_sub hx⟩ := by
            simp [eCfg, eU]
          rw [h2]; simpa [extend, hB_sub hx] using h1
      simp only [hiff]
    rw [← Equiv.sum_comp eCfg, ← Equiv.sum_comp eCfg]
    simp_rw [hw_eq, hFB_eq]
    unfold boxExpect gibbsMean
    have hZU := partitionFn_pos (fun a b : U => coupling β a.1 b.1)
      (fun a : U => boundaryField β U (fun y => spin (τ y)) a.1)
    change _ = partitionFn _ _ * (_ / partitionFn _ _)
    rw [mul_div_cancel₀ _ hZU.ne']
  unfold gibbsMean
  rw [div_mul_eq_mul_div]
  congr 1
  simp_rw [hBD_fn, hD_fn]
  rw [sum_weight_split p_U _ hJ_symm (fun _ => 0) F_B G_D,
    sum_weight_split p_U _ hJ_symm (fun _ => 0) (fun _ => 1) G_D, Finset.sum_mul]
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases hη : ∀ x : Site, (hx : x ∈ D) → η ⟨⟨x, hD_sub hx⟩, Finset.disjoint_right.mp hDisj hx⟩ = τ x
  · have hG1 : G_D η = 1 := if_pos hη
    simp only [hG1, mul_one, hnum_in η hη]
    ring
  · have hG0 : G_D η = 0 := if_neg hη
    simp [hG0]

private lemma assignmentMass_fieldState_pos {β : ℝ}
    (hfree : Tendsto (fun n : ℕ => boxLaw β (cube n) 0) atTop (𝓝 (fieldState β 0)))
    (S : Finset Site) (τ : Site → Bool) :
    0 < assignmentMass (fieldState β 0 : Measure (Site → Bool)) S τ := by
  classical
  -- Take a uniform lower bound on `assignmentMass (boxLaw β (cube n) 0) S τ` for all large `n`:
  -- condition on `cube n \ S`, where every configuration on `S` has Hamiltonian within `±M`.
  let R₀ : ℕ := S.sup supNorm + 2
  let M : ℝ := (S.card : ℝ) * (41 * |β| + 1)
  have hM_nn : 0 ≤ M := by positivity
  let c₀ : ℝ := Real.exp (-(2 * M)) / (2 : ℝ) ^ S.card
  have hc₀_pos : 0 < c₀ := by positivity
  suffices hlb : ∀ᶠ n : ℕ in atTop,
      c₀ ≤ assignmentMass (boxLaw β (cube n) 0 : Measure (Site → Bool)) S τ by
    exact lt_of_lt_of_le hc₀_pos (ge_of_tendsto (tendsto_assignmentMass_boxLaw hfree S τ) hlb)
  refine Filter.eventually_atTop.mpr ⟨R₀, fun n hn => ?_⟩
  have hS_sub : S ⊆ cube n := fun x hx =>
    mem_cube_iff_supNorm_a7.mpr ((Finset.le_sup hx).trans (by dsimp [R₀] at hn; omega))
  -- Wait: use `boxLaw_markov_openCube` with `U = S`, `B = S`, `D = outerBoundary S`!
  let D := outerBoundary S
  have hD_sub : D ⊆ cube n := by
    intro y hy
    have ⟨hbi, _⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨x, hxS, hxy⟩ := Finset.mem_biUnion.mp hbi
    have hadj := (AppA1Local261GProof.mem_neighbours_iff_adjacent x y).mp hxy
    have hxs : supNorm x ≤ S.sup supNorm := Finset.le_sup hxS
    have htri : supNorm y ≤ supNorm x + 1 := by
      unfold supNorm
      refine Finset.sup_le fun i _ => ?_
      have h1 : (x i).natAbs ≤ supNorm x :=
        Finset.le_sup (f := fun j : Fin 3 => (x j).natAbs) (Finset.mem_univ i)
      have hsum : ∑ j : Fin 3, |x j - y j| = 1 := hadj
      have h2 : |x i - y i| ≤ 1 :=
        (Finset.single_le_sum (f := fun j : Fin 3 => |x j - y j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans_eq hsum
      obtain ⟨h2a, h2b⟩ := abs_le.mp h2
      have hyx : y i = x i + (y i - x i) := by ring
      rw [hyx]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add h1 (by omega))
    exact mem_cube_iff_supNorm_a7.mpr (by dsimp [R₀] at hn; omega)
  have hDisj : Disjoint S D := Finset.disjoint_sdiff
  -- Bound `boxExpect β S (boundaryField β S (spin ∘ η)) (1_{S = τ}) ≥ c₀` for ALL `η : Site → Bool`.
  have hbox_lb : ∀ (η : Site → Bool),
      c₀ ≤ boxExpect β S (boundaryField β S (fun y => spin (η y)))
        (fun σ => if ∀ x ∈ S, σ x = τ x then 1 else 0) := by
    intro η
    unfold boxExpect gibbsMean partitionFn
    have hham_bd : ∀ σ : S → Bool,
        |interaction (fun u v : S => coupling β u.1 v.1)
          (fun u : S => boundaryField β S (fun y => spin (η y)) u.1) σ| ≤ M := by
      intro σ
      unfold interaction
      have h1 : |(1 / 2 : ℝ) * ∑ u : S, ∑ v : S, coupling β u.1 v.1 * (spin (σ u) * spin (σ v))| ≤
          (1 / 2 : ℝ) * ((S.card : ℝ) * (27 * |β|)) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ u : S, |∑ v : S, coupling β u.1 v.1 * (spin (σ u) * spin (σ v))|
            ≤ ∑ _u : S, (27 * |β|) := Finset.sum_le_sum fun u _ => by
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              have hsub : (∑ v : S, |coupling β u.1 v.1 * (spin (σ u) * spin (σ v))|) ≤
                  ∑ v ∈ neighbours u.1, |β| := by
                have hfilt : (∑ v : S, |coupling β u.1 v.1 * (spin (σ u) * spin (σ v))|) =
                    ∑ v ∈ Finset.univ.filter (fun v : S => Adjacent u.1 v.1), |β| := by
                  rw [Finset.sum_filter]
                  refine Finset.sum_congr rfl fun v _ => ?_
                  unfold coupling
                  by_cases hadj : Adjacent u.1 v.1
                  · have hs1 : |spin (σ u)| = 1 := by cases σ u <;> norm_num [spin]
                    have hs2 : |spin (σ v)| = 1 := by cases σ v <;> norm_num [spin]
                    simp [hadj, abs_mul, hs1, hs2]
                  · simp [hadj]
                rw [hfilt]
                have hle_card : (Finset.univ.filter (fun v : S => Adjacent u.1 v.1)).card ≤
                    (neighbours u.1).card := by
                  refine Finset.card_le_card_of_injOn Subtype.val (fun v hv => ?_)
                    (fun v₁ _ v₂ _ h => Subtype.ext h)
                  exact (AppA1Local261GProof.mem_neighbours_iff_adjacent u.1 v.1).mpr
                    (Finset.mem_filter.mp hv).2
                rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle_card) (abs_nonneg β)
              have hnb_card : (neighbours u.1).card ≤ 27 := card_neighbours_le_27 u.1
              calc ∑ v : S, |coupling β u.1 v.1 * (spin (σ u) * spin (σ v))|
                  ≤ ∑ _v ∈ neighbours u.1, |β| := hsub
                _ = ((neighbours u.1).card : ℝ) * |β| := by rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ 27 * |β| := mul_le_mul_of_nonneg_right (by exact_mod_cast hnb_card) (abs_nonneg β)
          _ = (S.card : ℝ) * (27 * |β|) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      have h2 : |∑ u : S, boundaryField β S (fun y => spin (η y)) u.1 * spin (σ u)| ≤
          (S.card : ℝ) * (27 * |β|) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ u : S, |boundaryField β S (fun y => spin (η y)) u.1 * spin (σ u)|
            ≤ ∑ _u : S, (27 * |β|) := Finset.sum_le_sum fun u _ => by
              rw [abs_mul, show |spin (σ u)| = 1 by cases σ u <;> norm_num [spin], mul_one]
              unfold boundaryField
              rw [abs_mul]
              have hsum_nb : |∑ y ∈ neighbours u.1 \ S, spin (η y)| ≤ 27 := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                have hs : ∀ y ∈ neighbours u.1 \ S, |spin (η y)| = 1 := fun y _ => by
                  cases η y <;> norm_num [spin]
                rw [Finset.sum_congr rfl hs, Finset.sum_const, nsmul_eq_mul, mul_one]
                have hnb_card : (neighbours u.1 \ S).card ≤ 27 :=
                  (Finset.card_le_card Finset.sdiff_subset).trans (card_neighbours_le_27 u.1)
                exact_mod_cast hnb_card
              calc |β| * |∑ y ∈ neighbours u.1 \ S, spin (η y)|
                  ≤ |β| * 27 := mul_le_mul_of_nonneg_left hsum_nb (abs_nonneg β)
                _ = 27 * |β| := mul_comm _ _
          _ = (S.card : ℝ) * (27 * |β|) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      have htri := abs_add_le ((1 / 2 : ℝ) * ∑ u : S, ∑ v : S, coupling β u.1 v.1 * (spin (σ u) * spin (σ v)))
        (∑ u : S, boundaryField β S (fun y => spin (η y)) u.1 * spin (σ u))
      have hcard_nn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
      have habs_nn : (0 : ℝ) ≤ |β| := abs_nonneg β
      calc |(1 / 2 : ℝ) * ∑ u : S, ∑ v : S, coupling β u.1 v.1 * (spin (σ u) * spin (σ v)) +
            ∑ u : S, boundaryField β S (fun y => spin (η y)) u.1 * spin (σ u)|
          ≤ |(1 / 2 : ℝ) * ∑ u : S, ∑ v : S, coupling β u.1 v.1 * (spin (σ u) * spin (σ v))| +
            |∑ u : S, boundaryField β S (fun y => spin (η y)) u.1 * spin (σ u)| := htri
        _ ≤ (1 / 2 : ℝ) * ((S.card : ℝ) * (27 * |β|)) + (S.card : ℝ) * (27 * |β|) := add_le_add h1 h2
        _ ≤ M := by dsimp [M]; nlinarith
    let σ₀ : S → Bool := fun x => τ x.1
    have hnum_ge : Real.exp (-M) ≤
        ∑ σ : S → Bool, weight (fun u v : S => coupling β u.1 v.1)
          (fun u : S => boundaryField β S (fun y => spin (η y)) u.1) σ *
          (if ∀ x ∈ S, extend S σ x = τ x then 1 else 0) := by
      have hmem := Finset.single_le_sum
        (f := fun σ : S → Bool => weight (fun u v : S => coupling β u.1 v.1)
          (fun u : S => boundaryField β S (fun y => spin (η y)) u.1) σ *
          (if ∀ x ∈ S, extend S σ x = τ x then 1 else 0))
        (fun σ _ => mul_nonneg (weight_pos _ _ σ).le (by split_ifs <;> positivity))
        (Finset.mem_univ σ₀)
      have hcond : ∀ x ∈ S, extend S σ₀ x = τ x := fun x hx => by simp [extend, hx, σ₀]
      rw [if_pos hcond, mul_one] at hmem
      refine (Real.exp_le_exp.mpr (abs_le.mp (hham_bd σ₀)).1).trans hmem
    have hden_le :
        (∑ σ : S → Bool, weight (fun u v : S => coupling β u.1 v.1)
          (fun u : S => boundaryField β S (fun y => spin (η y)) u.1) σ) ≤
        (2 : ℝ) ^ S.card * Real.exp M := by
      calc ∑ σ : S → Bool, weight (fun u v : S => coupling β u.1 v.1)
              (fun u : S => boundaryField β S (fun y => spin (η y)) u.1) σ
          ≤ ∑ _σ : S → Bool, Real.exp M := Finset.sum_le_sum fun σ _ =>
            Real.exp_le_exp.mpr (abs_le.mp (hham_bd σ)).2
        _ = (Fintype.card (S → Bool) : ℝ) * Real.exp M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (2 : ℝ) ^ S.card * Real.exp M := by simp [Fintype.card_fun, Fintype.card_coe]
    have hden_pos : 0 < ∑ σ : S → Bool, weight (fun u v : S => coupling β u.1 v.1)
        (fun u : S => boundaryField β S (fun y => spin (η y)) u.1) σ :=
      partitionFn_pos _ _
    have hexp_eq : Real.exp (-(2 * M)) / (2 : ℝ) ^ S.card = Real.exp (-M) / ((2 : ℝ) ^ S.card * Real.exp M) := by
      rw [show -(2 * M) = -M + (-M) by ring, Real.exp_add, Real.exp_neg]
      field_simp [(Real.exp_pos M).ne', (pow_pos (by norm_num : (0 : ℝ) < 2) S.card).ne']
    calc c₀ = Real.exp (-M) / ((2 : ℝ) ^ S.card * Real.exp M) := hexp_eq
      _ ≤ Real.exp (-M) / (∑ σ : S → Bool, weight _ _ σ) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le hden_pos hden_le
      _ ≤ _ := div_le_div_of_nonneg_right hnum_ge hden_pos.le
  -- Sum over all assignments `η : D → Bool` using `boxLaw_markov_openCube`.
  have hsum_D :
      assignmentMass (boxLaw β (cube n) 0 : Measure (Site → Bool)) S τ =
      ∑ η : D → Bool,
        assignmentMass (boxLaw β (cube n) 0 : Measure (Site → Bool)) (S ∪ D)
          (fun x => if hx : x ∈ D then η ⟨x, hx⟩ else τ x) := by
    change assignmentMass (couplingLaw (coupling β) (cube n) 0 : Measure (Site → Bool)) S τ = _
    rw [(assignmentMass_couplingLaw_eq_local (coupling β) (cube n) S τ hS_sub).1]
    have hterm : ∀ η : D → Bool,
        assignmentMass (boxLaw β (cube n) 0 : Measure (Site → Bool)) (S ∪ D)
          (fun x => if hx : x ∈ D then η ⟨x, hx⟩ else τ x) =
        gibbsMean (fun u v : cube n => coupling β u.1 v.1) (fun _ => 0)
          (fun σ => if (∀ x ∈ S, extend (cube n) σ x = τ x) ∧ (∀ x : D, extend (cube n) σ x.1 = η x) then 1 else 0) := by
      intro η
      change assignmentMass (couplingLaw (coupling β) (cube n) 0 : Measure (Site → Bool)) (S ∪ D) _ = _
      rw [(assignmentMass_couplingLaw_eq_local (coupling β) (cube n) (S ∪ D) _
        (Finset.union_subset hS_sub hD_sub)).1]
      congr 1; funext σ
      have hiff : (∀ x ∈ S ∪ D, extend (cube n) σ x = if hx : x ∈ D then η ⟨x, hx⟩ else τ x) ↔
          ((∀ x ∈ S, extend (cube n) σ x = τ x) ∧ (∀ x : D, extend (cube n) σ x.1 = η x)) := by
        simp only [Finset.mem_union, or_imp, forall_and]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun x hx => ?_, fun ⟨x, hx⟩ => ?_⟩
          · have hxD : x ∉ D := Finset.disjoint_left.mp hDisj hx
            simpa [hxD] using h1 x hx
          · simpa [hx] using h2 x hx
        · rintro ⟨h1, h2⟩
          refine ⟨fun x hx => ?_, fun x hx => ?_⟩
          · have hxD : x ∉ D := Finset.disjoint_left.mp hDisj hx
            simpa [hxD] using h1 x hx
          · simpa [hx] using h2 ⟨x, hx⟩
      by_cases hc : (∀ x ∈ S, extend (cube n) σ x = τ x) ∧ (∀ x : D, extend (cube n) σ x.1 = η x)
      · rw [if_pos (hiff.mpr hc), if_pos hc]
      · have hnc : ¬ (∀ x ∈ S ∪ D, extend (cube n) σ x = if hx : x ∈ D then η ⟨x, hx⟩ else τ x) :=
          fun h => hc (hiff.mp h)
        rw [if_neg hnc, if_neg hc]
    simp_rw [hterm]
    unfold gibbsMean
    rw [← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    let η₀ : D → Bool := fun x => extend (cube n) σ x.1
    rw [Finset.sum_eq_single η₀ (fun η _ hne => by
        have hnot : ¬ ((∀ x ∈ S, extend (cube n) σ x = τ x) ∧ (∀ x : D, extend (cube n) σ x.1 = η x)) :=
          fun h => hne (funext fun x => (h.2 x).symm)
        dsimp only; rw [if_neg hnot]) (fun h => absurd (Finset.mem_univ _) h)]
    have hmatch : ∀ x : D, extend (cube n) σ x.1 = η₀ x := fun _ => rfl
    dsimp only
    by_cases hS : ∀ x ∈ S, extend (cube n) σ x = τ x
    · rw [if_pos hS, if_pos ⟨hS, hmatch⟩]
    · rw [if_neg hS, if_neg (fun h => hS h.1)]
  have hsum_D_one :
      (∑ η : D → Bool,
        assignmentMass (boxLaw β (cube n) 0 : Measure (Site → Bool)) D
          (fun x => if hx : x ∈ D then η ⟨x, hx⟩ else τ x)) = 1 := by
    have hterm : ∀ η : D → Bool,
        assignmentMass (boxLaw β (cube n) 0 : Measure (Site → Bool)) D
          (fun x => if hx : x ∈ D then η ⟨x, hx⟩ else τ x) =
        gibbsMean (fun u v : cube n => coupling β u.1 v.1) (fun _ => 0)
          (fun σ => if ∀ x : D, extend (cube n) σ x.1 = η x then 1 else 0) := by
      intro η
      change assignmentMass (couplingLaw (coupling β) (cube n) 0 : Measure (Site → Bool)) D _ = _
      rw [(assignmentMass_couplingLaw_eq_local (coupling β) (cube n) D _ hD_sub).1]
      congr 1; funext σ
      have hiff : (∀ x ∈ D, extend (cube n) σ x = if hx : x ∈ D then η ⟨x, hx⟩ else τ x) ↔
          (∀ x : D, extend (cube n) σ x.1 = η x) := by
        constructor
        · intro h ⟨x, hx⟩; simpa [hx] using h x hx
        · intro h x hx; simpa [hx] using h ⟨x, hx⟩
      by_cases hc : ∀ x : D, extend (cube n) σ x.1 = η x
      · rw [if_pos (hiff.mpr hc), if_pos hc]
      · have hnc : ¬ (∀ x ∈ D, extend (cube n) σ x = if hx : x ∈ D then η ⟨x, hx⟩ else τ x) :=
          fun h => hc (hiff.mp h)
        rw [if_neg hnc, if_neg hc]
    simp_rw [hterm]
    unfold gibbsMean
    rw [← Finset.sum_div]
    have hswap : (∑ η : D → Bool, ∑ σ : cube n → Bool,
        weight (fun u v : cube n => coupling β u.1 v.1) (fun _ => 0) σ *
          (if ∀ x : D, extend (cube n) σ x.1 = η x then 1 else 0)) =
        partitionFn (fun u v : cube n => coupling β u.1 v.1) (fun _ => 0) := by
      rw [Finset.sum_comm]
      unfold partitionFn
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Finset.mul_sum]
      let η₀ : D → Bool := fun x => extend (cube n) σ x.1
      rw [Finset.sum_eq_single η₀ (fun η _ hne => by
          have hnot : ¬ ∀ x : D, extend (cube n) σ x.1 = η x := fun h => hne (funext fun x => (h x).symm)
          rw [if_neg hnot]) (fun h => absurd (Finset.mem_univ _) h)]
      have hmatch : ∀ x : D, extend (cube n) σ x.1 = η₀ x := fun _ => rfl
      rw [if_pos hmatch, mul_one]
    rw [hswap, div_self (partitionFn_pos _ _).ne']
  rw [hsum_D]
  have hsep : ∀ u ∈ S, ∀ v ∈ cube n, Adjacent u v → v ∈ S ∨ v ∈ D := fun u hu v _ hadj => by
    by_cases hv : v ∈ S
    · exact Or.inl hv
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨u, hu,
        (AppA1Local261GProof.mem_neighbours_iff_adjacent u v).mpr hadj⟩, hv⟩)
  have hD_out : ∀ u ∈ S, ∀ v : Site, Adjacent u v → v ∉ S → v ∈ D := fun u hu v hadj hv =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨u, hu,
      (AppA1Local261GProof.mem_neighbours_iff_adjacent u v).mpr hadj⟩, hv⟩
  calc c₀ = ∑ η : D → Bool,
          assignmentMass (boxLaw β (cube n) 0 : Measure (Site → Bool)) D
            (fun x => if hx : x ∈ D then η ⟨x, hx⟩ else τ x) * c₀ := by
        rw [← Finset.sum_mul, hsum_D_one, one_mul]
    _ ≤ ∑ η : D → Bool,
          assignmentMass (boxLaw β (cube n) 0 : Measure (Site → Bool)) (S ∪ D)
            (fun x => if hx : x ∈ D then η ⟨x, hx⟩ else τ x) := by
        refine Finset.sum_le_sum fun η _ => ?_
        let τ_η : Site → Bool := fun x => if hx : x ∈ D then η ⟨x, hx⟩ else τ x
        rw [boxLaw_markov_openCube (subset_refl S) hS_sub hD_sub hDisj hsep hD_out τ_η]
        have hbox_eq : boxExpect β S (boundaryField β S (fun y => spin (τ_η y)))
            (fun σ => if ∀ x ∈ S, σ x = τ_η x then 1 else 0) =
            boxExpect β S (boundaryField β S (fun y => spin (τ_η y)))
              (fun σ => if ∀ x ∈ S, σ x = τ x then 1 else 0) := by
          congr 1; funext σ
          have hiff : (∀ x ∈ S, σ x = τ_η x) ↔ (∀ x ∈ S, σ x = τ x) :=
            forall_congr' fun x => imp_congr_right fun hx => by
              simp [τ_η, Finset.disjoint_left.mp hDisj hx]
          simp only [hiff]
        rw [hbox_eq]
        exact mul_le_mul_of_nonneg_left (hbox_lb τ_η)
          ((assignmentMass_couplingLaw_eq_local (coupling β) (cube n) D τ_η hD_sub).2.le)

/-- Infinite-volume Markov factorization on `fieldState β 0` obtained by passing `boxLaw_markov_openCube`
to the limit `n → ∞`. -/
private lemma fieldState_markov_openCube {β : ℝ}
    (hfree : Tendsto (fun n : ℕ => boxLaw β (cube n) 0) atTop (𝓝 (fieldState β 0)))
    {U B D : Finset Site} (hB_sub : B ⊆ U) (hDisj : Disjoint U D)
    (hD_eq_outer : ∀ u ∈ U, ∀ v : Site, Adjacent u v → v ∉ U → v ∈ D)
    (τ : Site → Bool) :
    assignmentMass (fieldState β 0 : Measure (Site → Bool)) (B ∪ D) τ =
      assignmentMass (fieldState β 0 : Measure (Site → Bool)) D τ *
        boxExpect β U (boundaryField β U (fun y => spin (τ y)))
          (fun σ => if ∀ x ∈ B, σ x = τ x then 1 else 0) := by
  have ht1 := tendsto_assignmentMass_boxLaw hfree (B ∪ D) τ
  have ht2 := (tendsto_assignmentMass_boxLaw hfree D τ).mul_const
    (boxExpect β U (boundaryField β U (fun y => spin (τ y)))
      (fun σ => if ∀ x ∈ B, σ x = τ x then 1 else 0))
  refine tendsto_nhds_unique ht1 (ht2.congr' ?_)
  let M₀ : ℕ := max (U.sup supNorm) (D.sup supNorm)
  refine Filter.eventually_atTop.mpr ⟨M₀, fun n hn => ?_⟩
  have hU_sub : U ⊆ cube n := fun x hx =>
    mem_cube_iff_supNorm_a7.mpr ((Finset.le_sup hx).trans ((le_max_left _ _).trans hn))
  have hD_sub : D ⊆ cube n := fun x hx =>
    mem_cube_iff_supNorm_a7.mpr ((Finset.le_sup hx).trans ((le_max_right _ _).trans hn))
  have hsep : ∀ u ∈ U, ∀ v ∈ cube n, Adjacent u v → v ∈ U ∨ v ∈ D := fun u hu v _ hadj => by
    by_cases hv : v ∈ U
    · exact Or.inl hv
    · exact Or.inr (hD_eq_outer u hu v hadj hv)
  exact (boxLaw_markov_openCube hB_sub hU_sub hD_sub hDisj hsep hD_eq_outer τ).symm

/-! ### 2. Main Theorem: `Q_{3r}(z)` Marginal Density Transfer (`Lemma A.7`) -/

set_option maxHeartbeats 1600000 in
/-- **Discharge of the `Q_{3r}(z)` Marginal Density Clause in `hot_crit_3pt_and_ordered_3r_density`:**
For any `F` homogeneous in `Q_{C₂ r}(z)` (`1 ≤ r`, `4 ≤ C₂`, `C₂ r ≤ cstar N`), the Radon–Nikodym
density `D` of `F` on `Q_{3r}(z)` with respect to `μ = couplingState (coupling β)` depends only on
the boundary `closedCube z (3 * r) \ openCube z (3 * r)` and satisfies
`|D τ - 1| ≤ C_dens * √(criticalA (C₂ * r) / criticalA (3 * r))` for all `τ`. -/
theorem a7_marginal_density_of_local {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) :
    ∃ cstar C_dens : ℝ, 0 < cstar ∧ 0 < C_dens ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        let N := firstExcessScale β δ
        let μ : Measure (Site → Bool) := (couplingState (coupling β) : Measure (Site → Bool))
        ∀ (z : Site) (r C₂ : ℕ),
          1 ≤ r → 4 ≤ C₂ → ((C₂ * r : ℕ) : ℝ) ≤ cstar * (N : ℝ) →
          ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V) (ι : Site → Option V),
            IsHomogeneousInCube F ι β z (C₂ * r) →
            ∃ D : (Site → Bool) → ℝ,
              (∀ τ₁ τ₂ : Site → Bool,
                (∀ x ∈ closedCube z (3 * r) \ openCube z (3 * r), τ₁ x = τ₂ x) →
                D τ₁ = D τ₂) ∧
              (∀ Φ : (Site → Bool) → ℝ,
                (∀ τ₁ τ₂ : Site → Bool, (∀ x ∈ closedCube z (3 * r), τ₁ x = τ₂ x) →
                  Φ τ₁ = Φ τ₂) →
                F.expect (fun σ => Φ (AppA1Local261GProof.pullConfig ι σ)) =
                  ∫ τ, Φ τ * D τ ∂μ) ∧
              (∀ τ : Site → Bool,
                |D τ - 1| ≤ C_dens * √(criticalA (C₂ * r) / criticalA (3 * r))) := by
  classical
  obtain ⟨cstar_loc, c_loc, C_loc, hcstar_loc, _hc_loc, hC_loc, hloc_ev⟩ := h.upstream.local_est.exists_cstar
  obtain ⟨cstar_sep, hcstar_sep, hsep_all⟩ := h.upstream.local_est.exists_sep_bound
  obtain ⟨C_sep, hC_sep, hsep_ev⟩ := hsep_all (1 / 3) 2 (by norm_num) two_pos
  let pMinus : ℝ := (1 + 2 * Δ) / 2
  let pPlus : ℝ := (2 * Δ + 3 / 2) / 2
  obtain ⟨cA, CA, hcA, hCA, -, hA_pow⟩ := h.critical.critical_pair_bounds pMinus pPlus
    (by dsimp [pMinus]; linarith [h.critical.delta_gt])
    (by dsimp [pMinus]; linarith [h.critical.delta_gt])
    (by dsimp [pPlus]; linarith [h.critical.delta_lt])
    (by dsimp [pPlus]; linarith [h.critical.delta_lt])
  let C_mid : ℝ := max 4 C_loc
  have hCmid_pos : 0 < C_mid := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let C_small : ℝ := (Real.exp C_sep + 1) * √(CA * C_mid ^ pPlus)
  let C_dens : ℝ := max C_loc C_small
  have hCdens_pos : 0 < C_dens := lt_of_lt_of_le hC_loc (le_max_left _ _)
  refine ⟨min cstar_loc cstar_sep, C_dens, lt_min hcstar_loc hcstar_sep, hCdens_pos, ?_⟩
  filter_upwards [hloc_ev, hsep_ev, h.upstream.free_state_exists, eventually_mem_nhdsWithin] with β hlocβ hsepβ hfreeβ hβ_gt
  intro N μ z r C₂ hr1 hC₂ hC2r_N V _ _ F ι hHom
  have hμ_eq : μ = (fieldState β 0 : Measure (Site → Bool)) := rfl
  let B := closedCube z (3 * r)
  let U_in := openCube z (3 * r)
  let bdryB := B \ U_in
  let R_out : ℕ := C₂ * r
  let U_out := openCube z R_out
  let bdryOut := closedCube z R_out \ U_out
  have hR_out_ge : 4 ≤ R_out := by dsimp [R_out]; nlinarith
  have hB_sub_Uout : B ⊆ U_out := fun x hx => by
    rw [mem_openCube_iff_supDist_lt]
    have hle : supDist x z ≤ 3 * r := by
      simp only [B, closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hx
      unfold supDist supNorm; refine Finset.sup_le fun i _ => ?_
      have := hx i; simp only [Pi.sub_apply]; omega
    dsimp [R_out]; nlinarith
  have hUin_sub_B : U_in ⊆ B := fun x hx =>
    AppA1Local261GProof.mem_closedCube_of_supDist_le (((mem_openCube_iff_supDist_lt z x (3 * r)).mp hx).le)
  have hUout_sub_pred : U_out ⊆ closedCube z (R_out - 1) := fun x hx => by
    have hlt := (mem_openCube_iff_supDist_lt z x R_out).mp hx
    exact AppA1Local261GProof.mem_closedCube_of_supDist_le (by omega)
  have hUin_sub_pred : U_in ⊆ closedCube z (R_out - 1) :=
    (hUin_sub_B.trans hB_sub_Uout).trans hUout_sub_pred
  -- Define `D τ = P_F(B = τ) / P_μ(B = τ)`.
  let PF (S : Finset Site) (τ : Site → Bool) : ℝ :=
    F.expect (fun σ => if ∀ x ∈ S, AppA1Local261GProof.pullConfig ι σ x = τ x then 1 else 0)
  let D : (Site → Bool) → ℝ := fun τ => PF B τ / assignmentMass μ B τ
  refine ⟨D, ?_, ?_, ?_⟩
  · -- Property 1: `D τ` depends only on `bdryB = closedCube z (3 * r) \ openCube z (3 * r)`.
    -- By Markov on `U_in`, both `PF B τ` and `assignmentMass μ B τ` factor as
    -- `(marginal on bdryB) * boxExpect β U_in (boundaryField β U_in (spin ∘ τ)) (1_{U_in = τ})`.
    have hfactor_F : ∀ τ : Site → Bool,
        PF B τ = PF bdryB τ *
          boxExpect β U_in (boundaryField β U_in (fun y => spin (τ y)))
            (fun σ => if ∀ x ∈ U_in, σ x = τ x then 1 else 0) := by
      intro τ
      let p_in : V → Prop := fun v => ∃ x ∈ U_in, ι x = some v
      have hmarkov := AppA1Local261GProof.homogeneous_condMean_eq_boxExpect F ι β z R_out
        (by omega) hHom U_in hUin_sub_pred (fun σ => if ∀ x ∈ U_in, σ x = τ x then 1 else 0)
        (fun σ₁ σ₂ hEq => by
          have hiff : (∀ x ∈ U_in, σ₁ x = τ x) ↔ (∀ x ∈ U_in, σ₂ x = τ x) :=
            forall_congr' fun x => imp_congr_right fun hx => by rw [hEq x hx]
          simp only [hiff])
      let F_in : ({v : V // p_in v} → Bool) → ℝ := fun ξ =>
        if ∀ x ∈ U_in, AppA1Local261GProof.pullConfig ι
          ((Equiv.piEquivPiSubtypeProd p_in (fun _ => Bool)).symm (ξ, fun _ => true)) x = τ x then 1 else 0
      let G_out : ({v : V // ¬ p_in v} → Bool) → ℝ := fun η =>
        if ∀ x ∈ bdryB, AppA1Local261GProof.extSiteConfig ι p_in η x = τ x then 1 else 0
      have hZ := partitionFn_pos F.J (fun _ => 0)
      have hsplit1 := sum_weight_split p_in F.J F.symm (fun _ => 0) F_in G_out
      have hsplit2 := sum_weight_split p_in F.J F.symm (fun _ => 0) (fun _ => 1) G_out
      have hB_split : ∀ σ : V → Bool,
          (if ∀ x ∈ B, AppA1Local261GProof.pullConfig ι σ x = τ x then (1 : ℝ) else 0) =
          F_in (fun v => σ v.1) * G_out (fun v => σ v.1) := by
        intro σ
        have hFin : (∀ x ∈ U_in, AppA1Local261GProof.pullConfig ι
            ((Equiv.piEquivPiSubtypeProd p_in (fun _ => Bool)).symm (fun v => σ v.1, fun _ => true)) x = τ x) ↔
            (∀ x ∈ U_in, AppA1Local261GProof.pullConfig ι σ x = τ x) := by
          refine forall_congr' fun x => imp_congr_right fun hx => ?_
          have hsome := hHom.emb_some x (AppA1Local261GProof.closedCube_mono z (by nlinarith) (hUin_sub_B hx))
          cases hιx : ι x with
          | none => simp [hιx] at hsome
          | some vx =>
            have hp : p_in vx := ⟨x, hx, hιx⟩
            simp [AppA1Local261GProof.pullConfig, hιx, Equiv.piEquivPiSubtypeProd, hp]
        have hGout : (∀ x ∈ bdryB, AppA1Local261GProof.extSiteConfig ι p_in (fun v => σ v.1) x = τ x) ↔
            (∀ x ∈ bdryB, AppA1Local261GProof.pullConfig ι σ x = τ x) := by
          refine forall_congr' fun x => imp_congr_right fun hx => ?_
          have hxB : x ∈ B := (Finset.mem_sdiff.mp hx).1
          have hxU : x ∉ U_in := (Finset.mem_sdiff.mp hx).2
          have hsome := hHom.emb_some x (AppA1Local261GProof.closedCube_mono z (by nlinarith) hxB)
          cases hιx : ι x with
          | none => simp [hιx] at hsome
          | some vx =>
            have hnp : ¬ p_in vx := by
              rintro ⟨y, hyU, hιy⟩
              have heq := hHom.emb_inj y (AppA1Local261GProof.closedCube_mono z (by nlinarith) (hUin_sub_B hyU))
                x (AppA1Local261GProof.closedCube_mono z (by nlinarith) hxB) (hιy.trans hιx.symm)
              exact hxU (heq ▸ hyU)
            simp [AppA1Local261GProof.extSiteConfig, AppA1Local261GProof.pullConfig, hιx, hnp]
        have hBU : (∀ x ∈ B, AppA1Local261GProof.pullConfig ι σ x = τ x) ↔
            ((∀ x ∈ U_in, AppA1Local261GProof.pullConfig ι σ x = τ x) ∧
             (∀ x ∈ bdryB, AppA1Local261GProof.pullConfig ι σ x = τ x)) := by
          constructor
          · intro h; exact ⟨fun x hx => h x (hUin_sub_B hx), fun x hx => h x (Finset.mem_sdiff.mp hx).1⟩
          · rintro ⟨h1, h2⟩ x hx
            by_cases hxU : x ∈ U_in
            · exact h1 x hxU
            · exact h2 x (Finset.mem_sdiff.mpr ⟨hx, hxU⟩)
        dsimp [F_in, G_out]
        by_cases h1 : ∀ x ∈ U_in, AppA1Local261GProof.pullConfig ι σ x = τ x <;>
          by_cases h2 : ∀ x ∈ bdryB, AppA1Local261GProof.pullConfig ι σ x = τ x
        · rw [if_pos (hBU.mpr ⟨h1, h2⟩), if_pos (hFin.mpr h1), if_pos (hGout.mpr h2), mul_one]
        · rw [if_neg (fun h => h2 (hBU.mp h).2), if_neg (fun h => h2 (hGout.mp h)), mul_zero]
        · rw [if_neg (fun h => h1 (hBU.mp h).1), if_neg (fun h => h1 (hFin.mp h)), zero_mul]
        · rw [if_neg (fun h => h1 (hBU.mp h).1), if_neg (fun h => h1 (hFin.mp h)), zero_mul]
      have hbdryB_fn : ∀ σ : V → Bool,
          (if ∀ x ∈ bdryB, AppA1Local261GProof.pullConfig ι σ x = τ x then (1 : ℝ) else 0) =
          1 * G_out (fun v => σ v.1) := by
        intro σ; rw [one_mul]; dsimp [G_out]
        have hGout : (∀ x ∈ bdryB, AppA1Local261GProof.extSiteConfig ι p_in (fun v => σ v.1) x = τ x) ↔
            (∀ x ∈ bdryB, AppA1Local261GProof.pullConfig ι σ x = τ x) := by
          refine forall_congr' fun x => imp_congr_right fun hx => ?_
          have hxB : x ∈ B := (Finset.mem_sdiff.mp hx).1
          have hxU : x ∉ U_in := (Finset.mem_sdiff.mp hx).2
          have hsome := hHom.emb_some x (AppA1Local261GProof.closedCube_mono z (by nlinarith) hxB)
          cases hιx : ι x with
          | none => simp [hιx] at hsome
          | some vx =>
            have hnp : ¬ p_in vx := by
              rintro ⟨y, hyU, hιy⟩
              have heq := hHom.emb_inj y (AppA1Local261GProof.closedCube_mono z (by nlinarith) (hUin_sub_B hyU))
                x (AppA1Local261GProof.closedCube_mono z (by nlinarith) hxB) (hιy.trans hιx.symm)
              exact hxU (heq ▸ hyU)
            simp [AppA1Local261GProof.extSiteConfig, AppA1Local261GProof.pullConfig, hιx, hnp]
        simp only [hGout]
      dsimp [PF]; unfold FiniteGraph.expect gibbsMean
      rw [div_mul_eq_mul_div]
      congr 1
      simp_rw [hB_split, hbdryB_fn]
      rw [hsplit1, hsplit2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun η _ => ?_
      by_cases hη : ∀ x ∈ bdryB, AppA1Local261GProof.extSiteConfig ι p_in η x = τ x
      · have hG1 : G_out η = 1 := if_pos hη
        simp only [hG1, mul_one]
        have hm := hmarkov η
        have hbox_eq : boxExpect β U_in (boundaryField β U_in (fun y => spin (AppA1Local261GProof.extSiteConfig ι p_in η y)))
            (fun σ => if ∀ x ∈ U_in, σ x = τ x then 1 else 0) =
            boxExpect β U_in (boundaryField β U_in (fun y => spin (τ y)))
              (fun σ => if ∀ x ∈ U_in, σ x = τ x then 1 else 0) := by
          unfold boxExpect
          have hfn : (fun u : U_in => boundaryField β U_in (fun y => spin (AppA1Local261GProof.extSiteConfig ι p_in η y)) u.1) =
              (fun u : U_in => boundaryField β U_in (fun y => spin (τ y)) u.1) := by
            funext u; unfold boundaryField; congr 1
            refine Finset.sum_congr rfl fun y hy => ?_
            have ⟨hnb, hyU⟩ := Finset.mem_sdiff.mp hy
            have hadj := (AppA1Local261GProof.mem_neighbours_iff_adjacent u.1 y).mp hnb
            have hyB : y ∈ B := mem_closedCube_of_adjacent_openCube u.2 hadj
            dsimp only
            rw [hη y (Finset.mem_sdiff.mpr ⟨hyB, hyU⟩)]
          rw [hfn]
        rw [hbox_eq] at hm
        unfold AppA1Local261GProof.condMeanOn gibbsMean at hm
        have hFin_eq : ∀ ξ : {v : V // p_in v} → Bool,
            F_in ξ = (if ∀ x ∈ U_in, AppA1Local261GProof.pullConfig ι
              ((Equiv.piEquivPiSubtypeProd p_in (fun _ => Bool)).symm (ξ, η)) x = τ x then 1 else 0) := by
          intro ξ; dsimp [F_in]
          have hiff : (∀ x ∈ U_in, AppA1Local261GProof.pullConfig ι
                ((Equiv.piEquivPiSubtypeProd p_in (fun _ => Bool)).symm (ξ, fun _ => true)) x = τ x) ↔
              (∀ x ∈ U_in, AppA1Local261GProof.pullConfig ι
                ((Equiv.piEquivPiSubtypeProd p_in (fun _ => Bool)).symm (ξ, η)) x = τ x) := by
            refine forall_congr' fun x => imp_congr_right fun hx => ?_
            have hsome := hHom.emb_some x (AppA1Local261GProof.closedCube_mono z (by nlinarith) (hUin_sub_B hx))
            cases hιx : ι x with
            | none => simp [hιx] at hsome
            | some vx =>
              have hp : p_in vx := ⟨x, hx, hιx⟩
              simp [AppA1Local261GProof.pullConfig, hιx, Equiv.piEquivPiSubtypeProd, hp]
          simp only [hiff]
        simp_rw [hFin_eq]
        have hZin := partitionFn_pos (fun u v : {v : V // p_in v} => F.J u.1 v.1)
          (inducedField p_in F.J (fun _ => 0) η)
        have hm' : (∑ ξ : {v : V // p_in v} → Bool,
            weight (fun u v : {v : V // p_in v} => F.J u.1 v.1)
              (inducedField p_in F.J (fun _ => 0) η) ξ *
              (if ∀ x ∈ U_in, AppA1Local261GProof.pullConfig ι
                ((Equiv.piEquivPiSubtypeProd p_in (fun _ => Bool)).symm (ξ, η)) x = τ x then 1 else 0)) =
            partitionFn (fun u v : {v : V // p_in v} => F.J u.1 v.1)
              (inducedField p_in F.J (fun _ => 0) η) *
            boxExpect β U_in (boundaryField β U_in (fun y => spin (τ y)))
              (fun σ => if ∀ x ∈ U_in, σ x = τ x then 1 else 0) :=
          ((div_eq_iff hZin.ne').mp hm).trans (mul_comm _ _)
        rw [hm']; unfold partitionFn; ring
      · have hG0 : G_out η = 0 := if_neg hη
        simp [hG0]
    have hfactor_μ : ∀ τ : Site → Bool,
        assignmentMass μ B τ = assignmentMass μ bdryB τ *
          boxExpect β U_in (boundaryField β U_in (fun y => spin (τ y)))
            (fun σ => if ∀ x ∈ U_in, σ x = τ x then 1 else 0) := by
      intro τ
      have hBU_eq : U_in ∪ bdryB = B := Finset.union_sdiff_of_subset hUin_sub_B
      rw [hμ_eq, ← hBU_eq]
      exact fieldState_markov_openCube hfreeβ (subset_refl U_in) Finset.disjoint_sdiff
        (fun u hu v hadj hv => Finset.mem_sdiff.mpr ⟨mem_closedCube_of_adjacent_openCube hu hadj, hv⟩) τ
    have hbox_pos : ∀ τ : Site → Bool,
        0 < boxExpect β U_in (boundaryField β U_in (fun y => spin (τ y)))
          (fun σ => if ∀ x ∈ U_in, σ x = τ x then 1 else 0) := by
      intro τ
      unfold boxExpect gibbsMean
      refine div_pos ?_ (partitionFn_pos _ _)
      let σ₀ : U_in → Bool := fun x => τ x.1
      refine Finset.sum_pos' (fun σ _ => mul_nonneg (weight_pos _ _ σ).le (by dsimp only; split_ifs <;> positivity))
        ⟨σ₀, Finset.mem_univ σ₀, ?_⟩
      have hcond : ∀ x ∈ U_in, extend U_in σ₀ x = τ x := fun x hx => by simp [extend, hx, σ₀]
      dsimp only; rw [if_pos hcond, mul_one]; exact weight_pos _ _ σ₀
    intro τ₁ τ₂ hEq
    dsimp [D]
    rw [hfactor_F τ₁, hfactor_μ τ₁, hfactor_F τ₂, hfactor_μ τ₂,
      mul_div_mul_right _ _ (hbox_pos τ₁).ne', mul_div_mul_right _ _ (hbox_pos τ₂).ne']
    have hPF_eq : PF bdryB τ₁ = PF bdryB τ₂ := by
      dsimp [PF]; congr 1; funext σ
      have hiff : (∀ x ∈ bdryB, AppA1Local261GProof.pullConfig ι σ x = τ₁ x) ↔
          (∀ x ∈ bdryB, AppA1Local261GProof.pullConfig ι σ x = τ₂ x) :=
        forall_congr' fun x => imp_congr_right fun hx => by rw [hEq x hx]
      simp only [hiff]
    have hPμ_eq : assignmentMass μ bdryB τ₁ = assignmentMass μ bdryB τ₂ := by
      unfold assignmentMass; congr 1; ext σ; simp only [Set.mem_setOf_eq]
      exact forall_congr' fun x => imp_congr_right fun hx => by rw [hEq x hx]
    rw [hPF_eq, hPμ_eq]
  · -- Property 2: `F.expect (Φ ∘ pullConfig ι) = ∫ τ, Φ τ * D τ ∂μ`.
    intro Φ hΦ_dep
    let liftB (α : B → Bool) : Site → Bool := fun x => if hx : x ∈ B then α ⟨x, hx⟩ else true
    have hμ_pos : ∀ α : B → Bool, 0 < assignmentMass μ B (liftB α) :=
      fun α => assignmentMass_fieldState_pos hfreeβ B (liftB α)
    have hΦD_eq : ∀ τ : Site → Bool,
        Φ τ * D τ = ∑ α : B → Bool,
          (if ∀ x ∈ B, τ x = liftB α x then (1 : ℝ) else 0) * (Φ (liftB α) * D (liftB α)) := by
      intro τ
      let α₀ : B → Bool := fun x => τ x.1
      rw [Finset.sum_eq_single α₀ (fun α _ hne => by
          have hnot : ¬ ∀ x ∈ B, τ x = liftB α x := fun h => hne (funext fun ⟨x, hx⟩ => by
            have h1 := h x hx; simpa [liftB, hx] using h1.symm)
          simp [hnot]) (fun h => absurd (Finset.mem_univ _) h)]
      have hmatch : ∀ x ∈ B, τ x = liftB α₀ x := fun x hx => by simp [liftB, hx, α₀]
      rw [if_pos hmatch, one_mul]
      have hΦ_eq : Φ τ = Φ (liftB α₀) := hΦ_dep τ (liftB α₀) hmatch
      have hD_eq : D τ = D (liftB α₀) := by
        dsimp [D, PF]; congr 1
        · congr 1; funext σ
          have hiff : (∀ x ∈ B, AppA1Local261GProof.pullConfig ι σ x = τ x) ↔
              (∀ x ∈ B, AppA1Local261GProof.pullConfig ι σ x = liftB α₀ x) :=
            forall_congr' fun x => imp_congr_right fun hx => by rw [hmatch x hx]
          simp only [hiff]
        · unfold assignmentMass; congr 1; ext σ; simp only [Set.mem_setOf_eq]
          exact forall_congr' fun x => imp_congr_right fun hx => by rw [hmatch x hx]
      rw [hΦ_eq, hD_eq]
    have hint_term : ∀ α : B → Bool,
        Integrable (fun τ : Site → Bool =>
          (if ∀ x ∈ B, τ x = liftB α x then (1 : ℝ) else 0) * (Φ (liftB α) * D (liftB α))) μ := by
      intro α
      exact ((continuous_cylIndicator B (liftB α)).mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hRHS : (∫ τ, Φ τ * D τ ∂μ) = ∑ α : B → Bool, Φ (liftB α) * PF B (liftB α) := by
      have h1 : (∫ τ, Φ τ * D τ ∂μ) =
          ∫ τ, (∑ α : B → Bool, (if ∀ x ∈ B, τ x = liftB α x then (1 : ℝ) else 0) * (Φ (liftB α) * D (liftB α))) ∂μ := by
        congr 1; funext τ; exact hΦD_eq τ
      rw [h1, integral_finset_sum _ fun α _ => hint_term α]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [integral_mul_const, ← assignmentMass_eq_integral μ B (liftB α)]
      dsimp [D]
      have hpos := hμ_pos α
      field_simp [hpos.ne']
    rw [hRHS]
    -- Expand `F.expect (Φ ∘ pullConfig ι)` over `α : B → Bool`.
    dsimp [PF]; unfold FiniteGraph.expect gibbsMean
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    let α₀ : B → Bool := fun x => AppA1Local261GProof.pullConfig ι σ x.1
    rw [Finset.sum_eq_single α₀ (fun α _ hne => by
        have hnot : ¬ ∀ x ∈ B, AppA1Local261GProof.pullConfig ι σ x = liftB α x := fun h =>
          hne (funext fun ⟨x, hx⟩ => by have h1 := h x hx; simpa [liftB, hx] using h1.symm)
        rw [if_neg hnot, mul_zero, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)]
    have hmatch : ∀ x ∈ B, AppA1Local261GProof.pullConfig ι σ x = liftB α₀ x :=
      fun x hx => by simp [liftB, hx, α₀]
    rw [if_pos hmatch, mul_one, hΦ_dep _ _ hmatch, mul_comm]
  · -- Property 3: `|D τ - 1| ≤ C_dens * √(criticalA (C₂ * r) / criticalA (3 * r))`.
    intro τ
    -- Expand `PF B τ` over exterior configurations `η : bdryOut → Bool` using Markov on `U_out`.
    let p_out : V → Prop := fun v => ∃ x ∈ U_out, ι x = some v
    let liftOut (η : bdryOut → Bool) : Site → Bool :=
      fun x => if hx : x ∈ bdryOut then η ⟨x, hx⟩ else τ x
    have hPF_expand : PF B τ = ∑ η : bdryOut → Bool,
        PF bdryOut (liftOut η) *
          boxExpect β U_out (boundaryField β U_out (fun y => spin (liftOut η y)))
            (fun σ => if ∀ x ∈ B, σ x = τ x then 1 else 0) := by
      have hmarkov := AppA1Local261GProof.homogeneous_condMean_eq_boxExpect F ι β z R_out
        (by omega) hHom U_out hUout_sub_pred (fun σ => if ∀ x ∈ B, σ x = τ x then 1 else 0)
        (fun σ₁ σ₂ hEq => by
          have hiff : (∀ x ∈ B, σ₁ x = τ x) ↔ (∀ x ∈ B, σ₂ x = τ x) :=
            forall_congr' fun x => imp_congr_right fun hx => by rw [hEq x (hB_sub_Uout hx)]
          simp only [hiff])
      let F_B : ({v : V // p_out v} → Bool) → ℝ := fun ξ =>
        if ∀ x ∈ B, AppA1Local261GProof.pullConfig ι
          ((Equiv.piEquivPiSubtypeProd p_out (fun _ => Bool)).symm (ξ, fun _ => true)) x = τ x then 1 else 0
      have hsplit_all := sum_weight_split p_out F.J F.symm (fun _ => 0) F_B (fun _ => 1)
      have hFB_fn : ∀ σ : V → Bool,
          (if ∀ x ∈ B, AppA1Local261GProof.pullConfig ι σ x = τ x then (1 : ℝ) else 0) =
          F_B (fun v => σ v.1) * 1 := by
        intro σ; rw [mul_one]; dsimp [F_B]
        have hiff : (∀ x ∈ B, AppA1Local261GProof.pullConfig ι
              ((Equiv.piEquivPiSubtypeProd p_out (fun _ => Bool)).symm (fun v => σ v.1, fun _ => true)) x = τ x) ↔
            (∀ x ∈ B, AppA1Local261GProof.pullConfig ι σ x = τ x) := by
          refine forall_congr' fun x => imp_congr_right fun hx => ?_
          have hsome := hHom.emb_some x (AppA1Local261GProof.closedCube_mono z (by nlinarith) hx)
          cases hιx : ι x with
          | none => simp [hιx] at hsome
          | some vx =>
            have hp : p_out vx := ⟨x, hB_sub_Uout hx, hιx⟩
            simp [AppA1Local261GProof.pullConfig, hιx, Equiv.piEquivPiSubtypeProd, hp]
        simp only [hiff]
      -- For each `η_V : {v // ¬ p_out v} → Bool`, let `proj η_V : bdryOut → Bool` be its restriction to `bdryOut`.
      let proj (η_V : {v : V // ¬ p_out v} → Bool) : bdryOut → Bool :=
        fun x => AppA1Local261GProof.extSiteConfig ι p_out η_V x.1
      have hbdry_match : ∀ η_V : {v : V // ¬ p_out v} → Bool,
          boxExpect β U_out (boundaryField β U_out (fun y => spin (AppA1Local261GProof.extSiteConfig ι p_out η_V y)))
            (fun σ => if ∀ x ∈ B, σ x = τ x then 1 else 0) =
          boxExpect β U_out (boundaryField β U_out (fun y => spin (liftOut (proj η_V) y)))
            (fun σ => if ∀ x ∈ B, σ x = τ x then 1 else 0) := by
        intro η_V
        unfold boxExpect
        have hfn : (fun u : U_out => boundaryField β U_out (fun y => spin (AppA1Local261GProof.extSiteConfig ι p_out η_V y)) u.1) =
            (fun u : U_out => boundaryField β U_out (fun y => spin (liftOut (proj η_V) y)) u.1) := by
          funext u; unfold boundaryField; congr 1
          refine Finset.sum_congr rfl fun y hy => ?_
          have ⟨hnb, hyU⟩ := Finset.mem_sdiff.mp hy
          have hadj := (AppA1Local261GProof.mem_neighbours_iff_adjacent u.1 y).mp hnb
          have hyD : y ∈ bdryOut := Finset.mem_sdiff.mpr ⟨mem_closedCube_of_adjacent_openCube u.2 hadj, hyU⟩
          simp [liftOut, proj, hyD]
        rw [hfn]
      have hterm_η : ∀ η : bdryOut → Bool,
          PF bdryOut (liftOut η) =
          (∑ η_V : {v : V // ¬ p_out v} → Bool,
            if proj η_V = η then
              outerWeight p_out F.J (fun _ => 0) η_V *
                partitionFn (fun u v : {v : V // p_out v} => F.J u.1 v.1)
                  (inducedField p_out F.J (fun _ => 0) η_V)
            else 0) / partitionFn F.J (fun _ => 0) := by
        intro η
        dsimp [PF]; unfold FiniteGraph.expect gibbsMean
        congr 1
        let G_η : ({v : V // ¬ p_out v} → Bool) → ℝ := fun η_V => if proj η_V = η then 1 else 0
        have hfn : ∀ σ : V → Bool,
            (if ∀ x ∈ bdryOut, AppA1Local261GProof.pullConfig ι σ x = liftOut η x then (1 : ℝ) else 0) =
            1 * G_η (fun v => σ v.1) := by
          intro σ; rw [one_mul]; dsimp [G_η]
          have hiff : (proj (fun v => σ v.1) = η) ↔
              (∀ x ∈ bdryOut, AppA1Local261GProof.pullConfig ι σ x = liftOut η x) := by
            constructor
            · intro h x hx
              have hx_cl : x ∈ closedCube z R_out := (Finset.mem_sdiff.mp hx).1
              have hxU : x ∉ U_out := (Finset.mem_sdiff.mp hx).2
              have hsome := hHom.emb_some x hx_cl
              cases hιx : ι x with
              | none => simp [hιx] at hsome
              | some vx =>
                have hnp : ¬ p_out vx := by
                  rintro ⟨y, hyU, hιy⟩
                  have heq := hHom.emb_inj y (AppA1Local261GProof.mem_closedCube_of_supDist_le
                    ((mem_openCube_iff_supDist_lt z y R_out).mp hyU).le) x hx_cl (hιy.trans hιx.symm)
                  exact hxU (heq ▸ hyU)
                have h1 := congrFun h ⟨x, hx⟩
                simpa [proj, liftOut, hx, AppA1Local261GProof.extSiteConfig, AppA1Local261GProof.pullConfig, hιx, hnp] using h1
            · intro h
              funext ⟨x, hx⟩
              have hx_cl : x ∈ closedCube z R_out := (Finset.mem_sdiff.mp hx).1
              have hxU : x ∉ U_out := (Finset.mem_sdiff.mp hx).2
              have hsome := hHom.emb_some x hx_cl
              cases hιx : ι x with
              | none => simp [hιx] at hsome
              | some vx =>
                have hnp : ¬ p_out vx := by
                  rintro ⟨y, hyU, hιy⟩
                  have heq := hHom.emb_inj y (AppA1Local261GProof.mem_closedCube_of_supDist_le
                    ((mem_openCube_iff_supDist_lt z y R_out).mp hyU).le) x hx_cl (hιy.trans hιx.symm)
                  exact hxU (heq ▸ hyU)
                have h1 := h x hx
                simpa [proj, liftOut, hx, AppA1Local261GProof.extSiteConfig, AppA1Local261GProof.pullConfig, hιx, hnp] using h1
          simp only [hiff]
        simp_rw [hfn]
        rw [sum_weight_split p_out F.J F.symm (fun _ => 0) (fun _ => 1) G_η]
        refine Finset.sum_congr rfl fun η_V _ => ?_
        dsimp [G_η, partitionFn]
        by_cases h : proj η_V = η <;> simp [h]
      simp_rw [hterm_η, div_mul_eq_mul_div, ← Finset.sum_div]
      dsimp [PF]; unfold FiniteGraph.expect gibbsMean
      congr 1
      simp_rw [hFB_fn]
      rw [hsplit_all]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun η_V _ => ?_
      rw [Finset.sum_eq_single (proj η_V) (fun η _ hne => by rw [if_neg (Ne.symm hne), zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
      simp only [one_mul, ite_true]
      rw [mul_assoc]
      congr 1
      have hm := hmarkov η_V
      rw [hbdry_match η_V] at hm
      unfold AppA1Local261GProof.condMeanOn gibbsMean at hm
      have hFin_eq : ∀ ξ : {v : V // p_out v} → Bool,
          F_B ξ = (if ∀ x ∈ B, AppA1Local261GProof.pullConfig ι
            ((Equiv.piEquivPiSubtypeProd p_out (fun _ => Bool)).symm (ξ, η_V)) x = τ x then 1 else 0) := by
        intro ξ; dsimp [F_B]
        have hiff : (∀ x ∈ B, AppA1Local261GProof.pullConfig ι
              ((Equiv.piEquivPiSubtypeProd p_out (fun _ => Bool)).symm (ξ, fun _ => true)) x = τ x) ↔
            (∀ x ∈ B, AppA1Local261GProof.pullConfig ι
              ((Equiv.piEquivPiSubtypeProd p_out (fun _ => Bool)).symm (ξ, η_V)) x = τ x) := by
          refine forall_congr' fun x => imp_congr_right fun hx => ?_
          have hsome := hHom.emb_some x (AppA1Local261GProof.closedCube_mono z (by nlinarith) hx)
          cases hιx : ι x with
          | none => simp [hιx] at hsome
          | some vx =>
            have hp : p_out vx := ⟨x, hB_sub_Uout hx, hιx⟩
            simp [AppA1Local261GProof.pullConfig, hιx, Equiv.piEquivPiSubtypeProd, hp]
        simp only [hiff]
      simp_rw [hFin_eq]
      have hZin := partitionFn_pos (fun u v : {v : V // p_out v} => F.J u.1 v.1)
        (inducedField p_out F.J (fun _ => 0) η_V)
      exact ((div_eq_iff hZin.ne').mp hm).trans (mul_comm _ _)
    -- Sum of `PF bdryOut (liftOut η)` over `η : bdryOut → Bool` equals `1`, and each term is `≥ 0`.
    have hPF_nn : ∀ η : bdryOut → Bool, 0 ≤ PF bdryOut (liftOut η) := fun η => by
      dsimp [PF]; unfold FiniteGraph.expect gibbsMean
      exact div_nonneg (Finset.sum_nonneg fun σ _ => mul_nonneg (weight_pos _ _ σ).le (by dsimp only; split_ifs <;> positivity))
        (partitionFn_pos _ _).le
    have hPF_sum : ∑ η : bdryOut → Bool, PF bdryOut (liftOut η) = 1 := by
      dsimp [PF]; unfold FiniteGraph.expect gibbsMean
      rw [← Finset.sum_div, Finset.sum_comm]
      have hnum : (∑ σ : V → Bool, ∑ η : bdryOut → Bool,
          weight F.J (fun _ => 0) σ *
            (if ∀ x ∈ bdryOut, AppA1Local261GProof.pullConfig ι σ x = liftOut η x then 1 else 0)) =
          partitionFn F.J (fun _ => 0) := by
        unfold partitionFn
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← Finset.mul_sum]
        let η₀ : bdryOut → Bool := fun x => AppA1Local261GProof.pullConfig ι σ x.1
        rw [Finset.sum_eq_single η₀ (fun η _ hne => by
            have hnot : ¬ ∀ x ∈ bdryOut, AppA1Local261GProof.pullConfig ι σ x = liftOut η x := fun h =>
              hne (funext fun ⟨x, hx⟩ => by have h1 := h x hx; simpa [liftOut, hx] using h1.symm)
            rw [if_neg hnot]) (fun h => absurd (Finset.mem_univ _) h)]
        have hmatch : ∀ x ∈ bdryOut, AppA1Local261GProof.pullConfig ι σ x = liftOut η₀ x :=
          fun x hx => by simp [liftOut, hx, η₀]
        rw [if_pos hmatch, mul_one]
      rw [hnum, div_self (partitionFn_pos _ _).ne']
    -- Express `D τ` as the weighted average of `assignmentMass μ (B ∪ bdryOut) (liftOut η) / (P_μ(B, τ) * P_μ(bdryOut, liftOut η))`.
    have hPμB_pos : 0 < assignmentMass μ B τ := assignmentMass_fieldState_pos hfreeβ B τ
    have hDisj_B_Dout : Disjoint B bdryOut := by
      rw [Finset.disjoint_left]; intro x hxB hxD; exact (Finset.mem_sdiff.mp hxD).2 (hB_sub_Uout hxB)
    have hD_avg : D τ = ∑ η : bdryOut → Bool,
        PF bdryOut (liftOut η) *
          (assignmentMass μ (B ∪ bdryOut) (liftOut η) /
            (assignmentMass μ B (liftOut η) * assignmentMass μ bdryOut (liftOut η))) := by
      dsimp [D]
      rw [hPF_expand, Finset.sum_div]
      refine Finset.sum_congr rfl fun η _ => ?_
      have hB_eq : assignmentMass μ B (liftOut η) = assignmentMass μ B τ := by
        unfold assignmentMass; congr 1; ext σ; simp only [Set.mem_setOf_eq]
        exact forall_congr' fun x => imp_congr_right fun hx => by
          simp [liftOut, Finset.disjoint_left.mp hDisj_B_Dout hx]
      have hPμD_pos : 0 < assignmentMass μ bdryOut (liftOut η) :=
        assignmentMass_fieldState_pos hfreeβ bdryOut (liftOut η)
      have hmark_μ := fieldState_markov_openCube hfreeβ hB_sub_Uout Finset.disjoint_sdiff
        (fun u hu v hadj hv => Finset.mem_sdiff.mpr ⟨mem_closedCube_of_adjacent_openCube hu hadj, hv⟩)
        (liftOut η)
      have hbox_eq : boxExpect β U_out (boundaryField β U_out (fun y => spin (liftOut η y)))
          (fun σ => if ∀ x ∈ B, σ x = liftOut η x then 1 else 0) =
          boxExpect β U_out (boundaryField β U_out (fun y => spin (liftOut η y)))
            (fun σ => if ∀ x ∈ B, σ x = τ x then 1 else 0) := by
        congr 1; funext σ
        have hiff : (∀ x ∈ B, σ x = liftOut η x) ↔ (∀ x ∈ B, σ x = τ x) :=
          forall_congr' fun x => imp_congr_right fun hx => by
            simp [liftOut, Finset.disjoint_left.mp hDisj_B_Dout hx]
        simp only [hiff]
      rw [hbox_eq] at hmark_μ
      rw [hB_eq, hμ_eq]
      rw [hmark_μ]
      dsimp only [bdryOut] at hPμD_pos ⊢
      rw [hμ_eq] at hPμB_pos hPμD_pos
      field_simp [hPμB_pos.ne', hPμD_pos.ne']
    -- Bound each ratio difference `|ratio(η) - 1| ≤ C_dens * √(A_{C₂ r} / A_{3 r})`.
    have hratio_bd : ∀ η : bdryOut → Bool,
        |assignmentMass μ (B ∪ bdryOut) (liftOut η) /
          (assignmentMass μ B (liftOut η) * assignmentMass μ bdryOut (liftOut η)) - 1| ≤
        C_dens * √(criticalA (C₂ * r) / criticalA (3 * r)) := by
      intro η
      by_cases hbig : C_loc * ((3 * r : ℕ) : ℝ) ≤ (R_out : ℝ)
      · -- Large `C₂`: directly apply `LocalOrderedInputs.exists_cstar` part (iii)!
        have hR_le_loc : (R_out : ℝ) ≤ cstar_loc * (N : ℝ) :=
          hC2r_N.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg N))
        have hd_ge : ∀ d ∈ bdryOut, R_out ≤ supDist d z := fun d hd => by
          have hdU := (Finset.mem_sdiff.mp hd).2
          rw [mem_openCube_iff_supDist_lt] at hdU; omega
        have h3 := hlocβ.2.2.1 z (3 * r) R_out (liftOut η) bdryOut (by omega) hbig hR_le_loc hd_ge
        exact h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
      · -- Moderate `C₂` (`4 ≤ C₂ < 3 * C_loc`): use `exists_sep_bound` + `critical_pair_bounds`!
        push Not at hbig
        have hC2_le_mid : (C₂ : ℝ) ≤ 3 * C_mid := by
          have h1 : (C₂ : ℝ) * (r : ℝ) < C_loc * (3 * (r : ℝ)) := by
            push_cast [R_out] at hbig; linarith
          have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
          have h2 : (C₂ : ℝ) < 3 * C_loc := by nlinarith
          have h3 : C_loc ≤ C_mid := le_max_right _ _
          linarith
        have hA_ratio_lb : (CA * C_mid ^ pPlus)⁻¹ ≤ criticalA (C₂ * r) / criticalA (3 * r) := by
          have hhi := (hA_pow (3 * r) (C₂ * r) (by omega) (by nlinarith)).2
          have hratio_le : ((C₂ * r : ℕ) : ℝ) / ((3 * r : ℕ) : ℝ) ≤ C_mid := by
            have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
            push_cast
            rw [div_le_iff₀ (by positivity)]
            nlinarith
          have hpow : (((C₂ * r : ℕ) : ℝ) / ((3 * r : ℕ) : ℝ)) ^ pPlus ≤ C_mid ^ pPlus :=
            Real.rpow_le_rpow (by positivity) hratio_le (by dsimp [pPlus]; linarith [h.critical.delta_gt])
          have h1 : criticalA (3 * r) / criticalA (C₂ * r) ≤ CA * C_mid ^ pPlus :=
            hhi.trans (mul_le_mul_of_nonneg_left hpow hCA.le)
          have hpos_div : 0 < criticalA (3 * r) / criticalA (C₂ * r) :=
            div_pos (h.critical.criticalA_pos _) (h.critical.criticalA_pos _)
          have hinv := inv_anti₀ hpos_div h1
          rwa [inv_div] at hinv
        -- Bound `ratio(η) ∈ [0, exp C_sep]` via `exists_sep_bound` on `boxLaw β (cube n) 0`, `n → ∞`.
        have hratio_le_exp :
            assignmentMass μ (B ∪ bdryOut) (liftOut η) /
              (assignmentMass μ B (liftOut η) * assignmentMass μ bdryOut (liftOut η)) ≤ Real.exp C_sep := by
          have hPμB' := assignmentMass_fieldState_pos hfreeβ B (liftOut η)
          have hPμD' := assignmentMass_fieldState_pos hfreeβ bdryOut (liftOut η)
          have ht_rat : Tendsto (fun n : ℕ =>
              assignmentMass (boxLaw β (cube n) 0 : Measure (Site → Bool)) (B ∪ bdryOut) (liftOut η) /
                (assignmentMass (boxLaw β (cube n) 0 : Measure (Site → Bool)) B (liftOut η) *
                 assignmentMass (boxLaw β (cube n) 0 : Measure (Site → Bool)) bdryOut (liftOut η))) atTop
              (𝓝 (assignmentMass μ (B ∪ bdryOut) (liftOut η) /
                (assignmentMass μ B (liftOut η) * assignmentMass μ bdryOut (liftOut η)))) :=
            (tendsto_assignmentMass_boxLaw hfreeβ (B ∪ bdryOut) (liftOut η)).div
              ((tendsto_assignmentMass_boxLaw hfreeβ B (liftOut η)).mul
                (tendsto_assignmentMass_boxLaw hfreeβ bdryOut (liftOut η)))
              (mul_pos hPμB' hPμD').ne'
          refine le_of_tendsto ht_rat ?_
          let M₀ : ℕ := (closedCube z R_out).sup supNorm
          refine Filter.eventually_atTop.mpr ⟨M₀, fun n hn => ?_⟩
          have hcl_sub : closedCube z R_out ⊆ cube n := fun x hx =>
            mem_cube_iff_supNorm_a7.mpr ((Finset.le_sup hx).trans hn)
          have hB_sub_n : B ⊆ cube n := (AppA1Local261GProof.closedCube_mono z (by dsimp [R_out]; nlinarith)).trans hcl_sub
          have hD_sub_n : bdryOut ⊆ cube n := Finset.sdiff_subset.trans hcl_sub
          have hL_le_sep : ((3 * r : ℕ) : ℝ) ≤ cstar_sep * (N : ℝ) :=
            (Nat.cast_le.mpr (by nlinarith : 3 * r ≤ C₂ * r)).trans
              (hC2r_N.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg N)))
          have hdiam : ∀ b₁ ∈ B, ∀ b₂ ∈ B, (supDist b₁ b₂ : ℝ) ≤ 2 * ((3 * r : ℕ) : ℝ) := by
            intro b₁ hb₁ b₂ hb₂
            have h1 : supDist b₁ b₂ ≤ 6 * r := by
              simp only [B, closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hb₁ hb₂
              unfold supDist supNorm; refine Finset.sup_le fun i _ => ?_
              have := hb₁ i; have := hb₂ i; simp only [Pi.sub_apply]; omega
            have : (supDist b₁ b₂ : ℝ) ≤ ((6 * r : ℕ) : ℝ) := by exact_mod_cast h1
            push_cast at this ⊢; linarith
          have hdist : ∀ b ∈ B, ∀ d ∈ bdryOut, (1 / 3 : ℝ) * ((3 * r : ℕ) : ℝ) ≤ (supDist b d : ℝ) := by
            intro b hb d hd
            have hd_ge : R_out ≤ supDist d z := by
              have hdU := (Finset.mem_sdiff.mp hd).2; rw [mem_openCube_iff_supDist_lt] at hdU; omega
            have hb_le : supDist b z ≤ 3 * r := by
              simp only [B, closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hb
              unfold supDist supNorm; refine Finset.sup_le fun i _ => ?_
              have := hb i; simp only [Pi.sub_apply]; omega
            have htri : supDist d z ≤ supDist b d + supDist b z := by
              unfold supDist supNorm; refine Finset.sup_le fun i _ => ?_
              have h1 : ((b - d) i).natAbs ≤ supDist b d :=
                Finset.le_sup (f := fun j : Fin 3 => ((b - d) j).natAbs) (Finset.mem_univ i)
              have h2 : ((b - z) i).natAbs ≤ supDist b z :=
                Finset.le_sup (f := fun j : Fin 3 => ((b - z) j).natAbs) (Finset.mem_univ i)
              have h3 : (d - z) i = (b - z) i + (-(b - d) i) := by simp
              rw [h3]; exact (Int.natAbs_add_le _ _).trans (by rw [Int.natAbs_neg, add_comm]; exact Nat.add_le_add h1 h2)
            have hge : r ≤ supDist b d := by dsimp [R_out] at hd_ge; nlinarith
            have : (r : ℝ) ≤ (supDist b d : ℝ) := by exact_mod_cast hge
            push_cast; linarith
          have hβ_nn : 0 ≤ β := le_trans criticalCoupling_nonneg (le_of_lt (Set.mem_Ioi.mp hβ_gt))
          have hcoup : IsCoupling 0 β (coupling β) :=
            ⟨fun u v => by
                have hadj : Adjacent u v ↔ Adjacent v u := by simp only [Adjacent, abs_sub_comm]
                simp only [coupling, hadj],
             fun u v hna => by simp [coupling, hna],
             fun u v ha => by simp [coupling, ha, hβ_nn]⟩
          have hlog := hsepβ (coupling β) hcoup (cube n) B bdryOut 0 (liftOut η) hB_sub_n hD_sub_n
            hDisj_B_Dout (3 * r) (by omega) hL_le_sep hdiam hdist
          have hpos_BD := (assignmentMass_couplingLaw_eq_local (coupling β) (cube n) (B ∪ bdryOut) (liftOut η)
            (Finset.union_subset hB_sub_n hD_sub_n)).2
          have hpos_B := (assignmentMass_couplingLaw_eq_local (coupling β) (cube n) B (liftOut η) hB_sub_n).2
          have hpos_D := (assignmentMass_couplingLaw_eq_local (coupling β) (cube n) bdryOut (liftOut η) hD_sub_n).2
          have hrat_pos : 0 < assignmentMass (boxLaw β (cube n) 0 : Measure (Site → Bool)) (B ∪ bdryOut) (liftOut η) /
              (assignmentMass (boxLaw β (cube n) 0 : Measure (Site → Bool)) B (liftOut η) *
               assignmentMass (boxLaw β (cube n) 0 : Measure (Site → Bool)) bdryOut (liftOut η)) :=
            div_pos hpos_BD (mul_pos hpos_B hpos_D)
          exact (Real.log_le_iff_le_exp hrat_pos).mp (abs_le.mp hlog).2
        have hratio_nn : 0 ≤ assignmentMass μ (B ∪ bdryOut) (liftOut η) /
            (assignmentMass μ B (liftOut η) * assignmentMass μ bdryOut (liftOut η)) :=
          div_nonneg (assignmentMass_fieldState_pos hfreeβ _ _).le
            (mul_pos (assignmentMass_fieldState_pos hfreeβ _ _) (assignmentMass_fieldState_pos hfreeβ _ _)).le
        have habs_le : |assignmentMass μ (B ∪ bdryOut) (liftOut η) /
            (assignmentMass μ B (liftOut η) * assignmentMass μ bdryOut (liftOut η)) - 1| ≤
            Real.exp C_sep + 1 := by
          rw [abs_le]; constructor <;> linarith [Real.exp_pos C_sep]
        have hsqrt_lb : 1 / √(CA * C_mid ^ pPlus) ≤ √(criticalA (C₂ * r) / criticalA (3 * r)) := by
          have h1 := Real.sqrt_le_sqrt hA_ratio_lb
          rwa [Real.sqrt_inv, ← one_div] at h1
        have hsqrt_pos : 0 < √(CA * C_mid ^ pPlus) := Real.sqrt_pos.mpr (by positivity)
        calc |assignmentMass μ (B ∪ bdryOut) (liftOut η) /
                (assignmentMass μ B (liftOut η) * assignmentMass μ bdryOut (liftOut η)) - 1|
            ≤ Real.exp C_sep + 1 := habs_le
          _ = C_small * (1 / √(CA * C_mid ^ pPlus)) := by
              dsimp [C_small]; field_simp [hsqrt_pos.ne']
          _ ≤ C_small * √(criticalA (C₂ * r) / criticalA (3 * r)) :=
              mul_le_mul_of_nonneg_left hsqrt_lb (by dsimp [C_small]; positivity)
          _ ≤ C_dens * √(criticalA (C₂ * r) / criticalA (3 * r)) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
    -- Average `hratio_bd` over `η : bdryOut → Bool` using `hPF_sum = 1` and `hPF_nn`.
    have hdiff_eq : D τ - 1 = ∑ η : bdryOut → Bool,
        PF bdryOut (liftOut η) *
          (assignmentMass μ (B ∪ bdryOut) (liftOut η) /
            (assignmentMass μ B (liftOut η) * assignmentMass μ bdryOut (liftOut η)) - 1) := by
      conv_lhs => rw [hD_avg, show (1 : ℝ) = ∑ η : bdryOut → Bool, PF bdryOut (liftOut η) * 1 by
        simp_rw [mul_one]; exact hPF_sum.symm]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun η _ => by ring
    rw [hdiff_eq]
    calc |∑ η : bdryOut → Bool, PF bdryOut (liftOut η) *
            (assignmentMass μ (B ∪ bdryOut) (liftOut η) /
              (assignmentMass μ B (liftOut η) * assignmentMass μ bdryOut (liftOut η)) - 1)|
        ≤ ∑ η : bdryOut → Bool, |PF bdryOut (liftOut η) *
            (assignmentMass μ (B ∪ bdryOut) (liftOut η) /
              (assignmentMass μ B (liftOut η) * assignmentMass μ bdryOut (liftOut η)) - 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ η : bdryOut → Bool, PF bdryOut (liftOut η) *
            |assignmentMass μ (B ∪ bdryOut) (liftOut η) /
              (assignmentMass μ B (liftOut η) * assignmentMass μ bdryOut (liftOut η)) - 1| := by
          refine Finset.sum_congr rfl fun η _ => by rw [abs_mul, abs_of_nonneg (hPF_nn η)]
      _ ≤ ∑ η : bdryOut → Bool, PF bdryOut (liftOut η) * (C_dens * √(criticalA (C₂ * r) / criticalA (3 * r))) :=
          Finset.sum_le_sum fun η _ => mul_le_mul_of_nonneg_left (hratio_bd η) (hPF_nn η)
      _ = C_dens * √(criticalA (C₂ * r) / criticalA (3 * r)) := by
          rw [← Finset.sum_mul, hPF_sum, one_mul]

end IsingOrderedGap.AppAFull
