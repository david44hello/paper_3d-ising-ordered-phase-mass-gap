-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_A3Pass
public import IsingOrderedGap.Proofs.AppA_A3DSS
import all IsingOrderedGap.Proofs.AppA_Identities
import all IsingOrderedGap.Proofs.AppA_LossMatrix

/-!
# Appendix A.3 Band-Cut & Subgraph-Pin Discharge (`B2`: `therm_ordered_band_and_pin`)

This module discharges version 3 Lemma A.3 (`Therm` eq. `(5.6)` & `Ordered` Lemma 5.1 /
eq. `(5.3)` / `LowTemp` Lemmas A.6–A.7) at homogeneity radius **`15 * m`** (`therm_ordered_band_and_pin_15m`,
reused directly by Appendix B.3's collapsed-boundary reduction) and its `20 * m` wrapper
`therm_ordered_band_and_pin_of_huang`, using ONLY:
- `Stage1PublishedInputs Δ E δ`,
- verbatim generic finite-graph `HuangPositivePrediction` (`Huang` Theorem 4.6), and
- verbatim generic finite-graph `HuangVisitMoments` (`Huang` eqs. `(2.4), (2.7)`),
combined with `AppA_A3Pass` (`passing_cube_lower_row`, `posPred_sq_of_passing_group`,
`recEnergy_sq_of_row_lower`) and `AppA_A3DSS` (`lem_rj_confine`, `dss_wired_pin_bound`).
-/

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators ENNReal

namespace IsingOrderedGap.AppAFull

/-! ### 1. Elementary Algebra, Lattice, and Finite-Graph Helpers -/

private lemma supDist_symm_bc (x y : Site) : supDist x y = supDist y x := by
  unfold supDist supNorm
  refine Finset.sup_congr rfl fun i _ => ?_
  have h : (x - y) i = -((y - x) i) := by simp [Pi.sub_apply]
  rw [h, Int.natAbs_neg]

private lemma supDist_triangle_bc (x y z : Site) : supDist x z ≤ supDist x y + supDist y z := by
  unfold supDist supNorm
  refine Finset.sup_le fun i _ => ?_
  have h1 : ((x - y) i).natAbs ≤ Finset.univ.sup fun j : Fin 3 => ((x - y) j).natAbs :=
    Finset.le_sup (f := fun j : Fin 3 => ((x - y) j).natAbs) (Finset.mem_univ i)
  have h2 : ((y - z) i).natAbs ≤ Finset.univ.sup fun j : Fin 3 => ((y - z) j).natAbs :=
    Finset.le_sup (f := fun j : Fin 3 => ((y - z) j).natAbs) (Finset.mem_univ i)
  have hadd : (x - z) i = (x - y) i + (y - z) i := by simp [Pi.sub_apply]
  have h3 : ((x - z) i).natAbs ≤ ((x - y) i).natAbs + ((y - z) i).natAbs := by
    rw [hadd]; exact Int.natAbs_add_le _ _
  omega

private lemma supDist_pos_of_ne_bc {x y : Site} (hxy : x ≠ y) : 1 ≤ supDist x y := by
  by_contra h0; push Not at h0
  apply hxy; funext i
  have hi : ((x - y) i).natAbs ≤ 0 :=
    (Finset.le_sup (f := fun j : Fin 3 => ((x - y) j).natAbs) (Finset.mem_univ i)).trans
      (Nat.le_of_lt_succ h0)
  have hsub : x i - y i = 0 := Int.natAbs_eq_zero.mp (Nat.le_zero.mp hi)
  omega

private lemma supDist_adj_le_one_bc {x y : Site} (h : Adjacent x y) : supDist x y ≤ 1 := by
  unfold supDist supNorm
  refine Finset.sup_le fun i _ => ?_
  have hsum1 : ∑ j : Fin 3, |x j - y j| = 1 := h
  have hle1 : |x i - y i| ≤ 1 :=
    (Finset.single_le_sum (f := fun j : Fin 3 => |x j - y j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans hsum1.le
  exact Int.ofNat_le.mp ((Int.abs_eq_natAbs _).symm.trans_le hle1)

private lemma neighbours_sub_closedCube_bc {z q : Site} {R : ℕ}
    (hq : q ∈ closedCube z (R - 1)) (hR : 1 ≤ R) :
    neighbours q ⊆ closedCube z R := by
  intro y hy
  have hadj : Adjacent q y := (AppA1Local261GProof.mem_neighbours_iff_adjacent q y).mp hy
  have h1 : supDist y q ≤ 1 := by rw [supDist_symm_bc]; exact supDist_adj_le_one_bc hadj
  have h2 := (mem_closedCube_iff_supDist z q (R - 1)).mp hq
  have h3 := supDist_triangle_bc y q z
  exact (mem_closedCube_iff_supDist z y R).mpr (by omega)

/-- Elementary geometric interval recursion: if `P j ≤ λ * P (j + 1) + A * R^j` for all `j < J`
with `λ * R ≤ 1 / 2`, then `P 0 ≤ λ ^ J * P J + 2 * A`. -/
private lemma geom_recursion {P : ℕ → ℝ} {lam R A : ℝ}
    (hlam : 0 ≤ lam) (hR : 0 ≤ R) (hA : 0 ≤ A) (hlamR : lam * R ≤ 1 / 2)
    (J : ℕ) (hstep : ∀ j < J, P j ≤ lam * P (j + 1) + A * R ^ j) :
    P 0 ≤ lam ^ J * P J + 2 * A := by
  suffices h : ∀ k ≤ J, P (J - k) ≤ lam ^ k * P J + 2 * A * R ^ (J - k) by
    have h0 := h J le_rfl
    simpa [Nat.sub_self, pow_zero, mul_one] using h0
  intro k
  induction k with
  | zero =>
      intro _
      simp only [Nat.sub_zero, pow_zero, one_mul]
      have : 0 ≤ 2 * A * R ^ J := by positivity
      linarith
  | succ k ih =>
      intro hk
      have hk_le : k ≤ J := Nat.le_of_succ_le hk
      set j : ℕ := J - (k + 1)
      have hj_lt : j < J := by omega
      have hj_succ : j + 1 = J - k := by omega
      have hs := hstep j hj_lt
      rw [hj_succ] at hs
      have hih := ih hk_le
      have h1 : lam * P (J - k) ≤ lam * (lam ^ k * P J + 2 * A * R ^ (J - k)) :=
        mul_le_mul_of_nonneg_left hih hlam
      have h2 : lam * (lam ^ k * P J + 2 * A * R ^ (J - k)) + A * R ^ j =
          lam ^ (k + 1) * P J + A * R ^ j * (1 + 2 * (lam * R)) := by
        rw [← hj_succ, pow_succ, pow_succ]; ring
      have h3 : A * R ^ j * (1 + 2 * (lam * R)) ≤ 2 * A * R ^ j := by
        have hnn : 0 ≤ A * R ^ j := mul_nonneg hA (pow_nonneg hR j)
        have hfac : 1 + 2 * (lam * R) ≤ 2 := by linarith
        calc A * R ^ j * (1 + 2 * (lam * R))
            ≤ A * R ^ j * 2 := mul_le_mul_of_nonneg_left hfac hnn
          _ = 2 * A * R ^ j := by ring
      linarith

/-- Pointwise bound on `posPred`: if `J.pair i v ≤ q_max` for all `v ∈ S`,
then `posPred J S i ≤ q_max * recEnergy J S`. -/
private lemma posPred_le_max_pair_mul_recEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (S : Finset V) (i : V) {q_max : ℝ} (hq_nn : 0 ≤ q_max)
    (hq : ∀ v ∈ S, J.pair i v ≤ q_max) :
    posPred J S i ≤ q_max * recEnergy J S := by
  refine posPred_le_of_bound J S i (mul_nonneg hq_nn (recEnergy_nonneg J S))
    fun π hnn hsupp hsum hpos => ?_
  have hnum : J.pairMeasure (fun w => if w = i then 1 else 0) π ≤ q_max := by
    unfold FiniteGraph.pairMeasure
    rw [Finset.sum_eq_single i (fun a _ ha => by simp [ha])
      (fun h => absurd (Finset.mem_univ i) h)]
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun b _ hb => by simp [hsupp b hb])]
    calc ∑ b ∈ S, (if i = i then (1 : ℝ) else 0) * π b * J.pair i b
        = ∑ b ∈ S, π b * J.pair i b := Finset.sum_congr rfl fun b _ => by simp
      _ ≤ ∑ b ∈ S, π b * q_max :=
          Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hq b hb) (hnn b)
      _ = q_max := by rw [← Finset.sum_mul, hsum, one_mul]
  have hrec : 1 ≤ recEnergy J S * √(J.pairMeasure π π) := by
    have hmem : (1 / √(J.pairMeasure π π)) ∈
        {r : ℝ | r = 0 ∨ ∃ π' : V → ℝ, (∀ v, 0 ≤ π' v) ∧ (∀ v, v ∉ S → π' v = 0) ∧
          (∑ v ∈ S, π' v = 1) ∧ 0 < J.pairMeasure π' π' ∧ r = 1 / √(J.pairMeasure π' π')} :=
      Or.inr ⟨π, hnn, hsupp, hsum, hpos, rfl⟩
    have hle : 1 / √(J.pairMeasure π π) ≤ recEnergy J S :=
      le_csSup (recEnergy_bddAbove J S) hmem
    have hspos : 0 < √(J.pairMeasure π π) := Real.sqrt_pos.mpr hpos
    exact (div_le_iff₀ hspos).mp hle
  calc J.pairMeasure (fun w => if w = i then 1 else 0) π
      ≤ q_max * 1 := by linarith
    _ ≤ q_max * (recEnergy J S * √(J.pairMeasure π π)) :=
        mul_le_mul_of_nonneg_left hrec hq_nn
    _ = (q_max * recEnergy J S) * √(J.pairMeasure π π) := by ring

/-- Free-box pair monotonicity (`Λ₁ ⊆ Λ₂`). -/
private lemma freeBox_pair_mono_bc {β : ℝ} (hβ : 0 ≤ β) {Λ₁ Λ₂ : Finset Site}
    (hsub : Λ₁ ⊆ Λ₂) {x y : Site} (hx : x ∈ Λ₁) (hy : y ∈ Λ₁) :
    boxExpect β Λ₁ 0 (fun σ => spin (σ x) * spin (σ y)) ≤
      boxExpect β Λ₂ 0 (fun σ => spin (σ x) * spin (σ y)) := by
  classical
  let J₁ : Λ₂ → Λ₂ → ℝ := fun u v =>
    if u.1 ∈ Λ₁ ∧ v.1 ∈ Λ₁ then coupling β u.1 v.1 else 0
  let J₂ : Λ₂ → Λ₂ → ℝ := fun u v => coupling β u.1 v.1
  have hmono := gibbsMean_spinProd_mono J₁ J₂
    (fun u v => by dsimp [J₁]; split_ifs; unfold coupling; split_ifs; exact hβ; exact le_rfl; exact le_rfl)
    (fun u v => by dsimp [J₁, J₂]; split_ifs; exact le_rfl; unfold coupling; split_ifs; exact hβ; exact le_rfl)
    (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl)
    (Pi.single ⟨x, hsub hx⟩ 1 + Pi.single ⟨y, hsub hy⟩ 1)
  let rest : Finset Site := Λ₂ \ Λ₁
  let eqv : (Λ₂ → Bool) ≃ (Λ₁ → Bool) × (rest → Bool) :=
    { toFun := fun σ => (fun u => σ ⟨u.1, hsub u.2⟩, fun u => σ ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩)
      invFun := fun p u =>
        if h : u.1 ∈ Λ₁ then p.1 ⟨u.1, h⟩ else p.2 ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, h⟩⟩
      left_inv := fun σ => by funext u; by_cases h : u.1 ∈ Λ₁ <;> simp [h]
      right_inv := fun ⟨σ₁, σ₂⟩ => by
        ext u
        · simp [u.2]
        · have hu : u.1 ∉ Λ₁ := (Finset.mem_sdiff.mp u.2).2; simp [hu] }
  have hw1 : ∀ σ : Λ₂ → Bool,
      weight J₁ (fun _ => 0) σ = weight (fun u v : Λ₁ => coupling β u.1 v.1) (fun _ => 0) (eqv σ).1 := by
    intro σ; unfold weight interaction; congr 1
    simp only [zero_mul, Finset.sum_const_zero, add_zero]; congr 1
    have hi : ∀ u : Λ₂,
        (∑ v : Λ₂, J₁ u v * (spin (σ u) * spin (σ v))) =
        if u.1 ∈ Λ₁ then ∑ v : Λ₁, coupling β u.1 v.1 * (spin (σ u) * spin (σ ⟨v.1, hsub v.2⟩)) else 0 := by
      intro u; by_cases hu : u.1 ∈ Λ₁
      · rw [if_pos hu]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : Λ₂ => v.1 ∈ Λ₁)]
        have h0 : ∑ v ∈ Finset.univ.filter (fun v : Λ₂ => ¬ v.1 ∈ Λ₁),
            J₁ u v * (spin (σ u) * spin (σ v)) = 0 :=
          Finset.sum_eq_zero fun v hv => by
            have hnv : ¬ v.1 ∈ Λ₁ := (Finset.mem_filter.mp hv).2
            simp [J₁, hnv]
        rw [h0, add_zero]
        refine Finset.sum_bij (fun v hv => ⟨v.1, (Finset.mem_filter.mp hv).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun v₁ _ v₂ _ h => Subtype.ext (Subtype.mk.inj h))
          (fun v _ => ⟨⟨v.1, hsub v.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩, rfl⟩)
          (fun v hv => by
            have hv1 : v.1 ∈ Λ₁ := (Finset.mem_filter.mp hv).2
            simp [J₁, hu, hv1])
      · rw [if_neg hu]
        exact Finset.sum_eq_zero fun v _ => by simp [J₁, hu]
    simp_rw [hi]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Λ₂ => u.1 ∈ Λ₁)]
    have h0 : ∑ u ∈ Finset.univ.filter (fun u : Λ₂ => ¬ u.1 ∈ Λ₁),
        (if u.1 ∈ Λ₁ then ∑ v : Λ₁, coupling β u.1 v.1 * (spin (σ u) * spin (σ ⟨v.1, hsub v.2⟩)) else 0) = 0 :=
      Finset.sum_eq_zero fun u hu => if_neg (Finset.mem_filter.mp hu).2
    rw [h0, add_zero]
    refine Finset.sum_bij (fun u hu => ⟨u.1, (Finset.mem_filter.mp hu).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun u₁ _ u₂ _ h => Subtype.ext (Subtype.mk.inj h))
      (fun u _ => ⟨⟨u.1, hsub u.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩, rfl⟩)
      (fun u hu => by
        have hu1 : u.1 ∈ Λ₁ := (Finset.mem_filter.mp hu).2
        rw [if_pos hu1]; rfl)
  have hZ1 : partitionFn J₁ (fun _ => 0) =
      (Fintype.card (rest → Bool) : ℝ) * partitionFn (fun u v : Λ₁ => coupling β u.1 v.1) (fun _ => 0) := by
    unfold partitionFn; rw [← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type]
    have hrew : ∀ p₁ p₂, weight J₁ (fun _ => 0) (eqv.symm (p₁, p₂)) =
        weight (fun u v : Λ₁ => coupling β u.1 v.1) (fun _ => 0) p₁ := fun p₁ p₂ => by
      simpa using hw1 (eqv.symm (p₁, p₂))
    simp_rw [hrew, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hN1 : (∑ σ : Λ₂ → Bool, weight J₁ (fun _ => 0) σ *
        spinProd (Pi.single ⟨x, hsub hx⟩ 1 + Pi.single ⟨y, hsub hy⟩ 1) σ) =
      (Fintype.card (rest → Bool) : ℝ) *
        (∑ σ₁ : Λ₁ → Bool, weight (fun u v : Λ₁ => coupling β u.1 v.1) (fun _ => 0) σ₁ *
          (spin (extend Λ₁ σ₁ x) * spin (extend Λ₁ σ₁ y))) := by
    rw [← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type]
    have hrew : ∀ p₁ p₂,
        weight J₁ (fun _ => 0) (eqv.symm (p₁, p₂)) *
          spinProd (Pi.single ⟨x, hsub hx⟩ 1 + Pi.single ⟨y, hsub hy⟩ 1) (eqv.symm (p₁, p₂)) =
        weight (fun u v : Λ₁ => coupling β u.1 v.1) (fun _ => 0) p₁ *
          (spin (extend Λ₁ p₁ x) * spin (extend Λ₁ p₁ y)) := fun p₁ p₂ => by
      have hw' : weight J₁ (fun _ => 0) (eqv.symm (p₁, p₂)) =
          weight (fun u v : Λ₁ => coupling β u.1 v.1) (fun _ => 0) p₁ := by
        simpa using hw1 (eqv.symm (p₁, p₂))
      rw [hw', spinProd_add, spinProd_single, spinProd_single]
      simp [eqv, extend, hx, hy]
    simp_rw [hrew, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hdec : gibbsMean J₁ (fun _ => 0) (spinProd (Pi.single ⟨x, hsub hx⟩ 1 + Pi.single ⟨y, hsub hy⟩ 1)) =
      boxExpect β Λ₁ 0 (fun σ => spin (σ x) * spin (σ y)) := by
    unfold boxExpect gibbsMean
    have hcard : (Fintype.card (rest → Bool) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [hN1, hZ1, mul_div_mul_left _ _ hcard]
    rfl
  have hrhs : gibbsMean J₂ (fun _ => 0) (spinProd (Pi.single ⟨x, hsub hx⟩ 1 + Pi.single ⟨y, hsub hy⟩ 1)) =
      boxExpect β Λ₂ 0 (fun σ => spin (σ x) * spin (σ y)) := by
    unfold boxExpect
    congr 1; funext σ
    rw [spinProd_add, spinProd_single, spinProd_single]
    simp [extend, hsub hx, hsub hy]
  rw [hdec, hrhs] at hmono
  exact hmono

/-- In any finite box `U`, `boxExpect β U 0 (σ_x σ_y) ≤ plusPair β x y ≤ plusBoxExpect β U (σ_x σ_y)`. -/
private lemma freeBox_le_plusPair_le_plusBox {β : ℝ} (hβ : 0 ≤ β)
    (hfree_lim : Tendsto (fun M : ℕ => boxLaw β (cube M) 0) atTop (𝓝 (fieldState β 0)))
    (hpair_free : ∀ x y : Site, plusPair β x y = stateCorr β 2 ![x, y])
    (U : Finset Site) {x y : Site} (hx : x ∈ U) (hy : y ∈ U) :
    boxExpect β U 0 (fun τ => spin (τ x) * spin (τ y)) ≤ plusPair β x y ∧
    plusPair β x y ≤ plusBoxExpect β U (fun τ => spin (τ x) * spin (τ y)) := by
  let obs : (Site → Bool) → ℝ := fun τ => spin (τ x) * spin (τ y)
  have hs : Continuous spin := continuous_of_discreteTopology
  have hobs_cont : Continuous obs :=
    (hs.comp (continuous_apply x)).mul (hs.comp (continuous_apply y))
  have hobs_bdd : ∀ τ : Site → Bool, |obs τ| ≤ 1 := fun τ => by
    dsimp [obs]; cases τ x <;> cases τ y <;> norm_num [spin]
  have hlim : Tendsto (fun M : ℕ => boxExpect β (cube M) 0 obs) atTop (𝓝 (plusPair β x y)) := by
    have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hfree_lim
      (BoundedContinuousFunction.ofNormedAddCommGroup obs hobs_cont 1 fun τ => by
        simpa [Real.norm_eq_abs] using hobs_bdd τ)
    have heq : (fun M : ℕ => ∫ τ, obs τ ∂(boxLaw β (cube M) 0 : Measure (Site → Bool))) =
        (fun M : ℕ => boxExpect β (cube M) 0 obs) :=
      funext fun M => integral_boxLaw_eq_boxExpect β (cube M) 0 obs hobs_cont hobs_bdd
    change Tendsto (fun M : ℕ => ∫ τ, obs τ ∂(boxLaw β (cube M) 0 : Measure (Site → Bool))) atTop
      (𝓝 (∫ τ, obs τ ∂(fieldState β 0 : Measure (Site → Bool)))) at ht
    rw [heq] at ht
    have hpp : plusPair β x y = ∫ τ, obs τ ∂(fieldState β 0 : Measure (Site → Bool)) := by
      rw [hpair_free x y]; unfold stateCorr
      have hprod : (fun σ : Site → Bool => ∏ i : Fin 2, spin (σ (![x, y] i))) = obs := by
        funext σ; simp [obs, Fin.prod_univ_two]
      simp_rw [hprod]; exact ht.limUnder_eq
    rwa [hpp]
  -- Pick `M₀` so that `U` and all neighbors of `U` lie inside `cube M` for `M ≥ M₀`
  let M₀ : ℕ := U.sup (fun w => supNorm w) + 2
  have hsub_ev : ∀ M ≥ M₀, U ⊆ cube M ∧ ∀ w ∈ U, neighbours w ⊆ cube M := by
    intro M hM
    have hw_in : ∀ w ∈ U, supNorm w ≤ M - 2 := fun w hw => by
      have h1 : supNorm w ≤ U.sup supNorm := Finset.le_sup (f := supNorm) hw
      have h2 : M₀ = U.sup supNorm + 2 := rfl
      omega
    refine ⟨fun w hw => ?_, fun w hw u hu => ?_⟩
    · simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc]
      intro i
      have h1 : (w i).natAbs ≤ M - 2 :=
        (Finset.le_sup (f := fun j : Fin 3 => (w j).natAbs) (Finset.mem_univ i)).trans (hw_in w hw)
      exact abs_le.mp ((Int.abs_eq_natAbs _).trans_le (Int.ofNat_le.mpr (by omega)))
    · have hadj : Adjacent w u := (AppA1Local261GProof.mem_neighbours_iff_adjacent w u).mp hu
      have hd1 : supDist u w ≤ 1 := by rw [supDist_symm_bc]; exact supDist_adj_le_one_bc hadj
      have hsn_u : supNorm u ≤ supDist u w + supNorm w := by
        have htri := supDist_triangle_bc u w 0
        simpa [supDist] using htri
      simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc]
      intro i
      have h1 : (u i).natAbs ≤ M :=
        (Finset.le_sup (f := fun j : Fin 3 => (u j).natAbs) (Finset.mem_univ i)).trans
          (hsn_u.trans (by have := hw_in w hw; omega))
      exact abs_le.mp ((Int.abs_eq_natAbs _).trans_le (Int.ofNat_le.mpr h1))
  refine ⟨ge_of_tendsto hlim ?_, le_of_tendsto hlim ?_⟩
  · exact Filter.eventually_atTop.mpr ⟨M₀, fun M hM =>
      freeBox_pair_mono_bc hβ (hsub_ev M hM).1 hx hy⟩
  · refine Filter.eventually_atTop.mpr ⟨M₀, fun M hM => ?_⟩
    obtain ⟨hU_sub, hnb_sub⟩ := hsub_ev M hM
    -- `boxExpect β (cube M) 0 obs ≤ plusBoxExpect β (cube M) obs ≤ plusBoxExpect β U obs`
    have hfree_le_plus : boxExpect β (cube M) 0 obs ≤ plusBoxExpect β (cube M) obs := by
      unfold plusBoxExpect boxExpect
      have hmono := gibbsMean_spinProd_mono
        (fun u v : cube M => coupling β u.1 v.1) (fun u v : cube M => coupling β u.1 v.1)
        (fun u v => by unfold coupling; split_ifs; exact hβ; exact le_rfl)
        (fun _ _ => le_rfl)
        (fun _ => 0) (fun u : cube M => boundaryField β (cube M) (fun _ => 1) u.1)
        (fun _ => le_rfl)
        (fun u => mul_nonneg hβ (Finset.sum_nonneg fun _ _ => zero_le_one))
        (Pi.single ⟨x, hU_sub hx⟩ 1 + Pi.single ⟨y, hU_sub hy⟩ 1)
      have hsp : (spinProd (Pi.single ⟨x, hU_sub hx⟩ 1 + Pi.single ⟨y, hU_sub hy⟩ 1) :
          (cube M → Bool) → ℝ) = fun σ => obs (extend (cube M) σ) := by
        funext σ; rw [spinProd_add, spinProd_single, spinProd_single]
        simp [obs, extend, hU_sub hx, hU_sub hy]
      rwa [hsp] at hmono
    exact hfree_le_plus.trans ((plusBox_pair_and_mean_antitone hβ hU_sub hnb_sub).1 x hx y hy)

/-- **Local plus-boundary upper bound for `condMeanOnConst`:**
if `F` is homogeneous in `closedCube z R`, `J ≤ F`, `Λ ⊆ closedCube z (R - 1)` (`1 ≤ R`),
`q ∈ Λ`, `ι q = some vq`, and `D` is disjoint from `Λ.image emb`, then
`J.condMeanOnConst D true (σ_{vq}) ≤ boxMean β Λ (boundaryField β Λ (fun _ => 1)) q`. -/
private lemma fg_condMeanOnConst_le_boxMean_plus {V : Type} [Fintype V] [DecidableEq V]
    (F J : FiniteGraph V) (ι : Site → Option V) (β : ℝ) (z : Site) (R : ℕ)
    (hR : 1 ≤ R) (hHom : IsHomogeneousInCube F ι β z R) (hJF : J.IsSubgraph F)
    (Λ : Finset Site) (hΛ : Λ ⊆ closedCube z (R - 1))
    (q : Site) (hq : q ∈ Λ) (vq : V) (hιq : ι q = some vq)
    (D : Finset V) (hD_disj : ∀ w ∈ Λ, ∀ vw : V, ι w = some vw → vw ∉ D) :
    J.condMeanOnConst D true (fun σ => spin (σ vq)) ≤
      boxMean β Λ (boundaryField β Λ (fun _ => 1)) q := by
  classical
  have hΛR : Λ ⊆ closedCube z R :=
    hΛ.trans (AppA1Local261GProof.closedCube_mono z (Nat.sub_le R 1))
  let emb : Site → V := fun w => (ι w).getD vq
  have hemb_eq : ∀ w ∈ closedCube z R, ι w = some (emb w) := fun w hw => by
    have hsome := hHom.emb_some w hw
    dsimp [emb]; cases h : ι w with
    | none => simp [h] at hsome
    | some v => rfl
  let Λ_V : Finset V := Λ.image emb
  let Out : Finset V := Finset.univ \ Λ_V
  have hD_sub : D ⊆ Out := by
    intro v hv
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, ?_⟩
    intro hin
    obtain ⟨w, hwΛ, hwv⟩ := Finset.mem_image.mp hin
    have hιw : ι w = some v := (hemb_eq w (hΛR hwΛ)).trans (congrArg some hwv)
    exact hD_disj w hwΛ v hιw hv
  have hstep1 : J.condMeanOnConst D true (fun σ => spin (σ vq)) ≤
      F.condMeanOnConst Out true (fun σ => spin (σ vq)) :=
    fg_condMeanOnConst_mono hJF hD_sub vq
  refine hstep1.trans (le_of_eq ?_)
  -- Exact identity `F.condMeanOnConst Out true (σ_{vq}) = boxMean β Λ (boundaryField β Λ 1) q`
  let p_in : V → Prop := fun v => v ∈ Λ_V
  have hbij : Function.Bijective (fun w : Λ => (⟨emb w.1, Finset.mem_image.mpr ⟨w.1, w.2, rfl⟩⟩ :
      {v : V // p_in v})) := by
    refine ⟨?_, ?_⟩
    · intro w₁ w₂ heq
      have hι : ι w₁.1 = ι w₂.1 :=
        (hemb_eq w₁.1 (hΛR w₁.2)).trans ((congrArg some (Subtype.mk.inj heq)).trans
          (hemb_eq w₂.1 (hΛR w₂.2)).symm)
      exact Subtype.ext (hHom.emb_inj w₁.1 (hΛR w₁.2) w₂.1 (hΛR w₂.2) hι)
    · rintro ⟨v, hv⟩
      obtain ⟨w, hwΛ, rfl⟩ := Finset.mem_image.mp hv
      exact ⟨⟨w, hwΛ⟩, rfl⟩
  let e_in : Λ ≃ {v : V // p_in v} := Equiv.ofBijective _ hbij
  let eqv_V : ({v : V // p_in v} → Bool) × ({v : V // ¬ p_in v} → Bool) ≃ (V → Bool) :=
    (Equiv.piEquivPiSubtypeProd p_in (fun _ => Bool)).symm
  let E_out : ℝ := (1 / 2 : ℝ) * ∑ u : {v : V // ¬ p_in v}, ∑ w : {v : V // ¬ p_in v}, F.J u.1 w.1
  let J_in : Λ → Λ → ℝ := fun u w => coupling β u.1 w.1
  let g_bdry : Λ → ℝ := fun u => boundaryField β Λ (fun _ => 1) u.1
  -- Compute `F.J (e_in u).1 (e_in w).1 = coupling β u.1 w.1` and boundary sum `= g_bdry u`
  have hJ_eq : ∀ u w : Λ, F.J (e_in u).1 (e_in w).1 = coupling β u.1 w.1 := fun u w => by
    have hu_lt : supDist u.1 z < R := by
      have := (mem_closedCube_iff_supDist z u.1 (R - 1)).mp (hΛ u.2); omega
    rw [hHom.interior_bonds u.1 hu_lt (e_in u).1 (hemb_eq u.1 (hΛR u.2)) (e_in w).1]
    unfold coupling
    have hiff : (∃ y ∈ closedCube z R, ι y = some (e_in w).1 ∧ Adjacent u.1 y) ↔ Adjacent u.1 w.1 := by
      refine ⟨?_, fun hadj => ⟨w.1, hΛR w.2, hemb_eq w.1 (hΛR w.2), hadj⟩⟩
      rintro ⟨y, hyR, hιy, hadj⟩
      have hyw : y = w.1 := hHom.emb_inj y hyR w.1 (hΛR w.2) (hιy.trans (hemb_eq w.1 (hΛR w.2)).symm)
      rwa [← hyw]
    by_cases hadj : Adjacent u.1 w.1 <;> simp [hadj, hiff]
  have hbdry_sum : ∀ u : Λ, ∑ w : {v : V // ¬ p_in v}, F.J (e_in u).1 w.1 = g_bdry u := by
    intro u
    have hu_lt : supDist u.1 z < R := by
      have := (mem_closedCube_iff_supDist z u.1 (R - 1)).mp (hΛ u.2); omega
    have hnb := hHom.interior_bonds u.1 hu_lt (e_in u).1 (hemb_eq u.1 (hΛR u.2))
    have hnbR : neighbours u.1 ⊆ closedCube z R := neighbours_sub_closedCube_bc (hΛ u.2) hR
    have hnb_out : ∀ y ∈ neighbours u.1 \ Λ, ¬ p_in (emb y) := fun y hy hin => by
      obtain ⟨w, hwΛ, hw_eq⟩ := Finset.mem_image.mp hin
      have hyR := hnbR (Finset.mem_sdiff.mp hy).1
      have heq := hHom.emb_inj w (hΛR hwΛ) y hyR
        ((hemb_eq w (hΛR hwΛ)).trans ((congrArg some hw_eq).trans (hemb_eq y hyR).symm))
      exact (Finset.mem_sdiff.mp hy).2 (heq ▸ hwΛ)
    let S_hit : Finset {v : V // ¬ p_in v} :=
      (neighbours u.1 \ Λ).attach.image fun y => ⟨emb y.1, hnb_out y.1 y.2⟩
    have hrestrict : ∑ w : {v : V // ¬ p_in v}, F.J (e_in u).1 w.1 =
        ∑ w ∈ S_hit, F.J (e_in u).1 w.1 := by
      symm; refine Finset.sum_subset (Finset.subset_univ S_hit) fun w _ hw => ?_
      rw [hnb w.1]; split_ifs with hex
      · exfalso; apply hw
        obtain ⟨y, hyR, hιy, hadj⟩ := hex
        have hy_nb : y ∈ neighbours u.1 := (AppA1Local261GProof.mem_neighbours_iff_adjacent u.1 y).mpr hadj
        have hy_nΛ : y ∉ Λ := fun hyΛ => by
          have hweq : emb y = w.1 := Option.some.inj ((hemb_eq y hyR).symm.trans hιy)
          exact w.2 (Finset.mem_image.mpr ⟨y, hyΛ, hweq⟩)
        refine Finset.mem_image.mpr ⟨⟨y, Finset.mem_sdiff.mpr ⟨hy_nb, hy_nΛ⟩⟩, Finset.mem_attach _ _, ?_⟩
        exact Subtype.ext (Option.some.inj ((hemb_eq y hyR).symm.trans hιy))
      · rfl
    rw [hrestrict]
    have hinj : ∀ y₁ ∈ (neighbours u.1 \ Λ).attach, ∀ y₂ ∈ (neighbours u.1 \ Λ).attach,
        (⟨emb y₁.1, hnb_out y₁.1 y₁.2⟩ : {v : V // ¬ p_in v}) = ⟨emb y₂.1, hnb_out y₂.1 y₂.2⟩ →
        y₁ = y₂ := fun y₁ _ y₂ _ heq => by
      have hy1R := hnbR (Finset.mem_sdiff.mp y₁.2).1
      have hy2R := hnbR (Finset.mem_sdiff.mp y₂.2).1
      exact Subtype.ext (hHom.emb_inj y₁.1 hy1R y₂.1 hy2R
        ((hemb_eq y₁.1 hy1R).trans ((congrArg some (Subtype.mk.inj heq)).trans (hemb_eq y₂.1 hy2R).symm)))
    rw [Finset.sum_image hinj]
    unfold g_bdry boundaryField
    rw [Finset.mul_sum, ← Finset.sum_attach (neighbours u.1 \ Λ)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hnb (emb y.1), if_pos ⟨y.1, hnbR (Finset.mem_sdiff.mp y.2).1,
      hemb_eq y.1 (hnbR (Finset.mem_sdiff.mp y.2).1),
      (AppA1Local261GProof.mem_neighbours_iff_adjacent u.1 y.1).mp (Finset.mem_sdiff.mp y.2).1⟩, mul_one]
  -- Weight factorization when spins on `Out` are constant `true`
  have hwt : ∀ σ : Λ → Bool,
      weight F.J 0 (eqv_V (fun u => σ (e_in.symm u), fun _ => true)) =
        Real.exp E_out * weight J_in g_bdry σ := by
    intro σ
    let τ : V → Bool := eqv_V (fun u => σ (e_in.symm u), fun _ => true)
    have hτ_in : ∀ u : Λ, τ (e_in u).1 = σ u := fun u => by
      have h1 : τ (e_in u).1 = σ (e_in.symm (e_in u)) := by
        dsimp [τ, eqv_V]; simp [Equiv.piEquivPiSubtypeProd, (e_in u).2]
      rwa [Equiv.symm_apply_apply] at h1
    have hτ_out : ∀ v : {v : V // ¬ p_in v}, τ v.1 = true := fun v => by
      dsimp [τ, eqv_V]; simp [Equiv.piEquivPiSubtypeProd, v.2]
    unfold weight interaction
    rw [← Real.exp_add]; congr 1
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    have hsplit : ∀ f : V → ℝ, ∑ v : V, f v =
        (∑ u : {v : V // p_in v}, f u.1) + ∑ u : {v : V // ¬ p_in v}, f u.1 :=
      fun f => by convert (Fintype.sum_subtype_add_sum_subtype p_in f).symm
    rw [hsplit]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h_ii : ∑ u : {v : V // p_in v}, ∑ w : {v : V // p_in v}, F.J u.1 w.1 * (spin (τ u.1) * spin (τ w.1)) =
        ∑ u : Λ, ∑ w : Λ, J_in u w * (spin (σ u) * spin (σ w)) := by
      rw [← Equiv.sum_comp e_in]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Equiv.sum_comp e_in]
      refine Finset.sum_congr rfl fun w _ => by rw [hJ_eq u w, hτ_in u, hτ_in w]
    have h_io : ∑ u : {v : V // p_in v}, ∑ w : {v : V // ¬ p_in v}, F.J u.1 w.1 * (spin (τ u.1) * spin (τ w.1)) =
        ∑ u : Λ, g_bdry u * spin (σ u) := by
      rw [← Equiv.sum_comp e_in]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← hbdry_sum u, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => by rw [hτ_in u, hτ_out w]; simp [spin]
    have h_oi : ∑ u : {v : V // ¬ p_in v}, ∑ w : {v : V // p_in v}, F.J u.1 w.1 * (spin (τ u.1) * spin (τ w.1)) =
        ∑ u : Λ, g_bdry u * spin (σ u) := by
      rw [Finset.sum_comm, ← h_io]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by
        rw [F.symm w.1 u.1]; ring
    have h_oo : ∑ u : {v : V // ¬ p_in v}, ∑ w : {v : V // ¬ p_in v}, F.J u.1 w.1 * (spin (τ u.1) * spin (τ w.1)) =
        ∑ u : {v : V // ¬ p_in v}, ∑ w : {v : V // ¬ p_in v}, F.J u.1 w.1 :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by
        rw [hτ_out u, hτ_out w]; simp [spin]
    rw [h_ii, h_io, h_oi, h_oo]
    dsimp [E_out]; ring
  -- Evaluate `F.condMeanOnConst Out true (σ_{vq})`
  have hvq_eq : (e_in ⟨q, hq⟩).1 = vq :=
    Option.some.inj ((hemb_eq q (hΛR hq)).symm.trans hιq)
  unfold FiniteGraph.condMeanOnConst boxMean boxExpect gibbsMean partitionFn
  have hcond_iff : ∀ p : ({v : V // p_in v} → Bool) × ({v : V // ¬ p_in v} → Bool),
      (∀ v ∈ Out, eqv_V p v = true) ↔ p.2 = fun _ => true := fun ⟨ξ, η⟩ => by
    constructor
    · intro h; funext u
      have hu : u.1 ∈ Out := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, u.2⟩
      have h1 := h u.1 hu
      dsimp [eqv_V] at h1; simpa [Equiv.piEquivPiSubtypeProd, u.2] using h1
    · intro h v hv
      have hnp : ¬ p_in v := (Finset.mem_sdiff.mp hv).2
      dsimp [eqv_V]; simp only [Equiv.piEquivPiSubtypeProd, Equiv.coe_fn_symm_mk, dif_neg hnp]
      exact congrFun h ⟨v, hnp⟩
  have hnum : (∑ τ : V → Bool, if ∀ v ∈ Out, τ v = true then weight F.J 0 τ * spin (τ vq) else 0) =
      Real.exp E_out * ∑ σ : Λ → Bool, weight J_in g_bdry σ * spin (extend Λ σ q) := by
    rw [← Equiv.sum_comp eqv_V, Fintype.sum_prod_type]
    simp_rw [hcond_iff]
    have hinner : ∀ ξ : {v : V // p_in v} → Bool,
        (∑ η : {v : V // ¬ p_in v} → Bool,
          if η = (fun _ => true) then weight F.J 0 (eqv_V (ξ, η)) * spin (eqv_V (ξ, η) vq) else 0) =
        weight F.J 0 (eqv_V (ξ, fun _ => true)) * spin (eqv_V (ξ, fun _ => true) vq) := fun ξ =>
      Finset.sum_ite_eq' Finset.univ (fun _ => true) _ |>.trans (if_pos (Finset.mem_univ _))
    simp_rw [hinner]
    let e_fun : (Λ → Bool) ≃ ({v : V // p_in v} → Bool) := Equiv.arrowCongr e_in (Equiv.refl Bool)
    rw [← Equiv.sum_comp e_fun, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hefun : e_fun σ = fun u => σ (e_in.symm u) := rfl
    rw [hefun, hwt σ, mul_assoc]
    congr 2
    rw [← hvq_eq]
    dsimp [eqv_V, extend]
    simp [Equiv.piEquivPiSubtypeProd, (e_in ⟨q, hq⟩).2, hq]
  have hden : (∑ τ : V → Bool, if ∀ v ∈ Out, τ v = true then weight F.J 0 τ else 0) =
      Real.exp E_out * ∑ σ : Λ → Bool, weight J_in g_bdry σ := by
    rw [← Equiv.sum_comp eqv_V, Fintype.sum_prod_type]
    simp_rw [hcond_iff]
    have hinner : ∀ ξ : {v : V // p_in v} → Bool,
        (∑ η : {v : V // ¬ p_in v} → Bool,
          if η = (fun _ => true) then weight F.J 0 (eqv_V (ξ, η)) else 0) =
        weight F.J 0 (eqv_V (ξ, fun _ => true)) := fun ξ =>
      Finset.sum_ite_eq' Finset.univ (fun _ => true) _ |>.trans (if_pos (Finset.mem_univ _))
    simp_rw [hinner]
    let e_fun : (Λ → Bool) ≃ ({v : V // p_in v} → Bool) := Equiv.arrowCongr e_in (Equiv.refl Bool)
    rw [← Equiv.sum_comp e_fun, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    exact hwt σ
  change (∑ τ : V → Bool, if ∀ v ∈ Out, τ v = true then weight F.J 0 τ * spin (τ vq) else 0) /
      (∑ τ : V → Bool, if ∀ v ∈ Out, τ v = true then weight F.J 0 τ else 0) = _
  rw [hnum, hden, mul_div_mul_left _ _ (Real.exp_pos E_out).ne']

/-- Every `x ∈ bandCell x₀ u` has `supDist x z` within an interval of length `u`,
so `{t ∈ I | ∃ q ∈ bandCell x₀ u, supDist q z = t}` has cardinality `≤ u`. -/
private lemma bandCell_layers_card_le (S : Finset ℕ) (z x₀ : Site) (u : ℕ) (hu : 1 ≤ u)
    (hS : ∀ t ∈ S, ∃ q ∈ bandCell x₀ u, supDist q z = t) :
    S.card ≤ u := by
  by_cases hne : S.Nonempty
  · let t₀ := S.min' hne
    have ht0_mem : t₀ ∈ S := Finset.min'_mem S hne
    obtain ⟨q₀, hq0_in, hq0_d⟩ := hS t₀ ht0_mem
    have hsub : S ⊆ Finset.Ico t₀ (t₀ + u) := by
      intro t ht
      have ht_ge : t₀ ≤ t := Finset.min'_le S t ht
      obtain ⟨q, hq_in, hq_d⟩ := hS t ht
      have hlt : supDist q q₀ < u := bandCell_supDist_lt hq_in hq0_in
      have htri := supDist_triangle_bc q q₀ z
      exact Finset.mem_Ico.mpr ⟨ht_ge, by omega⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega

/-- Counting failing cubes at scale `k` from `bandLoss F J ι z m ν₀ = K`:
if `fail_k` is the set of `x ∈ bandGridCorners z m (2^k)` with
`F.pairMeasure α_x α_x - J.pairMeasure α_x α_x > (2^k / m)^{ν₀} * A_{2^k}`, then
`(fail_k.card : ℝ) ≤ c_A⁻¹ * K * ((m : ℝ) / (2^k : ℝ)) ^ (3 + 2 * ν₀ - pMinus)`. -/
private lemma failing_cubes_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (F J : FiniteGraph V) (ι : Site → Option V) (z : Site) (m k : ℕ)
    {pMinus c_A ν₀ : ℝ} (hc_A : 0 < c_A) (hJF : J.IsSubgraph F)
    (hm : 1 ≤ m) (hk : k ≤ Nat.log 2 m)
    (hA_pos : ∀ r, 0 < criticalA r)
    (hA_lo : c_A * ((m : ℝ) / ((2 ^ k : ℕ) : ℝ)) ^ pMinus ≤ criticalA (2 ^ k) / criticalA m) :
    let u : ℕ := 2 ^ k
    let fail_k : Finset Site := (bandGridCorners z m u).filter fun x =>
      let α := embeddedUniform ι (bandCell x u)
      ((u : ℝ) / (m : ℝ)) ^ ν₀ * criticalA u < F.pairMeasure α α - J.pairMeasure α α
    (fail_k.card : ℝ) ≤
      c_A⁻¹ * bandLoss F J ι z m ν₀ * ((m : ℝ) / ((2 ^ k : ℕ) : ℝ)) ^ (3 + 2 * ν₀ - pMinus) := by
  intro u fail_k
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hu_pos : (0 : ℝ) < (u : ℝ) := by positivity
  have hAm_pos : 0 < criticalA m := hA_pos m
  have hAu_pos : 0 < criticalA u := hA_pos u
  have hdiff_nn : ∀ (r : ℕ) (x : Site),
      0 ≤ F.pairMeasure (embeddedUniform ι (bandCell x r)) (embeddedUniform ι (bandCell x r)) -
          J.pairMeasure (embeddedUniform ι (bandCell x r)) (embeddedUniform ι (bandCell x r)) := by
    intro r x
    have hnn : ∀ v, 0 ≤ embeddedUniform ι (bandCell x r) v := fun v =>
      Finset.sum_nonneg fun y _ => by unfold uniformWeight; split_ifs <;> positivity
    unfold FiniteGraph.pairMeasure
    rw [sub_nonneg]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (fg_pair_mono hJF a b) (mul_nonneg (hnn a) (hnn b))
  -- Lower bound `bandLoss` by the single term `j = k` and sum over `fail_k`
  have hk_mem : k ∈ Finset.range (Nat.log 2 m + 1) := Finset.mem_range.mpr (by omega)
  have hloss_ge : ((u : ℝ) / (m : ℝ)) ^ (3 + ν₀) *
      ∑ x ∈ fail_k,
        (F.pairMeasure (embeddedUniform ι (bandCell x u)) (embeddedUniform ι (bandCell x u)) -
         J.pairMeasure (embeddedUniform ι (bandCell x u)) (embeddedUniform ι (bandCell x u))) /
          criticalA m ≤
      bandLoss F J ι z m ν₀ := by
    unfold bandLoss
    have hterm_nn : ∀ j ∈ Finset.range (Nat.log 2 m + 1),
        0 ≤ (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ (3 + ν₀) *
          ∑ x ∈ bandGridCorners z m (2 ^ j),
            (F.pairMeasure (fun v => ∑ y ∈ bandCell x (2 ^ j),
                if ι y = some v then uniformWeight (bandCell x (2 ^ j)) y else 0)
              (fun v => ∑ y ∈ bandCell x (2 ^ j),
                if ι y = some v then uniformWeight (bandCell x (2 ^ j)) y else 0) -
             J.pairMeasure (fun v => ∑ y ∈ bandCell x (2 ^ j),
                if ι y = some v then uniformWeight (bandCell x (2 ^ j)) y else 0)
              (fun v => ∑ y ∈ bandCell x (2 ^ j),
                if ι y = some v then uniformWeight (bandCell x (2 ^ j)) y else 0)) / criticalA m := by
      intro j _
      refine mul_nonneg (Real.rpow_nonneg (by positivity) _) (Finset.sum_nonneg fun x _ => ?_)
      exact div_nonneg (hdiff_nn (2 ^ j) x) hAm_pos.le
    have h1 := Finset.single_le_sum hterm_nn hk_mem
    have h2 : ∑ x ∈ fail_k,
        (F.pairMeasure (embeddedUniform ι (bandCell x u)) (embeddedUniform ι (bandCell x u)) -
         J.pairMeasure (embeddedUniform ι (bandCell x u)) (embeddedUniform ι (bandCell x u))) /
          criticalA m ≤
        ∑ x ∈ bandGridCorners z m u,
          (F.pairMeasure (embeddedUniform ι (bandCell x u)) (embeddedUniform ι (bandCell x u)) -
           J.pairMeasure (embeddedUniform ι (bandCell x u)) (embeddedUniform ι (bandCell x u))) /
            criticalA m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ =>
        div_nonneg (hdiff_nn u x) hAm_pos.le
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (div_nonneg hu_pos.le hm_pos.le) (3 + ν₀))
    change _ ≤ 1 + _
    have h1' : ((u : ℝ) / (m : ℝ)) ^ (3 + ν₀) *
        ∑ x ∈ bandGridCorners z m u,
          (F.pairMeasure (embeddedUniform ι (bandCell x u)) (embeddedUniform ι (bandCell x u)) -
           J.pairMeasure (embeddedUniform ι (bandCell x u)) (embeddedUniform ι (bandCell x u))) /
            criticalA m ≤ _ := h1
    linarith
  have hfail_lb : (fail_k.card : ℝ) * (c_A * ((u : ℝ) / (m : ℝ)) ^ (3 + 2 * ν₀ - pMinus)) ≤
      bandLoss F J ι z m ν₀ := by
    have hpt : ∀ x ∈ fail_k,
        ((u : ℝ) / (m : ℝ)) ^ ν₀ * (criticalA u / criticalA m) ≤
        (F.pairMeasure (embeddedUniform ι (bandCell x u)) (embeddedUniform ι (bandCell x u)) -
         J.pairMeasure (embeddedUniform ι (bandCell x u)) (embeddedUniform ι (bandCell x u))) /
          criticalA m := fun x hx => by
      have hgt := (Finset.mem_filter.mp hx).2
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hgt.le hAm_pos.le
    have hsum_lb : (fail_k.card : ℝ) * (((u : ℝ) / (m : ℝ)) ^ ν₀ * (criticalA u / criticalA m)) ≤
        ∑ x ∈ fail_k,
          (F.pairMeasure (embeddedUniform ι (bandCell x u)) (embeddedUniform ι (bandCell x u)) -
           J.pairMeasure (embeddedUniform ι (bandCell x u)) (embeddedUniform ι (bandCell x u))) /
            criticalA m := by
      calc (fail_k.card : ℝ) * (((u : ℝ) / (m : ℝ)) ^ ν₀ * (criticalA u / criticalA m))
          = ∑ _x ∈ fail_k, (((u : ℝ) / (m : ℝ)) ^ ν₀ * (criticalA u / criticalA m)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hpt
    have hprod_lb : ((u : ℝ) / (m : ℝ)) ^ (3 + ν₀) *
        ((fail_k.card : ℝ) * (((u : ℝ) / (m : ℝ)) ^ ν₀ * (criticalA u / criticalA m))) ≤
        bandLoss F J ι z m ν₀ :=
      (mul_le_mul_of_nonneg_left hsum_lb (Real.rpow_nonneg (by positivity) _)).trans hloss_ge
    have hum_pos : 0 < (u : ℝ) / (m : ℝ) := div_pos hu_pos hm_pos
    have hmu_eq : ((m : ℝ) / (u : ℝ)) ^ pMinus = ((u : ℝ) / (m : ℝ)) ^ (-pMinus) := by
      rw [Real.rpow_neg hum_pos.le, ← Real.inv_rpow hum_pos.le, inv_div]
    have hexp : ((u : ℝ) / (m : ℝ)) ^ (3 + ν₀) * ((u : ℝ) / (m : ℝ)) ^ ν₀ *
        ((m : ℝ) / (u : ℝ)) ^ pMinus = ((u : ℝ) / (m : ℝ)) ^ (3 + 2 * ν₀ - pMinus) := by
      rw [hmu_eq, ← Real.rpow_add hum_pos, ← Real.rpow_add hum_pos]; congr 1; ring
    have h2 : (fail_k.card : ℝ) * (c_A * ((u : ℝ) / (m : ℝ)) ^ (3 + 2 * ν₀ - pMinus)) ≤
        ((u : ℝ) / (m : ℝ)) ^ (3 + ν₀) *
          ((fail_k.card : ℝ) * (((u : ℝ) / (m : ℝ)) ^ ν₀ * (criticalA u / criticalA m))) := by
      calc (fail_k.card : ℝ) * (c_A * ((u : ℝ) / (m : ℝ)) ^ (3 + 2 * ν₀ - pMinus))
          = (fail_k.card : ℝ) * (((u : ℝ) / (m : ℝ)) ^ (3 + ν₀) * ((u : ℝ) / (m : ℝ)) ^ ν₀ *
              (c_A * ((m : ℝ) / (u : ℝ)) ^ pMinus)) := by rw [← hexp]; ring
        _ ≤ (fail_k.card : ℝ) * (((u : ℝ) / (m : ℝ)) ^ (3 + ν₀) * ((u : ℝ) / (m : ℝ)) ^ ν₀ *
              (criticalA u / criticalA m)) := by
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              exact mul_le_mul_of_nonneg_left hA_lo (by positivity)
        _ = _ := by ring
    exact h2.trans hprod_lb
  have hpos_fac : 0 < c_A * ((u : ℝ) / (m : ℝ)) ^ (3 + 2 * ν₀ - pMinus) :=
    mul_pos hc_A (Real.rpow_pos_of_pos (div_pos hu_pos hm_pos) _)
  have hdiv := (le_div_iff₀ hpos_fac).mpr hfail_lb
  have hinv_pow : (((u : ℝ) / (m : ℝ)) ^ (3 + 2 * ν₀ - pMinus))⁻¹ =
      ((m : ℝ) / (u : ℝ)) ^ (3 + 2 * ν₀ - pMinus) := by
    rw [← Real.inv_rpow (div_nonneg hu_pos.le hm_pos.le), inv_div]
  calc (fail_k.card : ℝ)
      ≤ bandLoss F J ι z m ν₀ / (c_A * ((u : ℝ) / (m : ℝ)) ^ (3 + 2 * ν₀ - pMinus)) := hdiv
    _ = c_A⁻¹ * bandLoss F J ι z m ν₀ * (((u : ℝ) / (m : ℝ)) ^ (3 + 2 * ν₀ - pMinus))⁻¹ := by
        rw [div_eq_mul_inv, mul_inv]; ring
    _ = _ := by rw [hinv_pow]

/-- Any `bandCell x (2 ^ (k + 1))` is covered by `8` half-side dyadic child cells of side `2 ^ k`! -/
private lemma bandCell_eight_children (x : Site) (k : ℕ) :
    let u' : ℕ := 2 ^ k
    ∃ children : Finset Site,
      children.card ≤ 8 ∧
      (∀ q ∈ bandCell x (2 ^ (k + 1)), ∃ c ∈ children, q ∈ bandCell c u') ∧
      (∀ (z : Site), (∀ i : Fin 3, ((2 ^ (k + 1) : ℕ) : ℤ) ∣ x i - z i) →
        ∀ c ∈ children, ∀ i : Fin 3, ((u' : ℕ) : ℤ) ∣ c i - z i) := by
  intro u'
  let children : Finset Site := (Fintype.piFinset fun _ : Fin 3 => ({0, 1} : Finset ℕ)).image
    fun e i => x i + (e i : ℤ) * (u' : ℤ)
  have hcard : children.card ≤ 8 := by
    refine (Finset.card_image_le).trans ?_
    rw [Fintype.card_piFinset]
    norm_num
  refine ⟨children, hcard, ?_, ?_⟩
  · intro q hq
    rw [mem_bandCell_iff] at hq
    let e : Fin 3 → ℕ := fun i => if q i < x i + (u' : ℤ) then 0 else 1
    have he_mem : e ∈ Fintype.piFinset fun _ : Fin 3 => ({0, 1} : Finset ℕ) := by
      rw [Fintype.mem_piFinset]; intro i; dsimp [e]; split_ifs <;> simp
    let c : Site := fun i => x i + (e i : ℤ) * (u' : ℤ)
    refine ⟨c, Finset.mem_image.mpr ⟨e, he_mem, rfl⟩, ?_⟩
    rw [mem_bandCell_iff]
    intro i
    have hi := hq i
    have h2u : ((2 ^ (k + 1) : ℕ) : ℤ) = 2 * (u' : ℤ) := by
      dsimp [u']; push_cast; rw [pow_succ]; ring
    dsimp [c, e]
    split_ifs with hlt
    · simp only [Nat.cast_zero, zero_mul, add_zero]; exact ⟨hi.1, hlt⟩
    · simp only [Nat.cast_one, one_mul]; omega
  · intro z hdvd c hc i
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hc
    rcases hdvd i with ⟨q, hq⟩
    have h2u : ((2 ^ (k + 1) : ℕ) : ℤ) = 2 * (u' : ℤ) := by
      dsimp [u']; push_cast; rw [pow_succ]; ring
    refine ⟨2 * q + (e i : ℤ), ?_⟩
    dsimp only; rw [h2u] at hq; linarith

/-! ### 2. Homogeneous-Cube `(J1)` Pair Comparison and Passing-Cube Hypotheses at Radius `15 * m` -/

-- Helper: `sum_criticalA_closedCube_le'` bounds `∑_{w ∈ Q_R(y)} A_{max 1 (supDist y w)} ≤ 28 C_A R^3 A_R`.

/-- Cleaner version of `sum_criticalA_closedCube_le` without requiring `1 < pPlus`:
uses `1 + 27 = 28` directly since `∑_{d=1}^R d^{2 - pPlus} ≤ R^{3 - pPlus}`! -/
private lemma sum_criticalA_closedCube_le' {pPlus C_A : ℝ}
    (hpP : pPlus < 2) (hC_A : 0 < C_A)
    (hA_pos : ∀ r, 0 < criticalA r)
    (hA_hi : ∀ r r' : ℕ, 1 ≤ r → r ≤ r' →
      criticalA r / criticalA r' ≤ C_A * ((r' : ℝ) / (r : ℝ)) ^ pPlus)
    (y : Site) (R : ℕ) (hR : 1 ≤ R) :
    ∑ w ∈ closedCube y R, criticalA (max 1 (supDist y w)) ≤
      28 * C_A * (R : ℝ) ^ 3 * criticalA R := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hAR_pos : 0 < criticalA R := hA_pos R
  have hpart : ∑ w ∈ closedCube y R, criticalA (max 1 (supDist y w)) =
      ∑ d ∈ Finset.Icc 0 R,
        ((closedCube y R).filter fun w => supDist y w = d).card * criticalA (max 1 d) := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := closedCube y R) (t := Finset.Icc 0 R)
      (g := fun w => supDist y w) (f := fun w => criticalA (max 1 (supDist y w)))
      (fun w hw => Finset.mem_Icc.mpr ⟨Nat.zero_le _, by
        rw [supDist_symm_bc]; exact (mem_closedCube_iff_supDist y w R).mp hw⟩)
    rw [← h1]
    refine Finset.sum_congr rfl fun d _ => ?_
    calc ∑ w ∈ (closedCube y R).filter (fun w => supDist y w = d), criticalA (max 1 (supDist y w))
        = ∑ _w ∈ (closedCube y R).filter (fun w => supDist y w = d), criticalA (max 1 d) :=
            Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hpart, Finset.Icc_eq_cons_Ioc (Nat.zero_le R), Finset.sum_cons]
  have hcard0 : ((closedCube y R).filter fun w => supDist y w = 0).card ≤ 1 := by
    have hsub : (closedCube y R).filter (fun w => supDist y w = 0) ⊆ {y} := by
      intro w hw; rw [Finset.mem_singleton]
      by_contra hne
      have := supDist_pos_of_ne_bc (Ne.symm hne)
      have h0 := (Finset.mem_filter.mp hw).2; omega
    exact (Finset.card_le_card hsub).trans (by simp)
  have hA1 : criticalA 1 ≤ C_A * (R : ℝ) ^ 3 * criticalA R := by
    have h1 := (div_le_iff₀ hAR_pos).mp (hA_hi 1 R le_rfl hR)
    simp only [Nat.cast_one, div_one] at h1
    have hpow : (R : ℝ) ^ pPlus ≤ (R : ℝ) ^ (3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hR) (by linarith)
    rw [show (R : ℝ) ^ (3 : ℝ) = (R : ℝ) ^ 3 by norm_cast] at hpow
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC_A.le) hAR_pos.le)
  have hterm0 : (((closedCube y R).filter fun w => supDist y w = 0).card : ℝ) *
      criticalA (max 1 0) ≤ C_A * (R : ℝ) ^ 3 * criticalA R := by
    have hle1 : (((closedCube y R).filter fun w => supDist y w = 0).card : ℝ) ≤ 1 := by exact_mod_cast hcard0
    simpa using (mul_le_mul_of_nonneg_right hle1 (hA_pos 1).le).trans (by simpa using hA1)
  have hshell : ∀ d ∈ Finset.Ioc 0 R,
      (((closedCube y R).filter fun w => supDist y w = d).card : ℝ) * criticalA (max 1 d) ≤
        27 * C_A * (R : ℝ) ^ pPlus * criticalA R * (d : ℝ) ^ (2 - pPlus) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Ioc.mp hd).1
    have hdR : d ≤ R := (Finset.mem_Ioc.mp hd).2
    have hsub : (closedCube y R).filter (fun w => supDist y w = d) ⊆
        closedCube y d \ closedCube y (d - 1) := by
      intro w hw
      have hdw := (Finset.mem_filter.mp hw).2
      rw [supDist_symm_bc] at hdw
      rw [Finset.mem_sdiff, mem_closedCube_iff_supDist, mem_closedCube_iff_supDist]; omega
    have hsub2 : closedCube y (d - 1) ⊆ closedCube y d :=
      AppA1Local261GProof.closedCube_mono y (Nat.sub_le d 1)
    have hcard_d : ((closedCube y R).filter fun w => supDist y w = d).card ≤ 27 * d ^ 2 := by
      have h1 := (Finset.card_le_card hsub).trans (le_of_eq (Finset.card_sdiff_of_subset hsub2))
      rw [card_closedCube_eq, card_closedCube_eq] at h1
      have h2 : (2 * d + 1) ^ 3 - (2 * (d - 1) + 1) ^ 3 ≤ 27 * d ^ 2 := by
        have hdm : 2 * (d - 1) + 1 = 2 * d - 1 := by omega
        rw [hdm]
        zify [show 1 ≤ 2 * d by omega, show (2 * d - 1) ^ 3 ≤ (2 * d + 1) ^ 3 by
          exact Nat.pow_le_pow_left (by omega) 3]
        nlinarith
      exact h1.trans h2
    have hAd : criticalA (max 1 d) ≤ C_A * ((R : ℝ) / (d : ℝ)) ^ pPlus * criticalA R := by
      rw [max_eq_right hd1]
      exact (div_le_iff₀ hAR_pos).mp (hA_hi d R hd1 hdR)
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    calc (((closedCube y R).filter fun w => supDist y w = d).card : ℝ) * criticalA (max 1 d)
        ≤ (27 * (d : ℝ) ^ 2) * (C_A * ((R : ℝ) / (d : ℝ)) ^ pPlus * criticalA R) :=
          mul_le_mul (by exact_mod_cast hcard_d) hAd (hA_pos _).le (by positivity)
      _ = 27 * C_A * (R : ℝ) ^ pPlus * criticalA R * ((d : ℝ) ^ 2 * ((d : ℝ) ^ pPlus)⁻¹) := by
          rw [Real.div_rpow hR_pos.le hd_pos.le, div_eq_mul_inv]; ring
      _ = 27 * C_A * (R : ℝ) ^ pPlus * criticalA R * (d : ℝ) ^ (2 - pPlus) := by
          congr 1
          rw [show (d : ℝ) ^ 2 = (d : ℝ) ^ (2 : ℝ) by norm_cast,
              ← Real.rpow_neg hd_pos.le, ← Real.rpow_add hd_pos, sub_eq_add_neg]
  have hsum_pow : ∑ d ∈ Finset.Ioc 0 R, (d : ℝ) ^ (2 - pPlus) ≤ (R : ℝ) ^ (3 - pPlus) := by
    calc ∑ d ∈ Finset.Ioc 0 R, (d : ℝ) ^ (2 - pPlus)
        ≤ ∑ _d ∈ Finset.Ioc 0 R, (R : ℝ) ^ (2 - pPlus) :=
          Finset.sum_le_sum fun d hd =>
            Real.rpow_le_rpow (Nat.cast_nonneg d) (by exact_mod_cast (Finset.mem_Ioc.mp hd).2) (by linarith)
      _ = (R : ℝ) * (R : ℝ) ^ (2 - pPlus) := by
          rw [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
      _ = (R : ℝ) ^ (1 : ℝ) * (R : ℝ) ^ (2 - pPlus) := by rw [Real.rpow_one]
      _ = (R : ℝ) ^ (3 - pPlus) := by rw [← Real.rpow_add hR_pos]; congr 1; ring
  have hsum_shell : ∑ d ∈ Finset.Ioc 0 R,
      (((closedCube y R).filter fun w => supDist y w = d).card : ℝ) * criticalA (max 1 d) ≤
      27 * C_A * (R : ℝ) ^ 3 * criticalA R := by
    calc ∑ d ∈ Finset.Ioc 0 R,
            (((closedCube y R).filter fun w => supDist y w = d).card : ℝ) * criticalA (max 1 d)
        ≤ ∑ d ∈ Finset.Ioc 0 R,
            27 * C_A * (R : ℝ) ^ pPlus * criticalA R * (d : ℝ) ^ (2 - pPlus) :=
          Finset.sum_le_sum hshell
      _ = 27 * C_A * (R : ℝ) ^ pPlus * criticalA R * ∑ d ∈ Finset.Ioc 0 R, (d : ℝ) ^ (2 - pPlus) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 27 * C_A * (R : ℝ) ^ pPlus * criticalA R * (R : ℝ) ^ (3 - pPlus) :=
          mul_le_mul_of_nonneg_left hsum_pow (by positivity)
      _ = 27 * C_A * ((R : ℝ) ^ pPlus * (R : ℝ) ^ (3 - pPlus)) * criticalA R := by ring
      _ = 27 * C_A * (R : ℝ) ^ 3 * criticalA R := by
          rw [← Real.rpow_add hR_pos, add_sub_cancel, show (R : ℝ) ^ (3 : ℝ) = (R : ℝ) ^ 3 by norm_cast]
  linarith

/-- Helper: `F.pairMeasure (δ_vy) (embeddedUniform ι B)` written as a site average over `B`
when `B ⊆ closedCube z R` and `F` is homogeneous in `closedCube z R`. -/
private lemma pairMeasure_delta_embeddedUniform_eq {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (ι : Site → Option V) (β : ℝ) (z : Site) (R : ℕ)
    (hHom : IsHomogeneousInCube F ι β z R) (B : Finset Site) (hB : B ⊆ closedCube z R)
    (v_default : V) (vy : V) :
    let emb : Site → V := fun w => (ι w).getD v_default
    F.pairMeasure (fun v => if v = vy then 1 else 0) (embeddedUniform ι B) =
      (B.card : ℝ)⁻¹ * ∑ w ∈ B, F.pair vy (emb w) := by
  intro emb
  have hemb_eq : ∀ w ∈ closedCube z R, ι w = some (emb w) := fun w hw => by
    have hsome := hHom.emb_some w hw
    dsimp [emb]; cases h : ι w with
    | none => simp [h] at hsome
    | some v => rfl
  unfold FiniteGraph.pairMeasure embeddedUniform embeddedWeight
  rw [Finset.sum_eq_single vy (fun a _ ha => by simp [ha])
    (fun h => absurd (Finset.mem_univ vy) h)]
  simp only [↓reduceIte, one_mul]
  have h1 : ∀ b : V,
      (∑ w ∈ B, if ι w = some b then uniformWeight B w else 0) * F.pair vy b =
      ∑ w ∈ B, (if ι w = some b then uniformWeight B w * F.pair vy b else 0) := fun b => by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Finset.sum_eq_single (emb w)]
  · rw [hemb_eq w (hB hw), if_pos rfl]
    unfold uniformWeight; rw [if_pos hw]
  · intro b _ hb
    rw [hemb_eq w (hB hw), if_neg (fun h => hb (Option.some.inj h).symm)]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper: `F.pairMeasure α α = ∑ w ∈ B, uniformWeight B w * F.pairMeasure δ_{emb w} α`. -/
private lemma pairMeasure_embeddedUniform_self_eq {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (ι : Site → Option V) (β : ℝ) (z : Site) (R : ℕ)
    (hHom : IsHomogeneousInCube F ι β z R) (B : Finset Site) (hB : B ⊆ closedCube z R)
    (v_default : V) :
    let emb : Site → V := fun w => (ι w).getD v_default
    let α := embeddedUniform ι B
    F.pairMeasure α α =
      ∑ w ∈ B, uniformWeight B w * F.pairMeasure (fun v => if v = emb w then 1 else 0) α := by
  intro emb α
  have hemb_eq : ∀ w ∈ closedCube z R, ι w = some (emb w) := fun w hw => by
    have hsome := hHom.emb_some w hw
    dsimp [emb]; cases h : ι w with
    | none => simp [h] at hsome
    | some v => rfl
  unfold FiniteGraph.pairMeasure
  have h1 : ∀ a b : V, α a * α b * F.pair a b =
      ∑ w ∈ B, (if ι w = some a then uniformWeight B w else 0) * (α b * F.pair a b) := fun a b => by
    dsimp [α]; unfold embeddedUniform embeddedWeight
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun w _ => by ring
  simp_rw [h1]
  have hswap : (∑ a : V, ∑ b : V, ∑ w ∈ B,
      (if ι w = some a then uniformWeight B w else 0) * (α b * F.pair a b)) =
      ∑ w ∈ B, ∑ a : V, ∑ b : V,
      (if ι w = some a then uniformWeight B w else 0) * (α b * F.pair a b) := by
    have hA : ∀ a : V, (∑ b : V, ∑ w ∈ B,
        (if ι w = some a then uniformWeight B w else 0) * (α b * F.pair a b)) =
        ∑ w ∈ B, ∑ b : V, (if ι w = some a then uniformWeight B w else 0) * (α b * F.pair a b) :=
      fun _ => Finset.sum_comm
    simp_rw [hA]; exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Finset.sum_eq_single (emb w)]
  · rw [hemb_eq w (hB hw), if_pos rfl]
    conv_rhs =>
      rw [Finset.sum_eq_single (emb w) (fun a _ ha => by
        refine Finset.sum_eq_zero fun b _ => by simp [ha])
        (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [hemb_eq w (hB hw), if_neg (fun h => ha (Option.some.inj h).symm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Homogeneous-cube `(J1)` pair comparison & shift bounds at radius `15 * m`:**
produces constants `c_F, C_F, C_sh, C_row, j_off` (depending only on `Δ, E, δ`) such that
eventually in `β → β_c⁺`, whenever `F` is homogeneous in `closedCube z (15 * m)` with
`(15 * m : ℝ) ≤ cstar * N`, EVERY cell `B_k = bandCell x (2^k) ⊆ closedCube z (6 * m)` with
`2^k ≤ m / 2^{j_off}` satisfies ALL hypotheses of `passing_cube_lower_row`, AND
`F.pairMeasure δ_{vy} Vm ≤ C_row * criticalA m` for all `y ∈ closedCube z (6 * m)`! -/
private theorem hom15_cell_bounds {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    {pMinus pPlus c_A C_A : ℝ}
    (hpM1 : 1 < pMinus) (hpP1 : pMinus < pPlus) (hpP2 : pPlus < 3 / 2)
    (hc_A : 0 < c_A) (hC_A : 0 < C_A)
    (hA_ratio : ∀ r r' : ℕ, 1 ≤ r → r ≤ r' →
      c_A * ((r' : ℝ) / (r : ℝ)) ^ pMinus ≤ criticalA r / criticalA r' ∧
      criticalA r / criticalA r' ≤ C_A * ((r' : ℝ) / (r : ℝ)) ^ pPlus) :
    ∃ (cstar c_F C_F C_sh C_row : ℝ) (j_off : ℕ),
      0 < cstar ∧ 0 < c_F ∧ 0 < C_F ∧ 0 < C_sh ∧ 0 < C_row ∧ 2 ≤ j_off ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        0 ≤ β ∧
        let N := firstExcessScale β δ
        ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V) (ι : Site → Option V)
          (z : Site) (m : ℕ),
          1 ≤ m → ((15 * m : ℕ) : ℝ) ≤ cstar * (N : ℝ) →
          IsHomogeneousInCube F ι β z (15 * m) →
          (∀ a ∈ closedCube z (6 * m), ∀ b ∈ closedCube z (6 * m), ∀ va vb : V,
            ι a = some va → ι b = some vb →
            F.pair va vb ≤ C_F * criticalA (max 1 (supDist a b))) ∧
          (∀ y ∈ closedCube z (6 * m), ∀ vy : V, ι y = some vy →
            F.pairMeasure (fun v => if v = vy then 1 else 0) (embeddedUniform ι (bandSet z m)) ≤
              C_row * criticalA m) ∧
          (∀ (x : Site) (k : ℕ),
            let u : ℕ := 2 ^ k
            let B := bandCell x u
            let α := embeddedUniform ι B
            B ⊆ closedCube z (6 * m) → 2 ^ j_off * u ≤ m →
            (∀ y ∈ B, ∀ vy : V, ι y = some vy →
              c_F * criticalA u ≤ F.pairMeasure (fun v => if v = vy then 1 else 0) α ∧
              F.pairMeasure (fun v => if v = vy then 1 else 0) α ≤ C_F * criticalA u) ∧
            (∀ y ∈ B, ∀ y' ∈ B, ∀ (v_d : ℕ) (vy vy' : V), supDist y y' ≤ v_d →
              ι y = some vy → ι y' = some vy' →
              |F.pairMeasure (fun v => if v = vy then 1 else 0) α -
               F.pairMeasure (fun v => if v = vy' then 1 else 0) α| ≤
                C_sh * ((v_d : ℝ) / (u : ℝ) + ((u : ℝ) / (m : ℝ)) ^ pMinus) * criticalA u)) := by
  have hA_pos : ∀ r, 0 < criticalA r := h.critical.criticalA_pos
  have hA1_pos : 0 < criticalA 1 := hA_pos 1
  obtain ⟨c_G, C_G, hc_G, hC_G, hG_ev⟩ := h.upstream.pair_near_critical
  obtain ⟨c_loc, _, C_loc, hc_loc, _, hC_loc, hloc_ev⟩ := h.upstream.local_est.exists_cstar
  -- Derived constants
  let cstar : ℝ := min (1 / 2) c_loc
  let C_diff : ℝ := C_loc ^ 2 * c_A⁻¹
  let c_0 : ℝ := min (c_G * c_A) (c_A / criticalA 1)
  have hc0_pos : 0 < c_0 := lt_min (mul_pos hc_G hc_A) (div_pos hc_A hA1_pos)
  let c_F : ℝ := c_0 / 2
  have hcF_pos : 0 < c_F := by positivity
  let C_A12 : ℝ := max c_A⁻¹ (C_A * (12 : ℝ) ^ pPlus)
  have hCA12_pos : 0 < C_A12 := lt_of_lt_of_le (inv_pos.mpr hc_A) (le_max_left _ _)
  let C_pw : ℝ := max (1 / criticalA 1) (C_G + C_diff * C_A12)
  have hCpw_pos : 0 < C_pw := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let C_F : ℝ := max C_pw (28 * C_A * C_pw)
  have hCF_pos : 0 < C_F := lt_of_lt_of_le hCpw_pos (le_max_left _ _)
  let C_row : ℝ := 28 * C_A * C_pw * (12 : ℝ) ^ 3 * C_A12
  have hCrow_pos : 0 < C_row := by positivity
  let C_sh1 : ℝ := 6 * (max (1 / criticalA 1) C_G * C_A) * (1 + 8 * (2 / (2 - pPlus)))
  have hCsh1_pos : 0 < C_sh1 := by
    have : 0 < 2 - pPlus := by linarith
    dsimp [C_sh1]; positivity
  let C_sh : ℝ := max C_sh1 (2 * C_diff * c_A⁻¹)
  have hCsh_pos : 0 < C_sh := lt_of_lt_of_le hCsh1_pos (le_max_left _ _)
  -- Choose `j_off ≥ 2` large enough so `C_diff * c_A⁻¹ * (2^{-j_off})^{pMinus} ≤ c_0 / 2`
  have h_exists_joff : ∃ j_off : ℕ, 2 ≤ j_off ∧
      C_diff * c_A⁻¹ * ((1 : ℝ) / ((2 ^ j_off : ℕ) : ℝ)) ^ pMinus ≤ c_0 / 2 := by
    have hlim : Tendsto (fun j : ℕ => ((1 / 2 : ℝ) ^ j)) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hpos_rhs : 0 < (c_0 / 2) / (C_diff * c_A⁻¹) := by positivity
    have hlt := (hlim.eventually (gt_mem_nhds hpos_rhs)).and (Filter.eventually_ge_atTop 2)
    obtain ⟨j, hj1, hj2⟩ := hlt.exists
    refine ⟨j, hj2, ?_⟩
    have h1 : ((1 : ℝ) / ((2 ^ j : ℕ) : ℝ)) ^ pMinus ≤ (1 / 2 : ℝ) ^ j := by
      have heq : (1 : ℝ) / ((2 ^ j : ℕ) : ℝ) = (1 / 2 : ℝ) ^ j := by
        rw [one_div_pow]; push_cast; rfl
      rw [heq]
      have hle1 : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
      calc ((1 / 2 : ℝ) ^ j) ^ pMinus
          ≤ ((1 / 2 : ℝ) ^ j) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge' hnn hle1 zero_le_one hpM1.le
        _ = (1 / 2 : ℝ) ^ j := Real.rpow_one _
    have h2 : C_diff * c_A⁻¹ * ((1 : ℝ) / ((2 ^ j : ℕ) : ℝ)) ^ pMinus ≤
        C_diff * c_A⁻¹ * (1 / 2 : ℝ) ^ j :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    exact h2.trans ((le_div_iff₀' (by positivity : 0 < C_diff * c_A⁻¹)).mp hj1.le)
  obtain ⟨j_off, hjoff2, hjoff_bd⟩ := h_exists_joff
  refine ⟨cstar, c_F, C_F, C_sh, C_row, j_off, by positivity, hcF_pos, hCF_pos, hCsh_pos,
    hCrow_pos, hjoff2, ?_⟩
  have hβ_nn_ev : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, 0 ≤ β :=
    eventually_mem_nhdsWithin.mono fun _ hβ => criticalCoupling_nonneg.trans hβ.le
  filter_upwards [hβ_nn_ev, hG_ev, hloc_ev, h.upstream.free_state_exists,
    h.upstream.pair_eq_free, h.upstream.plus_trans_inv] with
    β hβ_nn hGβ hlocβ hfree_lim hpair_free htrans
  refine ⟨hβ_nn, ?_⟩
  dsimp only
  intro V _ _ F ι z m hm1 h15m_N hHom
  have hN_ge : 15 * m ≤ firstExcessScale β δ := by
    have h1 : ((15 * m : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (firstExcessScale β δ : ℝ) :=
      h15m_N.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
    exact_mod_cast (by linarith : ((15 * m : ℕ) : ℝ) ≤ (firstExcessScale β δ : ℝ))
  have h7m_N : ((7 * m : ℕ) : ℝ) ≤ c_loc * (firstExcessScale β δ : ℝ) := by
    have h1 : ((7 * m : ℕ) : ℝ) ≤ ((15 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 7 * m ≤ 15 * m)
    exact h1.trans (h15m_N.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)))
  -- Key two-sided comparison `|F.pair va vb - plusPair β a b| ≤ C_diff * criticalA m` for `a, b ∈ Q_{6m}(z)`
  let U : Finset Site := closedCube z (14 * m)
  have hU_sub : U ⊆ closedCube z (15 * m - 1) := AppA1Local261GProof.closedCube_mono z (by omega)
  have h6_sub_U : closedCube z (6 * m) ⊆ U := AppA1Local261GProof.closedCube_mono z (by omega)
  have hdiff_6m : ∀ a ∈ closedCube z (6 * m), ∀ b ∈ closedCube z (6 * m), ∀ va vb : V,
      ι a = some va → ι b = some vb →
      |F.pair va vb - plusPair β a b| ≤ C_diff * criticalA m := by
    intro a ha b hb va vb hιa hιb
    have haU : a ∈ U := h6_sub_U ha
    have hbU : b ∈ U := h6_sub_U hb
    obtain ⟨hF_lo, hF_hi, hF_gap, _⟩ :=
      j1_homogeneous_pair_sandwich F ι β z (15 * m) hβ_nn (by omega) hHom U hU_sub a b haU hbU va vb hιa hιb
    obtain ⟨hP_lo, hP_hi⟩ :=
      freeBox_le_plusPair_le_plusBox hβ_nn hfree_lim hpair_free U haU hbU
    have hmU : ∀ w ∈ closedCube z (6 * m),
        0 ≤ boxMean β U (boundaryField β U (fun _ => 1)) w ∧
        boxMean β U (boundaryField β U (fun _ => 1)) w ≤ C_loc * √(c_A⁻¹ * criticalA m) := by
      intro w hw
      have hQw_sub : closedCube w (7 * m) ⊆ U := by
        intro q hq
        have h1 := (mem_closedCube_iff_supDist w q (7 * m)).mp hq
        have h2 := (mem_closedCube_iff_supDist z w (6 * m)).mp hw
        have htri := supDist_triangle_bc q w z
        exact (mem_closedCube_iff_supDist z q (14 * m)).mpr (by omega)
      have hnb_Qw : ∀ q ∈ closedCube w (7 * m), neighbours q ⊆ U := fun q hq => by
        have hq13 : q ∈ closedCube z (14 * m - 1) := by
          have h1 := (mem_closedCube_iff_supDist w q (7 * m)).mp hq
          have h2 := (mem_closedCube_iff_supDist z w (6 * m)).mp hw
          have htri := supDist_triangle_bc q w z
          exact (mem_closedCube_iff_supDist z q (14 * m - 1)).mpr (by omega)
        exact neighbours_sub_closedCube_bc hq13 (by omega)
      have hant := (plusBox_pair_and_mean_antitone hβ_nn hQw_sub hnb_Qw).2 w
        ((mem_closedCube_iff_supDist w w (7 * m)).mpr (by simp [supDist, supNorm]))
      have hloc_w := (hlocβ.1 w (7 * m) (by omega) h7m_N).2
      have hA7m : criticalA (7 * m) ≤ c_A⁻¹ * criticalA m := by
        have hrat := (hA_ratio m (7 * m) hm1 (by omega)).1
        have h7ge1 : (1 : ℝ) ≤ ((7 * m : ℕ) : ℝ) / (m : ℝ) := by
          rw [one_le_div (Nat.cast_pos.mpr hm1)]; exact_mod_cast (by omega : m ≤ 7 * m)
        have hpow1 : (1 : ℝ) ≤ (((7 * m : ℕ) : ℝ) / (m : ℝ)) ^ pMinus :=
          Real.one_le_rpow h7ge1 (by linarith)
        have hca : c_A ≤ criticalA m / criticalA (7 * m) :=
          (le_mul_of_one_le_right hc_A.le hpow1).trans hrat
        have hca2 : c_A * criticalA (7 * m) ≤ criticalA m :=
          (le_div_iff₀ (hA_pos (7 * m))).mp hca
        calc criticalA (7 * m)
            = c_A⁻¹ * (c_A * criticalA (7 * m)) := by field_simp [hc_A.ne']
          _ ≤ c_A⁻¹ * criticalA m := mul_le_mul_of_nonneg_left hca2 (inv_nonneg.mpr hc_A.le)
      refine ⟨hant.1, hant.2.trans (hloc_w.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hA7m) hC_loc.le))⟩
    obtain ⟨hma_nn, hma_ub⟩ := hmU a ha
    obtain ⟨hmb_nn, hmb_ub⟩ := hmU b hb
    have hprod : boxMean β U (boundaryField β U (fun _ => 1)) a *
        boxMean β U (boundaryField β U (fun _ => 1)) b ≤ C_diff * criticalA m := by
      calc boxMean β U (boundaryField β U (fun _ => 1)) a *
              boxMean β U (boundaryField β U (fun _ => 1)) b
          ≤ (C_loc * √(c_A⁻¹ * criticalA m)) * (C_loc * √(c_A⁻¹ * criticalA m)) :=
            mul_le_mul hma_ub hmb_ub hmb_nn (by positivity)
        _ = C_loc ^ 2 * (√(c_A⁻¹ * criticalA m) * √(c_A⁻¹ * criticalA m)) := by ring
        _ = C_diff * criticalA m := by
            have hnn : 0 ≤ c_A⁻¹ * criticalA m := mul_nonneg (inv_nonneg.mpr hc_A.le) (hA_pos m).le
            rw [Real.mul_self_sqrt hnn]; dsimp [C_diff]; ring
    rw [abs_le]
    constructor <;> linarith
  -- Pointwise `(J1)` upper bound on `closedCube z (6 * m)`
  have hpw_6m : ∀ a ∈ closedCube z (6 * m), ∀ b ∈ closedCube z (6 * m), ∀ va vb : V,
      ι a = some va → ι b = some vb →
      F.pair va vb ≤ C_pw * criticalA (max 1 (supDist a b)) := by
    intro a ha b hb va vb hιa hιb
    by_cases hab : a = b
    · subst hab
      have heq : va = vb := Option.some.inj (hιa.symm.trans hιb)
      subst heq
      have hmax1 : max 1 (supDist a a) = 1 := by simp [supDist, supNorm]
      rw [hmax1, fg_pair_self F va]
      calc (1 : ℝ) = (1 / criticalA 1) * criticalA 1 := by field_simp [hA1_pos.ne']
        _ ≤ C_pw * criticalA 1 := mul_le_mul_of_nonneg_right (le_max_left _ _) hA1_pos.le
    · have hd1 : 1 ≤ supDist a b := supDist_pos_of_ne_bc hab
      rw [max_eq_right hd1]
      have hd12 : supDist a b ≤ 12 * m := by
        have h1 := (mem_closedCube_iff_supDist z a (6 * m)).mp ha
        have h2 := (mem_closedCube_iff_supDist z b (6 * m)).mp hb
        have htri := supDist_triangle_bc a z b
        rw [supDist_symm_bc z b] at htri; omega
      have hpp_ub : plusPair β a b ≤ C_G * criticalA (supDist a b) := by
        have htr : plusPair β a b = plusPair β 0 (b - a) := by
          have := (htrans a b (-a)).1
          simpa [add_neg_cancel, sub_eq_add_neg, add_comm] using this.symm
        rw [htr]
        have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
        have hsn : supNorm (b - a) = supDist a b := by rw [supDist_symm_bc]; rfl
        have hmin : min (supNorm (b - a)) (firstExcessScale β δ) = supDist a b := by
          rw [hsn, min_eq_left (by omega)]
        simpa [hmin] using (hGβ (b - a) hba_ne).2
      have hAm_le : criticalA m ≤ C_A12 * criticalA (supDist a b) := by
        by_cases hdm : supDist a b ≤ m
        · have hrat := (hA_ratio (supDist a b) m hd1 hdm).1
          have hge1 : (1 : ℝ) ≤ (m : ℝ) / (supDist a b : ℝ) := by
            rw [one_le_div (Nat.cast_pos.mpr hd1)]; exact_mod_cast hdm
          have hca : c_A ≤ criticalA (supDist a b) / criticalA m :=
            (le_mul_of_one_le_right hc_A.le (Real.one_le_rpow hge1 (by linarith))).trans hrat
          have hca2 : c_A * criticalA m ≤ criticalA (supDist a b) :=
            (le_div_iff₀ (hA_pos m)).mp hca
          calc criticalA m
              = c_A⁻¹ * (c_A * criticalA m) := by field_simp [hc_A.ne']
            _ ≤ c_A⁻¹ * criticalA (supDist a b) :=
                mul_le_mul_of_nonneg_left hca2 (inv_nonneg.mpr hc_A.le)
            _ ≤ C_A12 * criticalA (supDist a b) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (hA_pos _).le
        · push Not at hdm
          have hrat := (hA_ratio m (supDist a b) hm1 hdm.le).2
          have hle12 : ((supDist a b : ℝ) / (m : ℝ)) ^ pPlus ≤ (12 : ℝ) ^ pPlus := by
            refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
            rw [div_le_iff₀ (Nat.cast_pos.mpr hm1)]; exact_mod_cast hd12
          have h1 := (div_le_iff₀ (hA_pos (supDist a b))).mp hrat
          have h2 : criticalA m ≤ (C_A * (12 : ℝ) ^ pPlus) * criticalA (supDist a b) :=
            h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle12 hC_A.le)
              (hA_pos _).le)
          exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hA_pos _).le)
      have hdiff := (abs_le.mp (hdiff_6m a ha b hb va vb hιa hιb)).2
      have hC_ge : C_G + C_diff * C_A12 ≤ C_pw := le_max_right _ _
      calc F.pair va vb
          ≤ plusPair β a b + C_diff * criticalA m := by linarith
        _ ≤ C_G * criticalA (supDist a b) + C_diff * (C_A12 * criticalA (supDist a b)) :=
            add_le_add hpp_ub (mul_le_mul_of_nonneg_left hAm_le (by positivity))
        _ = (C_G + C_diff * C_A12) * criticalA (supDist a b) := by ring
        _ ≤ C_pw * criticalA (supDist a b) :=
            mul_le_mul_of_nonneg_right hC_ge (hA_pos _).le
  -- Check `bandSet z m` cardinality `≥ m ^ 3`
  have hband_card_ge : m ^ 3 ≤ (bandSet z m).card := by
    let sh : Site := fun _ => (2 * m : ℤ)
    let B0 : Finset Site := bandCell (z + sh) m
    have hB0_sub : B0 ⊆ bandSet z m := by
      intro q hq
      rw [mem_bandCell_iff] at hq
      unfold bandSet
      rw [Finset.mem_sdiff, mem_closedCube_iff_supDist]
      refine ⟨?_, ?_⟩
      · unfold supDist supNorm
        refine Finset.sup_le fun i _ => ?_
        have hi := hq i
        change (q i - z i).natAbs ≤ 6 * m
        have hzi : (z + sh) i = z i + (2 * m : ℤ) := rfl
        rw [hzi] at hi; omega
      · intro hopen
        unfold openCube at hopen
        rw [Fintype.mem_piFinset] at hopen
        have h0 := Finset.mem_Ioo.mp (hopen 0)
        have hq0 := hq 0
        have hzi : (z + sh) 0 = z 0 + (2 * m : ℤ) := rfl
        rw [hzi] at hq0; omega
    have hcard := card_bandCell (z + sh) m
    exact hcard ▸ Finset.card_le_card hB0_sub
  have hband_sub6 : bandSet z m ⊆ closedCube z (6 * m) := Finset.sdiff_subset
  have h6_sub15 : closedCube z (6 * m) ⊆ closedCube z (15 * m) :=
    AppA1Local261GProof.closedCube_mono z (by omega)
  -- Assemble the three conclusions
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Pointwise `(J1)` upper bound
    intro a ha b hb va vb hιa hιb
    exact (hpw_6m a ha b hb va vb hιa hιb).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hA_pos _).le)
  · -- (2) Band-row upper bound `F.pairMeasure δ_{vy} Vm ≤ C_row * A_m`
    intro y hy vy hιy
    rw [pairMeasure_delta_embeddedUniform_eq F ι β z (15 * m) hHom (bandSet z m)
      (hband_sub6.trans h6_sub15) vy vy]
    let emb : Site → V := fun w => (ι w).getD vy
    have hemb_eq : ∀ w ∈ closedCube z (15 * m), ι w = some (emb w) := fun w hw => by
      have hsome := hHom.emb_some w hw
      dsimp [emb]; cases h : ι w with
      | none => simp [h] at hsome
      | some v => rfl
    have hband_sub_y : bandSet z m ⊆ closedCube y (12 * m) := fun w hw => by
      have h1 := (mem_closedCube_iff_supDist z w (6 * m)).mp (hband_sub6 hw)
      have h2 := (mem_closedCube_iff_supDist z y (6 * m)).mp hy
      have htri := supDist_triangle_bc w z y
      rw [supDist_symm_bc z y] at htri
      exact (mem_closedCube_iff_supDist y w (12 * m)).mpr (by omega)
    have hsum_le : ∑ w ∈ bandSet z m, F.pair vy (emb w) ≤
        C_pw * (28 * C_A * ((12 * m : ℕ) : ℝ) ^ 3 * criticalA (12 * m)) := by
      calc ∑ w ∈ bandSet z m, F.pair vy (emb w)
          ≤ ∑ w ∈ bandSet z m, C_pw * criticalA (max 1 (supDist y w)) :=
            Finset.sum_le_sum fun w hw =>
              hpw_6m y hy w (hband_sub6 hw) vy (emb w) hιy (hemb_eq w (h6_sub15 (hband_sub6 hw)))
        _ = C_pw * ∑ w ∈ bandSet z m, criticalA (max 1 (supDist y w)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ C_pw * ∑ w ∈ closedCube y (12 * m), criticalA (max 1 (supDist y w)) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hband_sub_y fun _ _ _ => (hA_pos _).le) hCpw_pos.le
        _ ≤ C_pw * (28 * C_A * ((12 * m : ℕ) : ℝ) ^ 3 * criticalA (12 * m)) :=
            mul_le_mul_of_nonneg_left
              (sum_criticalA_closedCube_le' (by linarith) hC_A hA_pos (fun r r' hr hrr' => (hA_ratio r r' hr hrr').2)
                y (12 * m) (by omega)) hCpw_pos.le
    have hA12m : criticalA (12 * m) ≤ C_A12 * criticalA m := by
      have hrat := (hA_ratio m (12 * m) hm1 (by omega)).1
      have hge1 : (1 : ℝ) ≤ ((12 * m : ℕ) : ℝ) / (m : ℝ) := by
        rw [one_le_div (Nat.cast_pos.mpr hm1)]; exact_mod_cast (by omega : m ≤ 12 * m)
      have hca : c_A * criticalA (12 * m) ≤ criticalA m :=
        (le_div_iff₀ (hA_pos (12 * m))).mp
          ((le_mul_of_one_le_right hc_A.le (Real.one_le_rpow hge1 (by linarith))).trans hrat)
      calc criticalA (12 * m)
          = c_A⁻¹ * (c_A * criticalA (12 * m)) := by field_simp [hc_A.ne']
        _ ≤ c_A⁻¹ * criticalA m := mul_le_mul_of_nonneg_left hca (inv_nonneg.mpr hc_A.le)
        _ ≤ C_A12 * criticalA m := mul_le_mul_of_nonneg_right (le_max_left _ _) (hA_pos m).le
    have hinv_le : ((bandSet z m).card : ℝ)⁻¹ ≤ ((m : ℝ) ^ 3)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast hband_card_ge)
    have hsum_nn : 0 ≤ ∑ w ∈ bandSet z m, F.pair vy (emb w) :=
      Finset.sum_nonneg fun w _ => fg_pair_nonneg F vy (emb w)
    have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm1).ne'
    calc ((bandSet z m).card : ℝ)⁻¹ * ∑ w ∈ bandSet z m, F.pair vy (emb w)
        ≤ ((m : ℝ) ^ 3)⁻¹ * (C_pw * (28 * C_A * ((12 * m : ℕ) : ℝ) ^ 3 * criticalA (12 * m))) :=
          mul_le_mul hinv_le hsum_le hsum_nn (by positivity)
      _ ≤ ((m : ℝ) ^ 3)⁻¹ * (C_pw * (28 * C_A * ((12 * m : ℕ) : ℝ) ^ 3 * (C_A12 * criticalA m))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hA12m (by positivity)) hCpw_pos.le
      _ = C_row * criticalA m := by
          dsimp [C_row]; push_cast; field_simp [hm_ne]
  · -- (3) Passing-cube cell bounds for `B = bandCell x (2^k) ⊆ Q_{6m}(z)` with `2^{j_off} * 2^k ≤ m`
    intro x k hB6 hu_le
    set u : ℕ := 2 ^ k
    set B := bandCell x u
    set α := embeddedUniform ι B
    have hu1 : 1 ≤ u := Nat.one_le_pow k 2 (by omega)
    have hu_le_m : u ≤ m := by
      have : 1 ≤ 2 ^ j_off := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu1
    have hB_card : B.card = u ^ 3 := card_bandCell x u
    have hB15 : B ⊆ closedCube z (15 * m) := hB6.trans h6_sub15
    have hAm_over_Au : criticalA m ≤ c_A⁻¹ * ((u : ℝ) / (m : ℝ)) ^ pMinus * criticalA u := by
      have hrat := (hA_ratio u m hu1 hu_le_m).1
      have hca : c_A * ((m : ℝ) / (u : ℝ)) ^ pMinus * criticalA m ≤ criticalA u :=
        (le_div_iff₀ (hA_pos m)).mp hrat
      have hinv : (((m : ℝ) / (u : ℝ)) ^ pMinus)⁻¹ = ((u : ℝ) / (m : ℝ)) ^ pMinus := by
        rw [← Real.inv_rpow (by positivity), inv_div]
      calc criticalA m
          = (c_A * ((m : ℝ) / (u : ℝ)) ^ pMinus)⁻¹ *
              (c_A * ((m : ℝ) / (u : ℝ)) ^ pMinus * criticalA m) := by
              have hne : c_A * ((m : ℝ) / (u : ℝ)) ^ pMinus ≠ 0 := by positivity
              field_simp [hne]
        _ ≤ (c_A * ((m : ℝ) / (u : ℝ)) ^ pMinus)⁻¹ * criticalA u :=
            mul_le_mul_of_nonneg_left hca (by positivity)
        _ = c_A⁻¹ * ((u : ℝ) / (m : ℝ)) ^ pMinus * criticalA u := by
            rw [mul_inv, hinv]
    refine ⟨?_, ?_⟩
    · -- Two-sided row bounds `c_F * A_u ≤ F.pairMeasure δ_{vy} α ≤ C_F * A_u`
      intro y hy vy hιy
      rw [pairMeasure_delta_embeddedUniform_eq F ι β z (15 * m) hHom B hB15 vy vy]
      let emb : Site → V := fun w => (ι w).getD vy
      have hemb_eq : ∀ w ∈ closedCube z (15 * m), ι w = some (emb w) := fun w hw => by
        have hsome := hHom.emb_some w hw
        dsimp [emb]; cases h : ι w with
        | none => simp [h] at hsome
        | some v => rfl
      rw [hB_card]
      constructor
      · -- Lower bound: pointwise `plusPair β y w ≥ c_0 * A_u` and `C_diff * A_m ≤ (c_0 / 2) * A_u`
        have hpt_lb : ∀ w ∈ B, c_F * criticalA u ≤ F.pair vy (emb w) := by
          intro w hw
          have hpp_lb : c_0 * criticalA u ≤ plusPair β y w := by
            by_cases hyw : y = w
            · subst hyw
              have hpp1 : plusPair β y y = 1 := by
                have h1 := freeBox_le_plusPair_le_plusBox hβ_nn hfree_lim hpair_free {y}
                  (Finset.mem_singleton_self y) (Finset.mem_singleton_self y)
                have hbox : ∀ g, boxExpect β {y} g (fun τ => spin (τ y) * spin (τ y)) = 1 := fun g => by
                  unfold boxExpect
                  have : (fun σ : ({y} : Finset Site) → Bool =>
                      spin (extend {y} σ y) * spin (extend {y} σ y)) = fun _ => 1 :=
                    funext fun σ => spin_mul_self _
                  rw [this, gibbsMean_const]
                have hlo := h1.1; rw [hbox 0] at hlo
                have hhi := h1.2; unfold plusBoxExpect at hhi; rw [hbox _] at hhi
                linarith
              rw [hpp1]
              have hAu_le : criticalA u ≤ c_A⁻¹ * criticalA 1 := by
                have hrat := (hA_ratio 1 u le_rfl hu1).1
                have hge1 : (1 : ℝ) ≤ (u : ℝ) / ((1 : ℕ) : ℝ) := by simp; exact_mod_cast hu1
                have hca : c_A * criticalA u ≤ criticalA 1 :=
                  (le_div_iff₀ (hA_pos u)).mp
                    ((le_mul_of_one_le_right hc_A.le (Real.one_le_rpow hge1 (by linarith))).trans hrat)
                calc criticalA u = c_A⁻¹ * (c_A * criticalA u) := by field_simp [hc_A.ne']
                  _ ≤ c_A⁻¹ * criticalA 1 := mul_le_mul_of_nonneg_left hca (inv_nonneg.mpr hc_A.le)
              calc c_0 * criticalA u
                  ≤ (c_A / criticalA 1) * (c_A⁻¹ * criticalA 1) :=
                    mul_le_mul (min_le_right _ _) hAu_le (hA_pos u).le (by positivity)
                _ = 1 := by field_simp [hc_A.ne', hA1_pos.ne']
            · have htr : plusPair β y w = plusPair β 0 (w - y) := by
                have := (htrans y w (-y)).1
                simpa [add_neg_cancel, sub_eq_add_neg, add_comm] using this.symm
              rw [htr]
              have hwy_ne : w - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyw)
              have hsn : supNorm (w - y) = supDist y w := by rw [supDist_symm_bc]; rfl
              have hlt_u : supDist y w < u := bandCell_supDist_lt hy hw
              have hd1 : 1 ≤ supDist y w := supDist_pos_of_ne_bc hyw
              have hG_lo := (hGβ (w - y) hwy_ne).1
              rw [hsn] at hG_lo
              have hrat := (hA_ratio (supDist y w) u hd1 hlt_u.le).1
              have hge1 : (1 : ℝ) ≤ (u : ℝ) / (supDist y w : ℝ) := by
                rw [one_le_div (Nat.cast_pos.mpr hd1)]; exact_mod_cast hlt_u.le
              have hAd_ge : c_A * criticalA u ≤ criticalA (supDist y w) :=
                (le_div_iff₀ (hA_pos u)).mp
                  ((le_mul_of_one_le_right hc_A.le (Real.one_le_rpow hge1 (by linarith))).trans hrat)
              calc c_0 * criticalA u
                  ≤ (c_G * c_A) * criticalA u := mul_le_mul_of_nonneg_right (min_le_left _ _) (hA_pos u).le
                _ = c_G * (c_A * criticalA u) := by ring
                _ ≤ c_G * criticalA (supDist y w) := mul_le_mul_of_nonneg_left hAd_ge hc_G.le
                _ ≤ plusPair β 0 (w - y) := hG_lo
          have hdiff_lb := (abs_le.mp (hdiff_6m y (hB6 hy) w (hB6 hw) vy (emb w) hιy (hemb_eq w (hB15 hw)))).1
          have hum_le : (u : ℝ) / (m : ℝ) ≤ (1 : ℝ) / ((2 ^ j_off : ℕ) : ℝ) := by
            rw [div_le_div_iff₀ (Nat.cast_pos.mpr hm1) (by positivity)]
            have : (u : ℝ) * ((2 ^ j_off : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by rw [mul_comm]; exact hu_le)
            linarith
          have hpow_le : ((u : ℝ) / (m : ℝ)) ^ pMinus ≤
              ((1 : ℝ) / ((2 ^ j_off : ℕ) : ℝ)) ^ pMinus :=
            Real.rpow_le_rpow (by positivity) hum_le (by linarith)
          have hCdiff_le : C_diff * criticalA m ≤ (c_0 / 2) * criticalA u := by
            calc C_diff * criticalA m
                ≤ C_diff * (c_A⁻¹ * ((u : ℝ) / (m : ℝ)) ^ pMinus * criticalA u) :=
                  mul_le_mul_of_nonneg_left hAm_over_Au (by positivity)
              _ = (C_diff * c_A⁻¹ * ((u : ℝ) / (m : ℝ)) ^ pMinus) * criticalA u := by ring
              _ ≤ (C_diff * c_A⁻¹ * ((1 : ℝ) / ((2 ^ j_off : ℕ) : ℝ)) ^ pMinus) * criticalA u :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (hA_pos u).le
              _ ≤ (c_0 / 2) * criticalA u := mul_le_mul_of_nonneg_right hjoff_bd (hA_pos u).le
          dsimp [c_F]; linarith
        calc c_F * criticalA u
            = (((u ^ 3 : ℕ) : ℝ)⁻¹ * ((u ^ 3 : ℕ) : ℝ)) * (c_F * criticalA u) := by
                have hne : ((u ^ 3 : ℕ) : ℝ) ≠ 0 := by positivity
                field_simp [hne]
          _ = ((u ^ 3 : ℕ) : ℝ)⁻¹ * ∑ _w ∈ B, (c_F * criticalA u) := by
                rw [Finset.sum_const, hB_card, nsmul_eq_mul]; ring
          _ ≤ ((u ^ 3 : ℕ) : ℝ)⁻¹ * ∑ w ∈ B, F.pair vy (emb w) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt_lb) (by positivity)
      · -- Upper bound: `B ⊆ closedCube y u`, apply `sum_criticalA_closedCube_le'`
        have hB_sub_y : B ⊆ closedCube y u := fun w hw =>
          (mem_closedCube_iff_supDist y w u).mpr (by rw [supDist_symm_bc]; exact (bandCell_supDist_lt hy hw).le)
        have hsum_le : ∑ w ∈ B, F.pair vy (emb w) ≤
            C_pw * (28 * C_A * (u : ℝ) ^ 3 * criticalA u) := by
          calc ∑ w ∈ B, F.pair vy (emb w)
              ≤ ∑ w ∈ B, C_pw * criticalA (max 1 (supDist y w)) :=
                Finset.sum_le_sum fun w hw =>
                  hpw_6m y (hB6 hy) w (hB6 hw) vy (emb w) hιy (hemb_eq w (hB15 hw))
            _ = C_pw * ∑ w ∈ B, criticalA (max 1 (supDist y w)) := (Finset.mul_sum _ _ _).symm
            _ ≤ C_pw * ∑ w ∈ closedCube y u, criticalA (max 1 (supDist y w)) :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum_of_subset_of_nonneg hB_sub_y fun _ _ _ => (hA_pos _).le) hCpw_pos.le
            _ ≤ C_pw * (28 * C_A * (u : ℝ) ^ 3 * criticalA u) :=
                mul_le_mul_of_nonneg_left
                  (sum_criticalA_closedCube_le' (by linarith) hC_A hA_pos (fun r r' hr hrr' => (hA_ratio r r' hr hrr').2)
                    y u hu1) hCpw_pos.le
        calc ((u ^ 3 : ℕ) : ℝ)⁻¹ * ∑ w ∈ B, F.pair vy (emb w)
            ≤ ((u ^ 3 : ℕ) : ℝ)⁻¹ * (C_pw * (28 * C_A * (u : ℝ) ^ 3 * criticalA u)) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = (28 * C_A * C_pw) * criticalA u := by
              push_cast; field_simp [hu_pos.ne']
          _ ≤ C_F * criticalA u := mul_le_mul_of_nonneg_right (le_max_right _ _) (hA_pos u).le
    · -- Shift bound via `bandCell_plusPair_shift` + `2 * C_diff * criticalA m`
      intro y hy y' hy' v_d vy vy' hyy' hιy hιy'
      rw [pairMeasure_delta_embeddedUniform_eq F ι β z (15 * m) hHom B hB15 vy vy,
          pairMeasure_delta_embeddedUniform_eq F ι β z (15 * m) hHom B hB15 vy vy',
          hB_card]
      let emb : Site → V := fun w => (ι w).getD vy
      have hemb_eq : ∀ w ∈ closedCube z (15 * m), ι w = some (emb w) := fun w hw => by
        have hsome := hHom.emb_some w hw
        dsimp [emb]; cases h : ι w with
        | none => simp [h] at hsome
        | some v => rfl
      have hG_diag : plusPair β 0 0 ≤ 1 := by
        have h1 := freeBox_le_plusPair_le_plusBox hβ_nn hfree_lim hpair_free {(0 : Site)}
          (Finset.mem_singleton_self 0) (Finset.mem_singleton_self 0)
        have hhi := h1.2; unfold plusBoxExpect boxExpect at hhi
        have : (fun σ : ({(0 : Site)} : Finset Site) → Bool =>
            spin (extend {0} σ 0) * spin (extend {0} σ 0)) = fun _ => 1 :=
          funext fun σ => spin_mul_self _
        rw [this, gibbsMean_const] at hhi; exact hhi
      have hG_nn : ∀ a b : Site, 0 ≤ plusPair β a b := fun a b => by
        by_cases hab : a = b
        · subst hab
          have h1 := (freeBox_le_plusPair_le_plusBox hβ_nn hfree_lim hpair_free {a}
            (Finset.mem_singleton_self a) (Finset.mem_singleton_self a)).1
          have hbox : boxExpect β {a} 0 (fun τ => spin (τ a) * spin (τ a)) = 1 := by
            unfold boxExpect
            have : (fun σ : ({a} : Finset Site) → Bool =>
                spin (extend {a} σ a) * spin (extend {a} σ a)) = fun _ => 1 :=
              funext fun σ => spin_mul_self _
            rw [this, gibbsMean_const]
          linarith
        · have htr : plusPair β a b = plusPair β 0 (b - a) := by
            have := (htrans a b (-a)).1
            simpa [add_neg_cancel, sub_eq_add_neg, add_comm] using this.symm
          rw [htr]
          exact (mul_nonneg hc_G.le (hA_pos _).le).trans (hGβ (b - a) (sub_ne_zero.mpr (Ne.symm hab))).1
      have hshift_pp := bandCell_plusPair_shift hpM1 hpP1 hpP2 hc_A hC_A hC_G hA_pos hA_ratio
        (fun a b c => (htrans a b c).1) (fun w hw => (hGβ w hw).2) hG_diag hG_nn
        x y y' u v_d hu1 (by omega) hy hy' hyy'
      have htri_sum :
          |((u ^ 3 : ℕ) : ℝ)⁻¹ * ∑ w ∈ B, F.pair vy (emb w) -
           ((u ^ 3 : ℕ) : ℝ)⁻¹ * ∑ w ∈ B, F.pair vy' (emb w)| ≤
          (u : ℝ) ^ (-(3 : ℤ)) *
            |∑ w ∈ B, plusPair β y w - ∑ w ∈ B, plusPair β y' w| +
          2 * C_diff * criticalA m := by
        have hrew : ((u ^ 3 : ℕ) : ℝ)⁻¹ * ∑ w ∈ B, F.pair vy (emb w) -
            ((u ^ 3 : ℕ) : ℝ)⁻¹ * ∑ w ∈ B, F.pair vy' (emb w) =
            ((u ^ 3 : ℕ) : ℝ)⁻¹ * (∑ w ∈ B, plusPair β y w - ∑ w ∈ B, plusPair β y' w) +
            ((u ^ 3 : ℕ) : ℝ)⁻¹ * ∑ w ∈ B, ((F.pair vy (emb w) - plusPair β y w) -
              (F.pair vy' (emb w) - plusPair β y' w)) := by
          rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_add, ← Finset.sum_sub_distrib,
              ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun w _ => by ring
        rw [hrew]
        have hinv_eq : ((u ^ 3 : ℕ) : ℝ)⁻¹ = (u : ℝ) ^ (-(3 : ℤ)) := by
          push_cast; rw [zpow_neg]; norm_cast
        have herr : |((u ^ 3 : ℕ) : ℝ)⁻¹ * ∑ w ∈ B, ((F.pair vy (emb w) - plusPair β y w) -
            (F.pair vy' (emb w) - plusPair β y' w))| ≤ 2 * C_diff * criticalA m := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          have hsum_abs : |∑ w ∈ B, ((F.pair vy (emb w) - plusPair β y w) -
              (F.pair vy' (emb w) - plusPair β y' w))| ≤
              ((u ^ 3 : ℕ) : ℝ) * (2 * C_diff * criticalA m) := by
            calc |∑ w ∈ B, ((F.pair vy (emb w) - plusPair β y w) -
                    (F.pair vy' (emb w) - plusPair β y' w))|
                ≤ ∑ w ∈ B, |(F.pair vy (emb w) - plusPair β y w) -
                    (F.pair vy' (emb w) - plusPair β y' w)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _w ∈ B, (2 * C_diff * criticalA m) := by
                  refine Finset.sum_le_sum fun w hw => ?_
                  have h1 := hdiff_6m y (hB6 hy) w (hB6 hw) vy (emb w) hιy (hemb_eq w (hB15 hw))
                  have h2 := hdiff_6m y' (hB6 hy') w (hB6 hw) vy' (emb w) hιy' (hemb_eq w (hB15 hw))
                  calc |(F.pair vy (emb w) - plusPair β y w) - (F.pair vy' (emb w) - plusPair β y' w)|
                      ≤ |F.pair vy (emb w) - plusPair β y w| + |F.pair vy' (emb w) - plusPair β y' w| :=
                        abs_sub _ _
                    _ ≤ C_diff * criticalA m + C_diff * criticalA m := add_le_add h1 h2
                    _ = 2 * C_diff * criticalA m := by ring
              _ = ((u ^ 3 : ℕ) : ℝ) * (2 * C_diff * criticalA m) := by
                  rw [Finset.sum_const, hB_card, nsmul_eq_mul]
          calc ((u ^ 3 : ℕ) : ℝ)⁻¹ * |∑ w ∈ B, ((F.pair vy (emb w) - plusPair β y w) -
                  (F.pair vy' (emb w) - plusPair β y' w))|
              ≤ ((u ^ 3 : ℕ) : ℝ)⁻¹ * (((u ^ 3 : ℕ) : ℝ) * (2 * C_diff * criticalA m)) :=
                mul_le_mul_of_nonneg_left hsum_abs (by positivity)
            _ = 2 * C_diff * criticalA m := by
                have hne : ((u ^ 3 : ℕ) : ℝ) ≠ 0 := by positivity
                field_simp [hne]
        calc |((u ^ 3 : ℕ) : ℝ)⁻¹ * (∑ w ∈ B, plusPair β y w - ∑ w ∈ B, plusPair β y' w) +
              ((u ^ 3 : ℕ) : ℝ)⁻¹ * ∑ w ∈ B, ((F.pair vy (emb w) - plusPair β y w) -
                (F.pair vy' (emb w) - plusPair β y' w))|
            ≤ |((u ^ 3 : ℕ) : ℝ)⁻¹ * (∑ w ∈ B, plusPair β y w - ∑ w ∈ B, plusPair β y' w)| +
              |((u ^ 3 : ℕ) : ℝ)⁻¹ * ∑ w ∈ B, ((F.pair vy (emb w) - plusPair β y w) -
                (F.pair vy' (emb w) - plusPair β y' w))| := abs_add_le _ _
          _ ≤ (u : ℝ) ^ (-(3 : ℤ)) * |∑ w ∈ B, plusPair β y w - ∑ w ∈ B, plusPair β y' w| +
              2 * C_diff * criticalA m := by
              have hfirst : |((u ^ 3 : ℕ) : ℝ)⁻¹ * (∑ w ∈ B, plusPair β y w - ∑ w ∈ B, plusPair β y' w)| =
                  (u : ℝ) ^ (-(3 : ℤ)) * |∑ w ∈ B, plusPair β y w - ∑ w ∈ B, plusPair β y' w| := by
                rw [abs_mul, abs_of_nonneg (by positivity), hinv_eq]
              rw [hfirst]
              exact add_le_add le_rfl herr
      have h2diff : 2 * C_diff * criticalA m ≤
          C_sh * ((u : ℝ) / (m : ℝ)) ^ pMinus * criticalA u := by
        calc 2 * C_diff * criticalA m
            ≤ 2 * C_diff * (c_A⁻¹ * ((u : ℝ) / (m : ℝ)) ^ pMinus * criticalA u) :=
              mul_le_mul_of_nonneg_left hAm_over_Au (by positivity)
          _ = (2 * C_diff * c_A⁻¹) * ((u : ℝ) / (m : ℝ)) ^ pMinus * criticalA u := by ring
          _ ≤ C_sh * ((u : ℝ) / (m : ℝ)) ^ pMinus * criticalA u :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (hA_pos u).le
      have hsh1 : (u : ℝ) ^ (-(3 : ℤ)) *
          |∑ w ∈ B, plusPair β y w - ∑ w ∈ B, plusPair β y' w| ≤
          C_sh * ((v_d : ℝ) / (u : ℝ)) * criticalA u :=
        hshift_pp.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (hA_pos u).le)
      calc _ ≤ C_sh * ((v_d : ℝ) / (u : ℝ)) * criticalA u +
              C_sh * ((u : ℝ) / (m : ℝ)) ^ pMinus * criticalA u :=
            htri_sum.trans (add_le_add hsh1 h2diff)
        _ = C_sh * ((v_d : ℝ) / (u : ℝ) + ((u : ℝ) / (m : ℝ)) ^ pMinus) * criticalA u := by ring

/-! ### 3. Layer Decomposition: Failing-Cube Energy & Passing-Group Estimates -/

set_option maxHeartbeats 1200000 in
/-- Layer decomposition for any `I ⊆ Icc (3 * m) (5 * m)` and dyadic cutoff `k_top` with
`2 ^ J_off * 2 ^ k_top ≤ m`: partitions every layer `D_t` (`t ∈ I`) into `G_pass(t)` and
`D_fail(t)` such that:
1. Every `v ∈ G_pass(t)` has `c_pass * (2^{k_top} / m)^{3 - pMinus} * A_m ≤ J.pairMeasure δ_v Vm ≤ C_row * A_m`.
2. `∑_{t ∈ I} recEnergy J (D_fail(t)) ^ 2 ≤ C_fail * m * (K / A_m) * (2^{k_top} / m) ^ ζ`
   where `ζ = (3 / 2) * (pMinus - 1) > 0`. -/
private theorem layer_pass_fail_decomposition {V : Type} [Fintype V] [DecidableEq V]
    {pMinus pPlus c_A C_A c_F C_F C_sh C_row : ℝ} {j_off j₀ : ℕ}
    (hpM1 : 1 < pMinus) (hc_A : 0 < c_A) (hc_F : 0 < c_F) (hC_F : 0 < C_F) (hC_row : 0 < C_row)
    (hjoff2 : 2 ≤ j_off)
    (hA_pos : ∀ r, 0 < criticalA r)
    (hA_ratio : ∀ r r' : ℕ, 1 ≤ r → r ≤ r' →
      c_A * ((r' : ℝ) / (r : ℝ)) ^ pMinus ≤ criticalA r / criticalA r' ∧
      criticalA r / criticalA r' ≤ C_A * ((r' : ℝ) / (r : ℝ)) ^ pPlus)
    (F J : FiniteGraph V) (ι : Site → Option V) (β : ℝ) (z : Site) (m k_top : ℕ)
    (v_def : V) (hm1 : 1 ≤ m) (hHom : IsHomogeneousInCube F ι β z (15 * m))
    (hJF : J.IsSubgraph F)
    (hk_top : 2 ^ (max j_off (j₀ + 1)) * 2 ^ k_top ≤ m)
    (hpass_row : ∀ (p : Site) (k_hi : ℕ) (vp : V),
      ι p = some vp → (∀ k ≤ k_hi, 2 ^ k ≤ m) →
      (∀ q ∈ bandCell (dyadicCorner z p (2 ^ k_hi)) (2 ^ k_hi), (ι q).isSome) →
      (∀ q₁ ∈ bandCell (dyadicCorner z p (2 ^ k_hi)) (2 ^ k_hi),
       ∀ q₂ ∈ bandCell (dyadicCorner z p (2 ^ k_hi)) (2 ^ k_hi), ι q₁ = ι q₂ → q₁ = q₂) →
      (∀ q₁ ∈ bandCell (dyadicCorner z p (2 ^ k_hi)) (2 ^ k_hi),
       ∀ q₂ ∈ bandCell (dyadicCorner z p (2 ^ k_hi)) (2 ^ k_hi),
       ∀ v₁ v₂ : V, ι q₁ = some v₁ → ι q₂ = some v₂ →
         F.pair v₁ v₂ ≤ C_F * criticalA (max 1 (supDist q₁ q₂))) →
      (∀ k ≤ k_hi,
        let B_k := bandCell (dyadicCorner z p (2 ^ k)) (2 ^ k)
        let α_k := embeddedUniform ι B_k
        c_F * criticalA (2 ^ k) ≤ F.pairMeasure (fun v => if v = vp then 1 else 0) α_k ∧
        F.pairMeasure (fun v => if v = vp then 1 else 0) α_k ≤ C_F * criticalA (2 ^ k) ∧
        (∀ y ∈ B_k, ∀ vy : V, ι y = some vy →
          F.pairMeasure (fun v => if v = vy then 1 else 0) α_k ≤ C_F * criticalA (2 ^ k)) ∧
        (∀ y ∈ B_k, ∀ y' ∈ B_k, ∀ (v_d : ℕ) (vy vy' : V), supDist y y' ≤ v_d →
          ι y = some vy → ι y' = some vy' →
          |F.pairMeasure (fun v => if v = vy then 1 else 0) α_k -
           F.pairMeasure (fun v => if v = vy' then 1 else 0) α_k| ≤
            C_sh * ((v_d : ℝ) / ((2 ^ k : ℕ) : ℝ) +
              (((2 ^ k : ℕ) : ℝ) / (m : ℝ)) ^ pMinus) * criticalA (2 ^ k)) ∧
        F.pairMeasure α_k α_k - J.pairMeasure α_k α_k ≤
          (((2 ^ k : ℕ) : ℝ) / (m : ℝ)) ^ ((pMinus - 1) / 4) * criticalA (2 ^ k)) →
      ∀ k ≤ k_hi, j₀ ≤ Nat.log 2 m - k →
        let B_k := bandCell (dyadicCorner z p (2 ^ k)) (2 ^ k)
        let α_k := embeddedUniform ι B_k
        (1 / 2 : ℝ) * F.pairMeasure (fun v => if v = vp then 1 else 0) α_k ≤
          J.pairMeasure (fun v => if v = vp then 1 else 0) α_k)
    (hpw_6m : ∀ a ∈ closedCube z (6 * m), ∀ b ∈ closedCube z (6 * m), ∀ va vb : V,
      ι a = some va → ι b = some vb →
      F.pair va vb ≤ C_F * criticalA (max 1 (supDist a b)))
    (hrow_6m : ∀ y ∈ closedCube z (6 * m), ∀ vy : V, ι y = some vy →
      F.pairMeasure (fun v => if v = vy then 1 else 0) (embeddedUniform ι (bandSet z m)) ≤
        C_row * criticalA m)
    (hcell_6m : ∀ (x : Site) (k : ℕ),
      let u : ℕ := 2 ^ k
      let B := bandCell x u
      let α := embeddedUniform ι B
      B ⊆ closedCube z (6 * m) → 2 ^ j_off * u ≤ m →
      (∀ y ∈ B, ∀ vy : V, ι y = some vy →
        c_F * criticalA u ≤ F.pairMeasure (fun v => if v = vy then 1 else 0) α ∧
        F.pairMeasure (fun v => if v = vy then 1 else 0) α ≤ C_F * criticalA u) ∧
      (∀ y ∈ B, ∀ y' ∈ B, ∀ (v_d : ℕ) (vy vy' : V), supDist y y' ≤ v_d →
        ι y = some vy → ι y' = some vy' →
        |F.pairMeasure (fun v => if v = vy then 1 else 0) α -
         F.pairMeasure (fun v => if v = vy' then 1 else 0) α| ≤
          C_sh * ((v_d : ℝ) / (u : ℝ) + ((u : ℝ) / (m : ℝ)) ^ pMinus) * criticalA u))
    (I : Finset ℕ) (hI : ∀ t ∈ I, 3 * m ≤ t ∧ t ≤ 5 * m) :
    let ν₀ : ℝ := (pMinus - 1) / 4
    let ζ : ℝ := (3 / 2) * (pMinus - 1)
    let emb : Site → V := fun q => (ι q).getD v_def
    let S_layer (t : ℕ) : Finset Site := (closedCube z (6 * m)).filter fun q => supDist q z = t
    let D_layer (t : ℕ) : Finset V := (S_layer t).image emb
    let Vm := embeddedUniform ι (bandSet z m)
    let K := bandLoss F J ι z m ν₀
    let c_pass : ℝ := (c_F / (2 * (13 : ℝ) ^ 3)) * c_A
    let C_cell : ℝ := max (criticalA 1) (32 * C_F / c_F ^ 2 * c_A⁻¹)
    let C_fail : ℝ := C_cell * c_A⁻¹ * c_A⁻¹ * ((2 : ℝ) ^ ζ / ((2 : ℝ) ^ ζ - 1))
    ∃ (G_pass D_fail : ℕ → Finset V),
      (∀ t ∈ I, D_layer t ⊆ G_pass t ∪ D_fail t ∧ G_pass t ⊆ D_layer t ∧ D_fail t ⊆ D_layer t) ∧
      (∀ t ∈ I, ∀ v ∈ G_pass t,
        c_pass * (((2 ^ k_top : ℕ) : ℝ) / (m : ℝ)) ^ (3 - pMinus) * criticalA m ≤
          J.pairMeasure (fun w => if w = v then 1 else 0) Vm ∧
        J.pairMeasure (fun w => if w = v then 1 else 0) Vm ≤ C_row * criticalA m) ∧
      (∑ t ∈ I, recEnergy J (D_fail t) ^ 2 ≤
        C_fail * (m : ℝ) * (K / criticalA m) * (((2 ^ k_top : ℕ) : ℝ) / (m : ℝ)) ^ ζ) := by
  classical
  intro ν₀ ζ emb S_layer D_layer Vm K c_pass C_cell C_fail
  have hζ_pos : 0 < ζ := by dsimp [ζ]; linarith
  have h2ζ_gt1 : 1 < (2 : ℝ) ^ ζ := Real.one_lt_rpow one_lt_two hζ_pos
  have h6_sub15 : closedCube z (6 * m) ⊆ closedCube z (15 * m) :=
    AppA1Local261GProof.closedCube_mono z (by omega)
  have hemb_eq : ∀ q ∈ closedCube z (15 * m), ι q = some (emb q) := fun q hq => by
    have hsome := hHom.emb_some q hq
    dsimp [emb]; cases h : ι q with
    | none => simp [h] at hsome
    | some v => rfl
  -- Check `2^j_off * 2^k ≤ m` and `j₀ ≤ Nat.log 2 m - k` for all `k ≤ k_top`
  have hk_props : ∀ k ≤ k_top,
      2 ^ j_off * 2 ^ k ≤ m ∧ 4 * 2 ^ k ≤ m ∧ 2 ^ k ≤ m ∧ k ≤ Nat.log 2 m ∧ j₀ ≤ Nat.log 2 m - k := by
    intro k hk
    have hpow_le : 2 ^ k ≤ 2 ^ k_top := Nat.pow_le_pow_right (by omega) hk
    have h1 : 2 ^ j_off * 2 ^ k ≤ m :=
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (le_max_left _ _)) hpow_le).trans hk_top
    have h2 : 4 * 2 ^ k ≤ m :=
      (Nat.mul_le_mul_right _ (show 4 ≤ 2 ^ j_off by
        exact (show 2 ^ 2 ≤ 2 ^ j_off from Nat.pow_le_pow_right (by omega) hjoff2))).trans h1
    have h3 : 2 ^ k ≤ m := by omega
    have h4 : 2 ^ (k + j₀ + 1) ≤ m := by
      have hle : 2 ^ (j₀ + 1) * 2 ^ k ≤ m :=
        (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (le_max_right _ _)) hpow_le).trans hk_top
      rw [show k + j₀ + 1 = (j₀ + 1) + k by omega, pow_add]; exact hle
    have hlog : k + j₀ + 1 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by omega) h4
    exact ⟨h1, h2, h3, by omega, by omega⟩
  -- Define failing condition for a cube `(k, x)`
  let fails (k : ℕ) (x : Site) : Prop :=
    let α := embeddedUniform ι (bandCell x (2 ^ k))
    (((2 ^ k : ℕ) : ℝ) / (m : ℝ)) ^ ν₀ * criticalA (2 ^ k) <
      F.pairMeasure α α - J.pairMeasure α α
  let S_pass (t : ℕ) : Finset Site :=
    (S_layer t).filter fun q => ∀ k ≤ k_top, ¬ fails k (dyadicCorner z q (2 ^ k))
  let S_fail (t : ℕ) : Finset Site :=
    (S_layer t).filter fun q => ∃ k ≤ k_top, fails k (dyadicCorner z q (2 ^ k))
  let G_pass (t : ℕ) : Finset V := (S_pass t).image emb
  let D_fail (t : ℕ) : Finset V := (S_fail t).image emb
  -- Helper: invoke `hpass_row` for any `q ∈ S_layer t` (`t ∈ I`) passing all `j ≤ k_hi ≤ k_top`
  have hpass_apply : ∀ t ∈ I, ∀ q ∈ S_layer t, ∀ k_hi ≤ k_top,
      (∀ k ≤ k_hi, ¬ fails k (dyadicCorner z q (2 ^ k))) →
      let B := bandCell (dyadicCorner z q (2 ^ k_hi)) (2 ^ k_hi)
      let α := embeddedUniform ι B
      (c_F / 2) * criticalA (2 ^ k_hi) ≤
        J.pairMeasure (fun w => if w = emb q then 1 else 0) α ∧
      J.pairMeasure α α ≤ C_F * criticalA (2 ^ k_hi) := by
    intro t ht q hq k_hi hk_hi hnop B α
    have hqt : supDist q z = t := (Finset.mem_filter.mp hq).2
    have ht_bd := hI t ht
    have hq_in6 : q ∈ closedCube z (6 * m) := (Finset.mem_filter.mp hq).1
    have hB_grid : ∀ k ≤ k_hi, dyadicCorner z q (2 ^ k) ∈ bandGridCorners z m (2 ^ k) := fun k hk =>
      bandCell_dyadicCorner_sub_bandSet (Nat.one_le_pow k 2 (by omega))
        (hk_props k (hk.trans hk_hi)).2.1 (by omega) (by omega)
    have hB_sub6 : ∀ k ≤ k_hi, bandCell (dyadicCorner z q (2 ^ k)) (2 ^ k) ⊆ closedCube z (6 * m) :=
      fun k hk => ((Finset.mem_filter.mp (hB_grid k hk)).2.2).trans Finset.sdiff_subset
    have hrow_ge := hpass_row q k_hi (emb q) (hemb_eq q (h6_sub15 hq_in6))
      (fun k hk => (hk_props k (hk.trans hk_hi)).2.2.1)
      (fun w hw => hHom.emb_some w (h6_sub15 (hB_sub6 k_hi le_rfl hw)))
      (fun w₁ hw₁ w₂ hw₂ => hHom.emb_inj w₁ (h6_sub15 (hB_sub6 k_hi le_rfl hw₁))
        w₂ (h6_sub15 (hB_sub6 k_hi le_rfl hw₂)))
      (fun w₁ hw₁ w₂ hw₂ v₁ v₂ => hpw_6m w₁ (hB_sub6 k_hi le_rfl hw₁) w₂ (hB_sub6 k_hi le_rfl hw₂) v₁ v₂)
      (fun k hk => by
        have hc := hcell_6m (dyadicCorner z q (2 ^ k)) k (hB_sub6 k hk) (hk_props k (hk.trans hk_hi)).1
        have hq_inB : q ∈ bandCell (dyadicCorner z q (2 ^ k)) (2 ^ k) :=
          mem_bandCell_dyadicCorner z q (Nat.one_le_pow k 2 (by omega))
        have hq_bd := hc.1 q hq_inB (emb q) (hemb_eq q (h6_sub15 hq_in6))
        have hnf : ¬ fails k (dyadicCorner z q (2 ^ k)) := hnop k hk
        dsimp [fails] at hnf; push Not at hnf
        exact ⟨hq_bd.1, hq_bd.2, fun y hy vy hιy => (hc.1 y hy vy hιy).2, hc.2, hnf⟩)
      k_hi le_rfl (hk_props k_hi hk_hi).2.2.2.2
    have hc_hi := hcell_6m (dyadicCorner z q (2 ^ k_hi)) k_hi (hB_sub6 k_hi le_rfl) (hk_props k_hi hk_hi).1
    have hq_inB : q ∈ B := mem_bandCell_dyadicCorner z q (Nat.one_le_pow k_hi 2 (by omega))
    have hF_lo := (hc_hi.1 q hq_inB (emb q) (hemb_eq q (h6_sub15 hq_in6))).1
    have hJ_lo : (c_F / 2) * criticalA (2 ^ k_hi) ≤
        J.pairMeasure (fun w => if w = emb q then 1 else 0) α := by
      have h1 := mul_le_mul_of_nonneg_left hF_lo (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith
    have hJ_en : J.pairMeasure α α ≤ C_F * criticalA (2 ^ k_hi) := by
      have hα_nn : ∀ v, 0 ≤ α v := fun v =>
        Finset.sum_nonneg fun w _ => by unfold uniformWeight; split_ifs <;> positivity
      have hJ_le_F : J.pairMeasure α α ≤ F.pairMeasure α α := by
        unfold FiniteGraph.pairMeasure
        exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (fg_pair_mono hJF a b) (mul_nonneg (hα_nn a) (hα_nn b))
      have hF_en : F.pairMeasure α α ≤ C_F * criticalA (2 ^ k_hi) := by
        have hrew := pairMeasure_embeddedUniform_self_eq F ι β z (15 * m) hHom B
          (h6_sub15.trans' (hB_sub6 k_hi le_rfl)) v_def
        rw [hrew]
        have hsum_w : ∑ w ∈ B, uniformWeight B w = 1 := by
          unfold uniformWeight
          have hne : B.card ≠ 0 := by rw [card_bandCell]; positivity
          rw [Finset.sum_congr rfl (fun w hw => if_pos hw), Finset.sum_const, nsmul_eq_mul,
              mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hne)]
        calc ∑ w ∈ B, uniformWeight B w * F.pairMeasure (fun v => if v = emb w then 1 else 0) α
            ≤ ∑ w ∈ B, uniformWeight B w * (C_F * criticalA (2 ^ k_hi)) :=
              Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left
                (hc_hi.1 w hw (emb w) (hemb_eq w (h6_sub15 (hB_sub6 k_hi le_rfl hw)))).2
                (by unfold uniformWeight; split_ifs <;> positivity)
          _ = C_F * criticalA (2 ^ k_hi) := by rw [← Finset.sum_mul, hsum_w, one_mul]
      exact hJ_le_F.trans hF_en
    exact ⟨hJ_lo, hJ_en⟩
  refine ⟨G_pass, D_fail, ?_, ?_, ?_⟩
  · -- (1) Cover & subset properties
    intro t _
    refine ⟨?_, Finset.image_subset_image (Finset.filter_subset _ _),
      Finset.image_subset_image (Finset.filter_subset _ _)⟩
    intro v hv
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
    by_cases hp : ∀ k ≤ k_top, ¬ fails k (dyadicCorner z q (2 ^ k))
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hp⟩, rfl⟩)
    · push Not at hp
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hp⟩, rfl⟩)
  · -- (2) Passing group row bounds against `Vm`
    intro t ht v hv
    obtain ⟨q, hq_pass, rfl⟩ := Finset.mem_image.mp hv
    have hq_layer : q ∈ S_layer t := (Finset.mem_filter.mp hq_pass).1
    have hq_nop : ∀ k ≤ k_top, ¬ fails k (dyadicCorner z q (2 ^ k)) := (Finset.mem_filter.mp hq_pass).2
    have hq_in6 : q ∈ closedCube z (6 * m) := (Finset.mem_filter.mp hq_layer).1
    have hqt : supDist q z = t := (Finset.mem_filter.mp hq_layer).2
    have ht_bd := hI t ht
    -- Upper bound from `hrow_6m` + `J ≤ F`
    have hhi : J.pairMeasure (fun w => if w = emb q then 1 else 0) Vm ≤ C_row * criticalA m := by
      have hVm_nn : ∀ w, 0 ≤ Vm w := fun w =>
        Finset.sum_nonneg fun y _ => by unfold uniformWeight; split_ifs <;> positivity
      have hJF_row : J.pairMeasure (fun w => if w = emb q then 1 else 0) Vm ≤
          F.pairMeasure (fun w => if w = emb q then 1 else 0) Vm := by
        unfold FiniteGraph.pairMeasure
        exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (fg_pair_mono hJF a b)
            (mul_nonneg (show (0 : ℝ) ≤ if a = emb q then 1 else 0 by split_ifs <;> norm_num) (hVm_nn b))
      exact hJF_row.trans (hrow_6m q hq_in6 (emb q) (hemb_eq q (h6_sub15 hq_in6)))
    -- Lower bound: compare `α_{B_{k_top}}` to `Vm`
    set u_top : ℕ := 2 ^ k_top
    set B_top := bandCell (dyadicCorner z q u_top) u_top
    set α_top := embeddedUniform ι B_top
    have hB_grid : dyadicCorner z q u_top ∈ bandGridCorners z m u_top :=
      bandCell_dyadicCorner_sub_bandSet (Nat.one_le_pow k_top 2 (by omega))
        (hk_props k_top le_rfl).2.1 (by omega) (by omega)
    have hB_sub_band : B_top ⊆ bandSet z m := (Finset.mem_filter.mp hB_grid).2.2
    have hband_card_le : (bandSet z m).card ≤ (13 * m) ^ 3 := by
      have h1 : (bandSet z m).card ≤ (closedCube z (6 * m)).card :=
        Finset.card_le_card Finset.sdiff_subset
      rw [card_closedCube_eq] at h1
      exact h1.trans (Nat.pow_le_pow_left (by omega) 3)
    have hα_le_Vm : ∀ w : V, (((u_top : ℝ) / (13 * (m : ℝ))) ^ 3) * α_top w ≤ Vm w := by
      intro w
      dsimp [α_top, Vm]; unfold embeddedUniform embeddedWeight
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun y hy => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hB_sub_band fun y _ _ => by
          unfold uniformWeight; split_ifs <;> positivity)
      split_ifs with hιy
      · unfold uniformWeight
        rw [if_pos hy, if_pos (hB_sub_band hy), card_bandCell]
        have hband_pos : (0 : ℝ) < ((bandSet z m).card : ℝ) := by
          have : 0 < B_top.card := by rw [card_bandCell]; positivity
          exact Nat.cast_pos.mpr (this.trans_le (Finset.card_le_card hB_sub_band))
        have hle_inv : (((13 * m : ℕ) : ℝ) ^ 3)⁻¹ ≤ ((bandSet z m).card : ℝ)⁻¹ :=
          inv_anti₀ hband_pos (by exact_mod_cast hband_card_le)
        have hu_ne : (u_top : ℝ) ≠ 0 := by positivity
        calc ((u_top : ℝ) / (13 * (m : ℝ))) ^ 3 * ((u_top ^ 3 : ℕ) : ℝ)⁻¹
            = (((13 * m : ℕ) : ℝ) ^ 3)⁻¹ := by push_cast; field_simp [hu_ne]
          _ ≤ ((bandSet z m).card : ℝ)⁻¹ := hle_inv
      · simp
    have hJ_lo_top := (hpass_apply t ht q hq_layer k_top le_rfl hq_nop).1
    have hJ_Vm_ge : ((u_top : ℝ) / (13 * (m : ℝ))) ^ 3 *
        J.pairMeasure (fun w => if w = emb q then 1 else 0) α_top ≤
        J.pairMeasure (fun w => if w = emb q then 1 else 0) Vm := by
      unfold FiniteGraph.pairMeasure
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      have h1 := mul_le_mul_of_nonneg_left (hα_le_Vm b)
        (mul_nonneg (show (0 : ℝ) ≤ if a = emb q then 1 else 0 by split_ifs <;> norm_num)
          (fg_pair_nonneg J a b))
      linarith
    have hAu_ge : c_A * ((m : ℝ) / (u_top : ℝ)) ^ pMinus * criticalA m ≤ criticalA u_top :=
      (le_div_iff₀ (hA_pos m)).mp (hA_ratio u_top m (Nat.one_le_pow k_top 2 (by omega))
        (hk_props k_top le_rfl).2.2.1).1
    have hum_pos : 0 < (u_top : ℝ) / (m : ℝ) := by positivity
    have hpow_comb : ((u_top : ℝ) / (m : ℝ)) ^ 3 * ((m : ℝ) / (u_top : ℝ)) ^ pMinus =
        ((u_top : ℝ) / (m : ℝ)) ^ (3 - pMinus) := by
      rw [show ((u_top : ℝ) / (m : ℝ)) ^ 3 = ((u_top : ℝ) / (m : ℝ)) ^ (3 : ℝ) by norm_cast,
          show ((m : ℝ) / (u_top : ℝ)) ^ pMinus = ((u_top : ℝ) / (m : ℝ)) ^ (-pMinus) by
            rw [Real.rpow_neg hum_pos.le, ← Real.inv_rpow hum_pos.le, inv_div],
          ← Real.rpow_add hum_pos, sub_eq_add_neg]
    have hlo : c_pass * ((u_top : ℝ) / (m : ℝ)) ^ (3 - pMinus) * criticalA m ≤
        J.pairMeasure (fun w => if w = emb q then 1 else 0) Vm := by
      calc c_pass * ((u_top : ℝ) / (m : ℝ)) ^ (3 - pMinus) * criticalA m
          = ((u_top : ℝ) / (13 * (m : ℝ))) ^ 3 *
              ((c_F / 2) * (c_A * ((m : ℝ) / (u_top : ℝ)) ^ pMinus * criticalA m)) := by
              rw [← hpow_comb]; dsimp [c_pass]; ring
        _ ≤ ((u_top : ℝ) / (13 * (m : ℝ))) ^ 3 * ((c_F / 2) * criticalA u_top) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAu_ge (by positivity)) (by positivity)
        _ ≤ ((u_top : ℝ) / (13 * (m : ℝ))) ^ 3 *
              J.pairMeasure (fun w => if w = emb q then 1 else 0) α_top :=
              mul_le_mul_of_nonneg_left hJ_lo_top (by positivity)
        _ ≤ J.pairMeasure (fun w => if w = emb q then 1 else 0) Vm := hJ_Vm_ge
    exact ⟨hlo, hhi⟩
  · -- (3) Failing-cube reciprocal energy sum over `t ∈ I`
    let fail_set (k : ℕ) : Finset Site :=
      (bandGridCorners z m (2 ^ k)).filter (fails k)
    let F_cell (t k : ℕ) (x : Site) : Finset V :=
      ((S_layer t).filter fun q =>
        (∀ j < k, ¬ fails j (dyadicCorner z q (2 ^ j))) ∧
        dyadicCorner z q (2 ^ k) = x).image emb
    -- Cover `D_fail t` by `⋃_{k ≤ k_top} ⋃_{x ∈ fail_set k} F_cell t k x`
    have hcover_t : ∀ t ∈ I,
        recEnergy J (D_fail t) ^ 2 ≤
          ∑ k ∈ Finset.range (k_top + 1), ∑ x ∈ fail_set k, recEnergy J (F_cell t k x) ^ 2 := by
      intro t ht
      let idx : Finset (Σ _ : ℕ, Site) := (Finset.range (k_top + 1)).sigma fail_set
      have hsub_u : D_fail t ⊆ idx.biUnion fun p => F_cell t p.1 p.2 := by
        intro v hv
        obtain ⟨q, hqf, rfl⟩ := Finset.mem_image.mp hv
        have hq_layer : q ∈ S_layer t := (Finset.mem_filter.mp hqf).1
        have hex : ∃ k, k ≤ k_top ∧ fails k (dyadicCorner z q (2 ^ k)) := (Finset.mem_filter.mp hqf).2
        let k_min : ℕ := Nat.find hex
        have hk_spec : k_min ≤ k_top ∧ fails k_min (dyadicCorner z q (2 ^ k_min)) := Nat.find_spec hex
        have hk_min_prop : ∀ j < k_min, ¬ fails j (dyadicCorner z q (2 ^ j)) := fun j hj => by
          have := Nat.find_min hex hj
          push Not at this; exact this (by omega)
        have hqt : supDist q z = t := (Finset.mem_filter.mp hq_layer).2
        have ht_bd := hI t ht
        have hx_grid : dyadicCorner z q (2 ^ k_min) ∈ bandGridCorners z m (2 ^ k_min) :=
          bandCell_dyadicCorner_sub_bandSet (Nat.one_le_pow k_min 2 (by omega))
            (hk_props k_min hk_spec.1).2.1 (by omega) (by omega)
        refine Finset.mem_biUnion.mpr ⟨⟨k_min, dyadicCorner z q (2 ^ k_min)⟩, ?_, ?_⟩
        · exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk_spec.1),
            Finset.mem_filter.mpr ⟨hx_grid, hk_spec.2⟩⟩
        · exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq_layer, hk_min_prop, rfl⟩, rfl⟩
      exact (recEnergy_sq_subadd J (D_fail t) idx (fun p => F_cell t p.1 p.2) hsub_u).trans_eq
        (Finset.sum_sigma _ _ _)
    -- Per-cell energy bound `recEnergy J (F_cell t k x) ^ 2 ≤ C_cell / A_{2^k}`
    have hcell_en : ∀ t ∈ I, ∀ k ≤ k_top, ∀ x ∈ fail_set k,
        recEnergy J (F_cell t k x) ^ 2 ≤ C_cell / criticalA (2 ^ k) := by
      intro t ht k hk x hx
      cases k with
      | zero =>
          have hsub1 : F_cell t 0 x ⊆ {emb x} := by
            intro v hv
            obtain ⟨q, hqf, rfl⟩ := Finset.mem_image.mp hv
            have hdc : dyadicCorner z q 1 = x := (Finset.mem_filter.mp hqf).2.2
            have hqx : q = x := by
              have hin := mem_bandCell_dyadicCorner z q le_rfl
              rw [hdc, mem_bandCell_iff] at hin
              funext i; have hi := hin i; omega
            rw [hqx, Finset.mem_singleton]
          by_cases hemp : (F_cell t 0 x).Nonempty
          · obtain ⟨v, hv⟩ := hemp
            have heq : F_cell t 0 x = {emb x} := by
              ext w; constructor
              · exact fun hw => hsub1 hw
              · intro hw; rw [Finset.mem_singleton.mp hw]
                have hveq : v = emb x := Finset.mem_singleton.mp (hsub1 hv)
                exact hveq ▸ hv
            rw [heq]
            have h1 := pow_le_pow_left₀ (recEnergy_nonneg J {emb x}) (recEnergy_singleton_le J (emb x)) 2
            simp only [one_pow, pow_zero] at h1 ⊢
            calc recEnergy J {emb x} ^ 2 ≤ 1 := h1
              _ = criticalA 1 / criticalA 1 := (div_self (hA_pos 1).ne').symm
              _ ≤ C_cell / criticalA 1 :=
                  div_le_div_of_nonneg_right (le_max_left _ _) (hA_pos 1).le
          · have heq : F_cell t 0 x = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
            have h0 : recEnergy J (F_cell t 0 x) = 0 := by
              rw [heq]; unfold recEnergy
              have hset : {r : ℝ | r = 0 ∨ ∃ π : V → ℝ, (∀ v, 0 ≤ π v) ∧ (∀ v, v ∉ (∅ : Finset V) → π v = 0) ∧
                  (∑ v ∈ (∅ : Finset V), π v = 1) ∧ 0 < J.pairMeasure π π ∧ r = 1 / √(J.pairMeasure π π)} = {0} := by
                ext r; simp
              rw [hset, csSup_singleton]
            rw [h0, zero_pow two_ne_zero]
            exact div_nonneg (lt_of_lt_of_le (hA_pos 1) (le_max_left _ _)).le (hA_pos _).le
      | succ k' =>
          obtain ⟨children, hch_card, hch_cov, hch_dvd⟩ := bandCell_eight_children x k'
          have hx_dvd : ∀ i : Fin 3, ((2 ^ (k' + 1) : ℕ) : ℤ) ∣ x i - z i :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1
          let F_child (c : Site) : Finset V :=
            ((S_layer t).filter fun q =>
              (∀ j < k' + 1, ¬ fails j (dyadicCorner z q (2 ^ j))) ∧
              dyadicCorner z q (2 ^ (k' + 1)) = x ∧
              q ∈ bandCell c (2 ^ k')).image emb
          have hsub_ch : F_cell t (k' + 1) x ⊆ children.biUnion F_child := by
            intro v hv
            obtain ⟨q, hqf, rfl⟩ := Finset.mem_image.mp hv
            have hq_layer := (Finset.mem_filter.mp hqf).1
            have hq_nop := (Finset.mem_filter.mp hqf).2.1
            have hq_dc := (Finset.mem_filter.mp hqf).2.2
            have hq_inB : q ∈ bandCell x (2 ^ (k' + 1)) := by
              rw [← hq_dc]; exact mem_bandCell_dyadicCorner z q (Nat.one_le_pow _ 2 (by omega))
            obtain ⟨c, hc_mem, hq_inc⟩ := hch_cov q hq_inB
            exact Finset.mem_biUnion.mpr ⟨c, hc_mem, Finset.mem_image.mpr
              ⟨q, Finset.mem_filter.mpr ⟨hq_layer, hq_nop, hq_dc, hq_inc⟩, rfl⟩⟩
          have hch_bound : ∀ c ∈ children,
              recEnergy J (F_child c) ^ 2 ≤ (4 * C_F / c_F ^ 2) / criticalA (2 ^ k') := by
            intro c hc
            by_cases hne : (F_child c).Nonempty
            · obtain ⟨v0, hv0⟩ := hne
              obtain ⟨q0, hq0, _⟩ := Finset.mem_image.mp hv0
              have hq0_layer := (Finset.mem_filter.mp hq0).1
              have hq0_nop := (Finset.mem_filter.mp hq0).2.1
              have hq0_inc := (Finset.mem_filter.mp hq0).2.2.2
              have hdc0 : dyadicCorner z q0 (2 ^ k') = c :=
                dyadicCorner_eq_of_mem (Nat.one_le_pow k' 2 (by omega)) (hch_dvd z hx_dvd c hc) hq0_inc
              let α_c := embeddedUniform ι (bandCell c (2 ^ k'))
              have hα_en : J.pairMeasure α_c α_c ≤ C_F * criticalA (2 ^ k') := by
                have h := (hpass_apply t ht q0 hq0_layer k' (by omega)
                  (fun j hj => hq0_nop j (by omega))).2
                rwa [hdc0] at h
              have hrow_lo : ∀ v ∈ F_child c,
                  (c_F / 2) * criticalA (2 ^ k') ≤
                    J.pairMeasure (fun w => if w = v then 1 else 0) α_c := by
                intro v hv
                obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
                have hq_layer := (Finset.mem_filter.mp hq).1
                have hq_nop := (Finset.mem_filter.mp hq).2.1
                have hq_inc := (Finset.mem_filter.mp hq).2.2.2
                have hdc : dyadicCorner z q (2 ^ k') = c :=
                  dyadicCorner_eq_of_mem (Nat.one_le_pow k' 2 (by omega)) (hch_dvd z hx_dvd c hc) hq_inc
                have h := (hpass_apply t ht q hq_layer k' (by omega)
                  (fun j hj => hq_nop j (by omega))).1
                rwa [hdc] at h
              have hrec := recEnergy_sq_of_row_lower J (F_child c) α_c
                (mul_pos (by positivity) (hA_pos _))
                (mul_nonneg hC_F.le (hA_pos _).le) hrow_lo hα_en
              refine hrec.trans (le_of_eq ?_)
              have hA_ne : criticalA (2 ^ k') ≠ 0 := (hA_pos _).ne'
              field_simp [hc_F.ne', hA_ne]; ring
            · have heq : F_child c = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
              have h0 : recEnergy J (F_child c) = 0 := by
                rw [heq]; unfold recEnergy
                have hset : {r : ℝ | r = 0 ∨ ∃ π : V → ℝ, (∀ v, 0 ≤ π v) ∧ (∀ v, v ∉ (∅ : Finset V) → π v = 0) ∧
                    (∑ v ∈ (∅ : Finset V), π v = 1) ∧ 0 < J.pairMeasure π π ∧ r = 1 / √(J.pairMeasure π π)} = {0} := by
                  ext r; simp
                rw [hset, csSup_singleton]
              have hA_nn : 0 ≤ criticalA (2 ^ k') := (hA_pos _).le
              rw [h0, zero_pow two_ne_zero]; positivity
          have hsum_ch : recEnergy J (F_cell t (k' + 1) x) ^ 2 ≤
              (32 * C_F / c_F ^ 2) / criticalA (2 ^ k') := by
            have hA_nn : 0 ≤ criticalA (2 ^ k') := (hA_pos _).le
            calc recEnergy J (F_cell t (k' + 1) x) ^ 2
                ≤ ∑ c ∈ children, recEnergy J (F_child c) ^ 2 :=
                  recEnergy_sq_subadd J (F_cell t (k' + 1) x) children F_child hsub_ch
              _ ≤ ∑ _c ∈ children, ((4 * C_F / c_F ^ 2) / criticalA (2 ^ k')) :=
                  Finset.sum_le_sum hch_bound
              _ = (children.card : ℝ) * ((4 * C_F / c_F ^ 2) / criticalA (2 ^ k')) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ 8 * ((4 * C_F / c_F ^ 2) / criticalA (2 ^ k')) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hch_card) (by positivity)
              _ = (32 * C_F / c_F ^ 2) / criticalA (2 ^ k') := by ring
          have hA_step : criticalA (2 ^ (k' + 1)) ≤ c_A⁻¹ * criticalA (2 ^ k') := by
            have hrat := (hA_ratio (2 ^ k') (2 ^ (k' + 1)) (Nat.one_le_pow k' 2 (by omega))
              (Nat.pow_le_pow_right (by omega) (by omega))).1
            have hge1 : (1 : ℝ) ≤ ((2 ^ (k' + 1) : ℕ) : ℝ) / ((2 ^ k' : ℕ) : ℝ) := by
              rw [one_le_div (by positivity)]; exact_mod_cast (Nat.pow_le_pow_right (by omega) (by omega))
            have hca : c_A * criticalA (2 ^ (k' + 1)) ≤ criticalA (2 ^ k') :=
              (le_div_iff₀ (hA_pos _)).mp
                ((le_mul_of_one_le_right hc_A.le (Real.one_le_rpow hge1 (by linarith))).trans hrat)
            calc criticalA (2 ^ (k' + 1))
                = c_A⁻¹ * (c_A * criticalA (2 ^ (k' + 1))) := by field_simp [hc_A.ne']
              _ ≤ c_A⁻¹ * criticalA (2 ^ k') := mul_le_mul_of_nonneg_left hca (inv_nonneg.mpr hc_A.le)
          have hinv_A : (criticalA (2 ^ k'))⁻¹ ≤ c_A⁻¹ * (criticalA (2 ^ (k' + 1)))⁻¹ := by
            have h1 := mul_le_mul_of_nonneg_left hA_step (inv_nonneg.mpr (hA_pos (2 ^ k')).le)
            have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (hA_pos (2 ^ (k' + 1))).le)
            have hne1 : criticalA (2 ^ k') ≠ 0 := (hA_pos _).ne'
            have hne2 : criticalA (2 ^ (k' + 1)) ≠ 0 := (hA_pos _).ne'
            have h3 : (criticalA (2 ^ k'))⁻¹ * criticalA (2 ^ (k' + 1)) * (criticalA (2 ^ (k' + 1)))⁻¹ =
                (criticalA (2 ^ k'))⁻¹ := by field_simp [hne2]
            have h4 : (criticalA (2 ^ k'))⁻¹ * (c_A⁻¹ * criticalA (2 ^ k')) * (criticalA (2 ^ (k' + 1)))⁻¹ =
                c_A⁻¹ * (criticalA (2 ^ (k' + 1)))⁻¹ := by field_simp [hne1]
            linarith
          calc recEnergy J (F_cell t (k' + 1) x) ^ 2
              ≤ (32 * C_F / c_F ^ 2) * (criticalA (2 ^ k'))⁻¹ := by
                simpa [div_eq_mul_inv] using hsum_ch
            _ ≤ (32 * C_F / c_F ^ 2) * (c_A⁻¹ * (criticalA (2 ^ (k' + 1)))⁻¹) :=
                mul_le_mul_of_nonneg_left hinv_A (by positivity)
            _ = (32 * C_F / c_F ^ 2 * c_A⁻¹) / criticalA (2 ^ (k' + 1)) := by ring
            _ ≤ C_cell / criticalA (2 ^ (k' + 1)) :=
                div_le_div_of_nonneg_right (le_max_right _ _) (hA_pos _).le
    -- Sum over `t ∈ I`, swap with `k` and `x ∈ fail_set k`
    have hswap_sum : ∑ t ∈ I, recEnergy J (D_fail t) ^ 2 ≤
        ∑ k ∈ Finset.range (k_top + 1),
          ∑ x ∈ fail_set k, ∑ t ∈ I, recEnergy J (F_cell t k x) ^ 2 := by
      calc ∑ t ∈ I, recEnergy J (D_fail t) ^ 2
          ≤ ∑ t ∈ I, ∑ k ∈ Finset.range (k_top + 1), ∑ x ∈ fail_set k,
              recEnergy J (F_cell t k x) ^ 2 := Finset.sum_le_sum hcover_t
        _ = ∑ k ∈ Finset.range (k_top + 1), ∑ t ∈ I, ∑ x ∈ fail_set k,
              recEnergy J (F_cell t k x) ^ 2 := Finset.sum_comm
        _ = ∑ k ∈ Finset.range (k_top + 1), ∑ x ∈ fail_set k, ∑ t ∈ I,
              recEnergy J (F_cell t k x) ^ 2 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    -- For each `(k, x)`, at most `2^k` layers `t ∈ I` have `F_cell t k x` nonempty
    have hper_kx : ∀ k ∈ Finset.range (k_top + 1), ∀ x ∈ fail_set k,
        ∑ t ∈ I, recEnergy J (F_cell t k x) ^ 2 ≤
          ((2 ^ k : ℕ) : ℝ) * (C_cell / criticalA (2 ^ k)) := by
      intro k hk_mem x hx
      have hk : k ≤ k_top := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
      let p_hit : ℕ → Prop := fun t => ∃ q ∈ bandCell x (2 ^ k), supDist q z = t
      let hit : Finset ℕ := I.filter p_hit
      have hsub_hit : ∑ t ∈ I, recEnergy J (F_cell t k x) ^ 2 =
          ∑ t ∈ hit, recEnergy J (F_cell t k x) ^ 2 := by
        symm; refine Finset.sum_subset (Finset.filter_subset p_hit I) fun t ht hnhit => ?_
        have hemp : F_cell t k x = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro v hv
          obtain ⟨q, hqf, _⟩ := Finset.mem_image.mp hv
          have hqt : supDist q z = t := (Finset.mem_filter.mp (Finset.mem_filter.mp hqf).1).2
          have hq_dc : dyadicCorner z q (2 ^ k) = x := (Finset.mem_filter.mp hqf).2.2
          have hq_inB : q ∈ bandCell x (2 ^ k) :=
            hq_dc ▸ mem_bandCell_dyadicCorner z q (Nat.one_le_pow k 2 (by omega))
          exact hnhit (Finset.mem_filter.mpr ⟨ht, q, hq_inB, hqt⟩)
        have h0 : recEnergy J (F_cell t k x) = 0 := by
          rw [hemp]; unfold recEnergy
          have hset : {r : ℝ | r = 0 ∨ ∃ π : V → ℝ, (∀ v, 0 ≤ π v) ∧ (∀ v, v ∉ (∅ : Finset V) → π v = 0) ∧
              (∑ v ∈ (∅ : Finset V), π v = 1) ∧ 0 < J.pairMeasure π π ∧ r = 1 / √(J.pairMeasure π π)} = {0} := by
            ext r; simp
          rw [hset, csSup_singleton]
        rw [h0, zero_pow two_ne_zero]
      rw [hsub_hit]
      have hcard_hit : hit.card ≤ 2 ^ k :=
        bandCell_layers_card_le hit z x (2 ^ k) (Nat.one_le_pow k 2 (by omega))
          (fun t ht => (Finset.mem_filter.mp ht).2)
      calc ∑ t ∈ hit, recEnergy J (F_cell t k x) ^ 2
          ≤ ∑ _t ∈ hit, (C_cell / criticalA (2 ^ k)) :=
            Finset.sum_le_sum fun t ht => hcell_en t (Finset.mem_filter.mp ht).1 k hk x hx
        _ = (hit.card : ℝ) * (C_cell / criticalA (2 ^ k)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 ^ k : ℕ) : ℝ) * (C_cell / criticalA (2 ^ k)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_hit)
              (div_nonneg (lt_of_lt_of_le (hA_pos 1) (le_max_left _ _)).le (hA_pos _).le)
    -- Bound each scale `k` and sum geometric series `∑_{k=0}^{k_top} (2^k / m)^ζ`
    have hscale_k : ∀ k ∈ Finset.range (k_top + 1),
        ∑ x ∈ fail_set k, ∑ t ∈ I, recEnergy J (F_cell t k x) ^ 2 ≤
          C_cell * c_A⁻¹ * c_A⁻¹ * (m : ℝ) * (K / criticalA m) *
            (((2 ^ k : ℕ) : ℝ) / (m : ℝ)) ^ ζ := by
      intro k hk_mem
      have hk : k ≤ k_top := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
      set u : ℕ := 2 ^ k
      have hu1 : 1 ≤ u := Nat.one_le_pow k 2 (by omega)
      have hu_m : u ≤ m := (hk_props k hk).2.2.1
      have hA_lo := (hA_ratio u m hu1 hu_m).1
      have hfail_card : ((fail_set k).card : ℝ) ≤
          c_A⁻¹ * K * ((m : ℝ) / (u : ℝ)) ^ (3 + 2 * ν₀ - pMinus) := by
        have h1 := failing_cubes_card_le (ν₀ := ν₀) F J ι z m k hc_A hJF hm1
          (hk_props k hk).2.2.2.1 hA_pos hA_lo
        have hsub_fc : fail_set k ⊆ (bandGridCorners z m u).filter (fun x =>
            let α := embeddedUniform ι (bandCell x u)
            ((u : ℝ) / (m : ℝ)) ^ ν₀ * criticalA u < F.pairMeasure α α - J.pairMeasure α α) :=
          fun x hx => Finset.mem_filter.mpr (Finset.mem_filter.mp hx)
        exact (Nat.cast_le.mpr (Finset.card_le_card hsub_fc)).trans h1
      have hAm_over_Au : criticalA m / criticalA u ≤ c_A⁻¹ * ((u : ℝ) / (m : ℝ)) ^ pMinus := by
        have hca : c_A * ((m : ℝ) / (u : ℝ)) ^ pMinus * criticalA m ≤ criticalA u :=
          (le_div_iff₀ (hA_pos m)).mp hA_lo
        have hinv : (((m : ℝ) / (u : ℝ)) ^ pMinus)⁻¹ = ((u : ℝ) / (m : ℝ)) ^ pMinus := by
          rw [← Real.inv_rpow (by positivity), inv_div]
        rw [div_le_iff₀ (hA_pos u)]
        calc criticalA m
            = (c_A * ((m : ℝ) / (u : ℝ)) ^ pMinus)⁻¹ *
                (c_A * ((m : ℝ) / (u : ℝ)) ^ pMinus * criticalA m) := by
                have hne : c_A * ((m : ℝ) / (u : ℝ)) ^ pMinus ≠ 0 := by positivity
                field_simp [hne]
          _ ≤ (c_A * ((m : ℝ) / (u : ℝ)) ^ pMinus)⁻¹ * criticalA u :=
              mul_le_mul_of_nonneg_left hca (by positivity)
          _ = c_A⁻¹ * ((u : ℝ) / (m : ℝ)) ^ pMinus * criticalA u := by
              rw [mul_inv, hinv]
      have hum_pos : 0 < (u : ℝ) / (m : ℝ) := by positivity
      have hexp_eq : ((m : ℝ) / (u : ℝ)) ^ (3 + 2 * ν₀ - pMinus) *
          (((u : ℝ) / (m : ℝ)) * ((u : ℝ) / (m : ℝ)) ^ pMinus) =
          ((u : ℝ) / (m : ℝ)) ^ ζ := by
        have h1 : ((m : ℝ) / (u : ℝ)) ^ (3 + 2 * ν₀ - pMinus) =
            ((u : ℝ) / (m : ℝ)) ^ (-(3 + 2 * ν₀ - pMinus)) := by
          rw [Real.rpow_neg hum_pos.le, ← Real.inv_rpow hum_pos.le, inv_div]
        calc ((m : ℝ) / (u : ℝ)) ^ (3 + 2 * ν₀ - pMinus) *
              (((u : ℝ) / (m : ℝ)) * ((u : ℝ) / (m : ℝ)) ^ pMinus)
            = ((u : ℝ) / (m : ℝ)) ^ (-(3 + 2 * ν₀ - pMinus)) *
                (((u : ℝ) / (m : ℝ)) ^ (1 : ℝ) * ((u : ℝ) / (m : ℝ)) ^ pMinus) := by
              rw [h1, Real.rpow_one]
          _ = ((u : ℝ) / (m : ℝ)) ^ (-(3 + 2 * ν₀ - pMinus) + (1 + pMinus)) := by
              rw [← Real.rpow_add hum_pos, ← Real.rpow_add hum_pos]
          _ = ((u : ℝ) / (m : ℝ)) ^ ζ := by congr 1; dsimp [ν₀, ζ]; ring
      have hK_nn : 0 ≤ K := by
        dsimp [K, bandLoss]
        refine add_nonneg zero_le_one (Finset.sum_nonneg fun j _ =>
          mul_nonneg (Real.rpow_nonneg (by positivity) _) (Finset.sum_nonneg fun c _ =>
            div_nonneg ?_ (hA_pos m).le))
        unfold FiniteGraph.pairMeasure; rw [sub_nonneg]
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (fg_pair_mono hJF a b)
            (mul_nonneg (Finset.sum_nonneg fun _ _ => by unfold uniformWeight; split_ifs <;> positivity)
              (Finset.sum_nonneg fun _ _ => by unfold uniformWeight; split_ifs <;> positivity))
      have hCcell_nn : 0 ≤ C_cell := (lt_of_lt_of_le (hA_pos 1) (le_max_left _ _)).le
      have hAu_nn : 0 ≤ criticalA u := (hA_pos u).le
      have hAm_nn : 0 ≤ criticalA m := (hA_pos m).le
      have hAm_ne : criticalA m ≠ 0 := (hA_pos m).ne'
      have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm1).ne'
      calc ∑ x ∈ fail_set k, ∑ t ∈ I, recEnergy J (F_cell t k x) ^ 2
          ≤ ∑ _x ∈ fail_set k, ((u : ℝ) * (C_cell / criticalA u)) :=
            Finset.sum_le_sum fun x hx => hper_kx k hk_mem x hx
        _ = ((fail_set k).card : ℝ) * ((u : ℝ) * (C_cell / criticalA u)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (c_A⁻¹ * K * ((m : ℝ) / (u : ℝ)) ^ (3 + 2 * ν₀ - pMinus)) *
              ((u : ℝ) * (C_cell / criticalA u)) :=
            mul_le_mul_of_nonneg_right hfail_card (by positivity)
        _ = C_cell * c_A⁻¹ * (m : ℝ) * (K / criticalA m) *
              (((m : ℝ) / (u : ℝ)) ^ (3 + 2 * ν₀ - pMinus) * ((u : ℝ) / (m : ℝ))) *
              (criticalA m / criticalA u) := by
            field_simp [hAm_ne, hm_ne]
        _ ≤ C_cell * c_A⁻¹ * (m : ℝ) * (K / criticalA m) *
              (((m : ℝ) / (u : ℝ)) ^ (3 + 2 * ν₀ - pMinus) * ((u : ℝ) / (m : ℝ))) *
              (c_A⁻¹ * ((u : ℝ) / (m : ℝ)) ^ pMinus) :=
            mul_le_mul_of_nonneg_left hAm_over_Au (by positivity)
        _ = C_cell * c_A⁻¹ * c_A⁻¹ * (m : ℝ) * (K / criticalA m) *
              (((m : ℝ) / (u : ℝ)) ^ (3 + 2 * ν₀ - pMinus) *
                (((u : ℝ) / (m : ℝ)) * ((u : ℝ) / (m : ℝ)) ^ pMinus)) := by ring
        _ = _ := by rw [hexp_eq]
    -- Geometric series `∑_{k=0}^{k_top} (2^k / m)^ζ ≤ (2^ζ / (2^ζ - 1)) * (2^{k_top} / m)^ζ`
    have hgeom : ∑ k ∈ Finset.range (k_top + 1), (((2 ^ k : ℕ) : ℝ) / (m : ℝ)) ^ ζ ≤
        ((2 : ℝ) ^ ζ / ((2 : ℝ) ^ ζ - 1)) * (((2 ^ k_top : ℕ) : ℝ) / (m : ℝ)) ^ ζ := by
      let r : ℝ := (2 : ℝ) ^ ζ
      have hr_gt1 : 1 < r := h2ζ_gt1
      have hterm : ∀ k : ℕ, (((2 ^ k : ℕ) : ℝ) / (m : ℝ)) ^ ζ = r ^ k * ((m : ℝ) ^ ζ)⁻¹ := by
        intro k
        rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv]
        congr 1; push_cast
        rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two, mul_comm,
            Real.rpow_mul zero_le_two, Real.rpow_natCast]
      simp_rw [hterm, ← Finset.sum_mul]
      have hgs : ∑ k ∈ Finset.range (k_top + 1), r ^ k = (r ^ (k_top + 1) - 1) / (r - 1) := by
        rw [geom_sum_eq hr_gt1.ne']
      rw [hgs]
      have hle : (r ^ (k_top + 1) - 1) / (r - 1) ≤ (r / (r - 1)) * r ^ k_top := by
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by linarith)]
        rw [pow_succ]; linarith
      calc ((r ^ (k_top + 1) - 1) / (r - 1)) * ((m : ℝ) ^ ζ)⁻¹
          ≤ ((r / (r - 1)) * r ^ k_top) * ((m : ℝ) ^ ζ)⁻¹ :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (r / (r - 1)) * (r ^ k_top * ((m : ℝ) ^ ζ)⁻¹) := by ring
    have hK_nn : 0 ≤ K := by
      dsimp [K, bandLoss]
      refine add_nonneg zero_le_one (Finset.sum_nonneg fun j _ =>
        mul_nonneg (Real.rpow_nonneg (by positivity) _) (Finset.sum_nonneg fun c _ =>
          div_nonneg ?_ (hA_pos m).le))
      unfold FiniteGraph.pairMeasure; rw [sub_nonneg]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left (fg_pair_mono hJF a b)
          (mul_nonneg (Finset.sum_nonneg fun _ _ => by unfold uniformWeight; split_ifs <;> positivity)
            (Finset.sum_nonneg fun _ _ => by unfold uniformWeight; split_ifs <;> positivity))
    have hCcell_nn : 0 ≤ C_cell := (lt_of_lt_of_le (hA_pos 1) (le_max_left _ _)).le
    have hAm_nn : 0 ≤ criticalA m := (hA_pos m).le
    calc ∑ t ∈ I, recEnergy J (D_fail t) ^ 2
        ≤ ∑ k ∈ Finset.range (k_top + 1),
            C_cell * c_A⁻¹ * c_A⁻¹ * (m : ℝ) * (K / criticalA m) *
              (((2 ^ k : ℕ) : ℝ) / (m : ℝ)) ^ ζ :=
          hswap_sum.trans (Finset.sum_le_sum hscale_k)
      _ = C_cell * c_A⁻¹ * c_A⁻¹ * (m : ℝ) * (K / criticalA m) *
            ∑ k ∈ Finset.range (k_top + 1), (((2 ^ k : ℕ) : ℝ) / (m : ℝ)) ^ ζ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C_cell * c_A⁻¹ * c_A⁻¹ * (m : ℝ) * (K / criticalA m) *
            (((2 : ℝ) ^ ζ / ((2 : ℝ) ^ ζ - 1)) * (((2 ^ k_top : ℕ) : ℝ) / (m : ℝ)) ^ ζ) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = C_fail * (m : ℝ) * (K / criticalA m) * (((2 ^ k_top : ℕ) : ℝ) / (m : ℝ)) ^ ζ := by
          dsimp [C_fail]; ring

/-- **Middle-band average reciprocal energy bound on `I₀ = Icc (3m + m/2) (4m + m/2)`:**
`(1 / |I₀|) ∑_{t ∈ I₀} recEnergy J D_t ^ 2 ≤ C_rec * K / criticalA m` for ALL `m ≥ 1`! -/
private theorem layer_recEnergy_I0_avg_le {V : Type} [Fintype V] [DecidableEq V]
    {pMinus pPlus c_A C_A c_F C_F C_sh C_row : ℝ} {j_off j₀ : ℕ}
    (hpM1 : 1 < pMinus) (hpM_lt : pMinus < 3 / 2)
    (hc_A : 0 < c_A) (hc_F : 0 < c_F) (hC_F : 0 < C_F) (hC_row : 0 < C_row)
    (hjoff2 : 2 ≤ j_off)
    (hA_pos : ∀ r, 0 < criticalA r)
    (hA_ratio : ∀ r r' : ℕ, 1 ≤ r → r ≤ r' →
      c_A * ((r' : ℝ) / (r : ℝ)) ^ pMinus ≤ criticalA r / criticalA r' ∧
      criticalA r / criticalA r' ≤ C_A * ((r' : ℝ) / (r : ℝ)) ^ pPlus)
    (F J : FiniteGraph V) (ι : Site → Option V) (β : ℝ) (z : Site) (m : ℕ)
    (v_def : V) (hm1 : 1 ≤ m) (hHom : IsHomogeneousInCube F ι β z (15 * m))
    (hJF : J.IsSubgraph F)
    (hpass_row : ∀ (p : Site) (k_hi : ℕ) (vp : V),
      ι p = some vp → (∀ k ≤ k_hi, 2 ^ k ≤ m) →
      (∀ q ∈ bandCell (dyadicCorner z p (2 ^ k_hi)) (2 ^ k_hi), (ι q).isSome) →
      (∀ q₁ ∈ bandCell (dyadicCorner z p (2 ^ k_hi)) (2 ^ k_hi),
       ∀ q₂ ∈ bandCell (dyadicCorner z p (2 ^ k_hi)) (2 ^ k_hi), ι q₁ = ι q₂ → q₁ = q₂) →
      (∀ q₁ ∈ bandCell (dyadicCorner z p (2 ^ k_hi)) (2 ^ k_hi),
       ∀ q₂ ∈ bandCell (dyadicCorner z p (2 ^ k_hi)) (2 ^ k_hi),
       ∀ v₁ v₂ : V, ι q₁ = some v₁ → ι q₂ = some v₂ →
         F.pair v₁ v₂ ≤ C_F * criticalA (max 1 (supDist q₁ q₂))) →
      (∀ k ≤ k_hi,
        let B_k := bandCell (dyadicCorner z p (2 ^ k)) (2 ^ k)
        let α_k := embeddedUniform ι B_k
        c_F * criticalA (2 ^ k) ≤ F.pairMeasure (fun v => if v = vp then 1 else 0) α_k ∧
        F.pairMeasure (fun v => if v = vp then 1 else 0) α_k ≤ C_F * criticalA (2 ^ k) ∧
        (∀ y ∈ B_k, ∀ vy : V, ι y = some vy →
          F.pairMeasure (fun v => if v = vy then 1 else 0) α_k ≤ C_F * criticalA (2 ^ k)) ∧
        (∀ y ∈ B_k, ∀ y' ∈ B_k, ∀ (v_d : ℕ) (vy vy' : V), supDist y y' ≤ v_d →
          ι y = some vy → ι y' = some vy' →
          |F.pairMeasure (fun v => if v = vy then 1 else 0) α_k -
           F.pairMeasure (fun v => if v = vy' then 1 else 0) α_k| ≤
            C_sh * ((v_d : ℝ) / ((2 ^ k : ℕ) : ℝ) +
              (((2 ^ k : ℕ) : ℝ) / (m : ℝ)) ^ pMinus) * criticalA (2 ^ k)) ∧
        F.pairMeasure α_k α_k - J.pairMeasure α_k α_k ≤
          (((2 ^ k : ℕ) : ℝ) / (m : ℝ)) ^ ((pMinus - 1) / 4) * criticalA (2 ^ k)) →
      ∀ k ≤ k_hi, j₀ ≤ Nat.log 2 m - k →
        let B_k := bandCell (dyadicCorner z p (2 ^ k)) (2 ^ k)
        let α_k := embeddedUniform ι B_k
        (1 / 2 : ℝ) * F.pairMeasure (fun v => if v = vp then 1 else 0) α_k ≤
          J.pairMeasure (fun v => if v = vp then 1 else 0) α_k)
    (hpw_6m : ∀ a ∈ closedCube z (6 * m), ∀ b ∈ closedCube z (6 * m), ∀ va vb : V,
      ι a = some va → ι b = some vb →
      F.pair va vb ≤ C_F * criticalA (max 1 (supDist a b)))
    (hrow_6m : ∀ y ∈ closedCube z (6 * m), ∀ vy : V, ι y = some vy →
      F.pairMeasure (fun v => if v = vy then 1 else 0) (embeddedUniform ι (bandSet z m)) ≤
        C_row * criticalA m)
    (hcell_6m : ∀ (x : Site) (k : ℕ),
      let u : ℕ := 2 ^ k
      let B := bandCell x u
      let α := embeddedUniform ι B
      B ⊆ closedCube z (6 * m) → 2 ^ j_off * u ≤ m →
      (∀ y ∈ B, ∀ vy : V, ι y = some vy →
        c_F * criticalA u ≤ F.pairMeasure (fun v => if v = vy then 1 else 0) α ∧
        F.pairMeasure (fun v => if v = vy then 1 else 0) α ≤ C_F * criticalA u) ∧
      (∀ y ∈ B, ∀ y' ∈ B, ∀ (v_d : ℕ) (vy vy' : V), supDist y y' ≤ v_d →
        ι y = some vy → ι y' = some vy' →
        |F.pairMeasure (fun v => if v = vy then 1 else 0) α -
         F.pairMeasure (fun v => if v = vy' then 1 else 0) α| ≤
          C_sh * ((v_d : ℝ) / (u : ℝ) + ((u : ℝ) / (m : ℝ)) ^ pMinus) * criticalA u)) :
    let ν₀ : ℝ := (pMinus - 1) / 4
    let ζ : ℝ := (3 / 2) * (pMinus - 1)
    let J_off : ℕ := max j_off (j₀ + 1)
    let emb : Site → V := fun q => (ι q).getD v_def
    let S_layer (t : ℕ) : Finset Site := (closedCube z (6 * m)).filter fun q => supDist q z = t
    let D_layer (t : ℕ) : Finset V := (S_layer t).image emb
    let I0 : Finset ℕ := Finset.Icc (3 * m + m / 2) (4 * m + m / 2)
    let K := bandLoss F J ι z m ν₀
    let c_pass : ℝ := (c_F / (2 * (13 : ℝ) ^ 3)) * c_A
    let C_cell : ℝ := max (criticalA 1) (32 * C_F / c_F ^ 2 * c_A⁻¹)
    let C_fail : ℝ := C_cell * c_A⁻¹ * c_A⁻¹ * ((2 : ℝ) ^ ζ / ((2 : ℝ) ^ ζ - 1))
    let C_rec : ℝ := max ((13 * ((2 ^ J_off : ℕ) : ℝ)) ^ 3 * (criticalA 1 / c_A))
      ((C_row / c_pass ^ 2) * ((2 ^ (J_off + 1) : ℕ) : ℝ) ^ (6 - 2 * pMinus) + C_fail)
    (I0.card : ℝ)⁻¹ * ∑ t ∈ I0, recEnergy J (D_layer t) ^ 2 ≤ C_rec * K / criticalA m := by
  classical
  intro ν₀ ζ J_off emb S_layer D_layer I0 K c_pass C_cell C_fail C_rec
  have hζ_pos : 0 < ζ := by dsimp [ζ]; linarith
  have h2ζ_gt1 : 1 < (2 : ℝ) ^ ζ := Real.one_lt_rpow one_lt_two hζ_pos
  have hI0_card : I0.card = m + 1 := by
    dsimp [I0]; rw [Nat.card_Icc]; omega
  have hI0_pos : (0 : ℝ) < (I0.card : ℝ) := by rw [hI0_card]; positivity
  have hK_ge1 : 1 ≤ K := by
    dsimp [K, bandLoss]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun j _ =>
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (Finset.sum_nonneg fun c _ =>
        div_nonneg ?_ (hA_pos m).le))
    unfold FiniteGraph.pairMeasure; rw [sub_nonneg]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (fg_pair_mono hJF a b)
        (mul_nonneg (Finset.sum_nonneg fun _ _ => by unfold uniformWeight; split_ifs <;> positivity)
          (Finset.sum_nonneg fun _ _ => by unfold uniformWeight; split_ifs <;> positivity))
  have hAm_le_A1 : criticalA m ≤ c_A⁻¹ * criticalA 1 := by
    have hrat := (hA_ratio 1 m le_rfl hm1).1
    have hge1 : (1 : ℝ) ≤ (m : ℝ) / ((1 : ℕ) : ℝ) := by simp; exact_mod_cast hm1
    have hca : c_A * criticalA m ≤ criticalA 1 :=
      (le_div_iff₀ (hA_pos m)).mp
        ((le_mul_of_one_le_right hc_A.le (Real.one_le_rpow hge1 (by linarith))).trans hrat)
    calc criticalA m = c_A⁻¹ * (c_A * criticalA m) := by field_simp [hc_A.ne']
      _ ≤ c_A⁻¹ * criticalA 1 := mul_le_mul_of_nonneg_left hca (inv_nonneg.mpr hc_A.le)
  by_cases hm_small : m < 2 ^ J_off
  · -- Small `m < 2^{J_off}`: trivial singleton bound `recEnergy J (D_layer t)^2 ≤ |D_layer t| ≤ (13 m)^3`
    have htriv : ∀ t ∈ I0, recEnergy J (D_layer t) ^ 2 ≤ (13 * ((2 ^ J_off : ℕ) : ℝ)) ^ 3 := by
      intro t _
      have hbi : D_layer t ⊆ (D_layer t).biUnion (fun v => ({v} : Finset V)) := fun v hv =>
        Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_singleton_self v⟩
      have hsub := recEnergy_sq_subadd J (D_layer t) (D_layer t) (fun v => {v}) hbi
      have hcard_D : (D_layer t).card ≤ (13 * 2 ^ J_off) ^ 3 := by
        calc (D_layer t).card
            ≤ (S_layer t).card := Finset.card_image_le
          _ ≤ (closedCube z (6 * m)).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = (2 * (6 * m) + 1) ^ 3 := card_closedCube_eq z (6 * m)
          _ ≤ (13 * 2 ^ J_off) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      calc recEnergy J (D_layer t) ^ 2
          ≤ ∑ v ∈ D_layer t, recEnergy J {v} ^ 2 := hsub
        _ ≤ ∑ _v ∈ D_layer t, (1 : ℝ) :=
            Finset.sum_le_sum fun v _ => by
              have := pow_le_pow_left₀ (recEnergy_nonneg J {v}) (recEnergy_singleton_le J v) 2
              simpa using this
        _ = ((D_layer t).card : ℝ) := by simp
        _ ≤ (13 * ((2 ^ J_off : ℕ) : ℝ)) ^ 3 := by exact_mod_cast hcard_D
    have havg : (I0.card : ℝ)⁻¹ * ∑ t ∈ I0, recEnergy J (D_layer t) ^ 2 ≤
        (13 * ((2 ^ J_off : ℕ) : ℝ)) ^ 3 := by
      calc (I0.card : ℝ)⁻¹ * ∑ t ∈ I0, recEnergy J (D_layer t) ^ 2
          ≤ (I0.card : ℝ)⁻¹ * ∑ _t ∈ I0, (13 * ((2 ^ J_off : ℕ) : ℝ)) ^ 3 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum htriv) (by positivity)
        _ = (13 * ((2 ^ J_off : ℕ) : ℝ)) ^ 3 := by
            rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hI0_pos.ne']
    have h1_le : (1 : ℝ) ≤ (criticalA 1 / c_A) / criticalA m := by
      rw [one_le_div (hA_pos m)]
      simpa [div_eq_mul_inv, mul_comm] using hAm_le_A1
    calc (I0.card : ℝ)⁻¹ * ∑ t ∈ I0, recEnergy J (D_layer t) ^ 2
        ≤ (13 * ((2 ^ J_off : ℕ) : ℝ)) ^ 3 * 1 * 1 := by linarith
      _ ≤ (13 * ((2 ^ J_off : ℕ) : ℝ)) ^ 3 * ((criticalA 1 / c_A) / criticalA m) * K :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1_le (by positivity)) hK_ge1 zero_le_one (by positivity)
      _ = ((13 * ((2 ^ J_off : ℕ) : ℝ)) ^ 3 * (criticalA 1 / c_A)) * K / criticalA m := by ring
      _ ≤ C_rec * K / criticalA m :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) (hA_pos m).le
  · -- Large `m ≥ 2^{J_off}`: choose `k_top = Nat.log 2 (m / 2^{J_off})`
    push Not at hm_small
    let k_top : ℕ := Nat.log 2 (m / 2 ^ J_off)
    have hq_pos : 1 ≤ m / 2 ^ J_off := Nat.div_pos hm_small (Nat.one_le_pow _ 2 (by omega))
    have hk_top_le : 2 ^ J_off * 2 ^ k_top ≤ m := by
      have h1 : 2 ^ k_top ≤ m / 2 ^ J_off := Nat.pow_log_le_self 2 (by omega)
      calc 2 ^ J_off * 2 ^ k_top ≤ 2 ^ J_off * (m / 2 ^ J_off) := Nat.mul_le_mul_left _ h1
        _ ≤ m := Nat.mul_div_le m (2 ^ J_off)
    have hk_top_ge : m < 2 ^ (J_off + 1) * 2 ^ k_top := by
      have h1 : m / 2 ^ J_off < 2 ^ (k_top + 1) := Nat.lt_pow_succ_log_self (by omega) _
      have h2 : m < 2 ^ J_off * (m / 2 ^ J_off + 1) := by
        have := Nat.div_add_mod m (2 ^ J_off)
        have hmod := Nat.mod_lt m (Nat.pow_pos (show 0 < 2 by omega) (n := J_off))
        nlinarith
      have h3 : m / 2 ^ J_off + 1 ≤ 2 ^ (k_top + 1) := h1
      calc m < 2 ^ J_off * (m / 2 ^ J_off + 1) := h2
        _ ≤ 2 ^ J_off * 2 ^ (k_top + 1) := Nat.mul_le_mul_left _ h3
        _ = 2 ^ (J_off + 1) * 2 ^ k_top := by rw [pow_succ, pow_succ]; ring
    have hI0_bd : ∀ t ∈ I0, 3 * m ≤ t ∧ t ≤ 5 * m := fun t ht => by
      have := Finset.mem_Icc.mp ht; omega
    obtain ⟨G_pass, D_fail, hcov, hpass_bd, hfail_sum⟩ :=
      layer_pass_fail_decomposition hpM1 hc_A hc_F hC_F hC_row hjoff2 hA_pos hA_ratio
        F J ι β z m k_top v_def hm1 hHom hJF hk_top_le hpass_row hpw_6m hrow_6m hcell_6m I0 hI0_bd
    -- `J.pairMeasure Vm Vm ≤ C_row * A_m`
    let Vm := embeddedUniform ι (bandSet z m)
    have h6_sub15 : closedCube z (6 * m) ⊆ closedCube z (15 * m) :=
      AppA1Local261GProof.closedCube_mono z (by omega)
    have hemb_eq : ∀ q ∈ closedCube z (15 * m), ι q = some (emb q) := fun q hq => by
      have hsome := hHom.emb_some q hq
      dsimp [emb]; cases h : ι q with
      | none => simp [h] at hsome
      | some v => rfl
    have hVm_en : J.pairMeasure Vm Vm ≤ C_row * criticalA m := by
      have hVm_nn : ∀ w, 0 ≤ Vm w := fun w =>
        Finset.sum_nonneg fun y _ => by unfold uniformWeight; split_ifs <;> positivity
      have hJ_le_F : J.pairMeasure Vm Vm ≤ F.pairMeasure Vm Vm := by
        unfold FiniteGraph.pairMeasure
        exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (fg_pair_mono hJF a b) (mul_nonneg (hVm_nn a) (hVm_nn b))
      have hF_en : F.pairMeasure Vm Vm ≤ C_row * criticalA m := by
        have hB := Finset.sdiff_subset (s := closedCube z (6 * m)) (t := openCube z (2 * m))
        have hrew := pairMeasure_embeddedUniform_self_eq F ι β z (15 * m) hHom (bandSet z m)
          (hB.trans h6_sub15) v_def
        rw [hrew]
        have hband_ne : (bandSet z m).Nonempty := by
          refine ⟨z + fun _ => (2 * m : ℤ), ?_⟩
          unfold bandSet; rw [Finset.mem_sdiff, mem_closedCube_iff_supDist]
          refine ⟨?_, ?_⟩
          · unfold supDist supNorm; refine Finset.sup_le fun i _ => ?_
            change ((z i + (2 * m : ℤ)) - z i).natAbs ≤ 6 * m; omega
          · intro hopen; unfold openCube at hopen; rw [Fintype.mem_piFinset] at hopen
            have h0 := Finset.mem_Ioo.mp (hopen 0)
            change z 0 - (2 * m : ℤ) < z 0 + (2 * m : ℤ) ∧ z 0 + (2 * m : ℤ) < z 0 + (2 * m : ℤ) at h0
            omega
        have hsum_w : ∑ w ∈ bandSet z m, uniformWeight (bandSet z m) w = 1 := by
          unfold uniformWeight
          rw [Finset.sum_congr rfl (fun w hw => if_pos hw), Finset.sum_const, nsmul_eq_mul,
              mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hband_ne.card_pos.ne')]
        calc ∑ w ∈ bandSet z m, uniformWeight (bandSet z m) w *
                F.pairMeasure (fun v => if v = emb w then 1 else 0) Vm
            ≤ ∑ w ∈ bandSet z m, uniformWeight (bandSet z m) w * (C_row * criticalA m) :=
              Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left
                (hrow_6m w (hB hw) (emb w) (hemb_eq w (h6_sub15 (hB hw))))
                (by unfold uniformWeight; split_ifs <;> positivity)
          _ = C_row * criticalA m := by rw [← Finset.sum_mul, hsum_w, one_mul]
      exact hJ_le_F.trans hF_en
    -- Passing part bound for each `t ∈ I0`
    have hcpass_pos : 0 < c_pass := by dsimp [c_pass]; positivity
    have hpass_en : ∀ t ∈ I0, recEnergy J (G_pass t) ^ 2 ≤
        (C_row / c_pass ^ 2) * ((2 ^ (J_off + 1) : ℕ) : ℝ) ^ (6 - 2 * pMinus) / criticalA m := by
      intro t ht
      have hc_lo_pos : 0 < c_pass * (((2 ^ k_top : ℕ) : ℝ) / (m : ℝ)) ^ (3 - pMinus) * criticalA m := by
        have := hA_pos m; positivity
      have hrec := recEnergy_sq_of_row_lower J (G_pass t) Vm hc_lo_pos
        (mul_nonneg hC_row.le (hA_pos m).le) (fun v hv => (hpass_bd t ht v hv).1) hVm_en
      have hratio_le : ((m : ℝ) / ((2 ^ k_top : ℕ) : ℝ)) ≤ ((2 ^ (J_off + 1) : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        exact_mod_cast hk_top_ge.le
      have hinv_pow : (((((2 ^ k_top : ℕ) : ℝ) / (m : ℝ)) ^ (3 - pMinus)) ^ 2)⁻¹ =
          ((m : ℝ) / ((2 ^ k_top : ℕ) : ℝ)) ^ (6 - 2 * pMinus) := by
        have hum_pos : 0 < ((2 ^ k_top : ℕ) : ℝ) / (m : ℝ) := by positivity
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hum_pos.le,
            ← Real.inv_rpow hum_pos.le, inv_div]
        congr 1; push_cast; ring
      have hpow_le : ((m : ℝ) / ((2 ^ k_top : ℕ) : ℝ)) ^ (6 - 2 * pMinus) ≤
          ((2 ^ (J_off + 1) : ℕ) : ℝ) ^ (6 - 2 * pMinus) := by
        have h6_pos : 0 ≤ 6 - 2 * pMinus := by linarith
        exact Real.rpow_le_rpow (by positivity) hratio_le h6_pos
      have hAm_ne : criticalA m ≠ 0 := (hA_pos m).ne'
      calc recEnergy J (G_pass t) ^ 2
          ≤ C_row * criticalA m /
              (c_pass * (((2 ^ k_top : ℕ) : ℝ) / (m : ℝ)) ^ (3 - pMinus) * criticalA m) ^ 2 := hrec
        _ = (C_row / c_pass ^ 2) * (((((2 ^ k_top : ℕ) : ℝ) / (m : ℝ)) ^ (3 - pMinus)) ^ 2)⁻¹ /
              criticalA m := by
            have hne : ((((2 ^ k_top : ℕ) : ℝ) / (m : ℝ)) ^ (3 - pMinus)) ^ 2 ≠ 0 := by positivity
            field_simp [hcpass_pos.ne', hAm_ne, hne]
        _ = (C_row / c_pass ^ 2) * ((m : ℝ) / ((2 ^ k_top : ℕ) : ℝ)) ^ (6 - 2 * pMinus) /
              criticalA m := by rw [hinv_pow]
        _ ≤ (C_row / c_pass ^ 2) * ((2 ^ (J_off + 1) : ℕ) : ℝ) ^ (6 - 2 * pMinus) /
              criticalA m :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (hA_pos m).le
    -- Combine `G_pass t` and `D_fail t` via `recEnergy_sq_subadd`
    have hsplit_t : ∀ t ∈ I0, recEnergy J (D_layer t) ^ 2 ≤
        recEnergy J (G_pass t) ^ 2 + recEnergy J (D_fail t) ^ 2 := by
      intro t ht
      have hsub : D_layer t ⊆ ({true, false} : Finset Bool).biUnion
          (fun b => if b then G_pass t else D_fail t) := by
        intro v hv
        rcases Finset.mem_union.mp ((hcov t ht).1 hv) with h1 | h2
        · exact Finset.mem_biUnion.mpr ⟨true, by simp, h1⟩
        · exact Finset.mem_biUnion.mpr ⟨false, by simp, h2⟩
      have hsubadd := recEnergy_sq_subadd J (D_layer t) ({true, false} : Finset Bool)
        (fun b => if b then G_pass t else D_fail t) hsub
      rw [Finset.sum_pair (by decide)] at hsubadd
      simpa using hsubadd
    have hfail_le1 : (((2 ^ k_top : ℕ) : ℝ) / (m : ℝ)) ^ ζ ≤ 1 := by
      have h1 : ((2 ^ k_top : ℕ) : ℝ) / (m : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr hm1)]
        have : 2 ^ k_top ≤ m := by
          have : 1 ≤ 2 ^ J_off := Nat.one_le_pow _ 2 (by omega)
          nlinarith
        exact_mod_cast this
      exact Real.rpow_le_one (by positivity) h1 hζ_pos.le
    have hm_over_I0 : (I0.card : ℝ)⁻¹ * (m : ℝ) ≤ 1 := by
      rw [inv_mul_le_iff₀ hI0_pos, mul_one, hI0_card]
      exact_mod_cast (by omega : m ≤ m + 1)
    have hCfail_nn : 0 ≤ C_fail := by
      have : 0 ≤ C_cell := (lt_of_lt_of_le (hA_pos 1) (le_max_left _ _)).le
      dsimp [C_fail]; positivity
    have hfail_avg : (I0.card : ℝ)⁻¹ * ∑ t ∈ I0, recEnergy J (D_fail t) ^ 2 ≤
        C_fail * K / criticalA m := by
      have hAm_nn : 0 ≤ criticalA m := (hA_pos m).le
      have hK_nn : 0 ≤ K := by linarith
      calc (I0.card : ℝ)⁻¹ * ∑ t ∈ I0, recEnergy J (D_fail t) ^ 2
          ≤ (I0.card : ℝ)⁻¹ * (C_fail * (m : ℝ) * (K / criticalA m) *
              (((2 ^ k_top : ℕ) : ℝ) / (m : ℝ)) ^ ζ) :=
            mul_le_mul_of_nonneg_left hfail_sum (by positivity)
        _ ≤ (I0.card : ℝ)⁻¹ * (C_fail * (m : ℝ) * (K / criticalA m) * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfail_le1 (by positivity)) (by positivity)
        _ = ((I0.card : ℝ)⁻¹ * (m : ℝ)) * (C_fail * K / criticalA m) := by ring
        _ ≤ 1 * (C_fail * K / criticalA m) :=
            mul_le_mul_of_nonneg_right hm_over_I0 (by positivity)
        _ = C_fail * K / criticalA m := one_mul _
    have hpass_avg : (I0.card : ℝ)⁻¹ * ∑ t ∈ I0, recEnergy J (G_pass t) ^ 2 ≤
        (C_row / c_pass ^ 2) * ((2 ^ (J_off + 1) : ℕ) : ℝ) ^ (6 - 2 * pMinus) * K / criticalA m := by
      have hAm_nn : 0 ≤ criticalA m := (hA_pos m).le
      calc (I0.card : ℝ)⁻¹ * ∑ t ∈ I0, recEnergy J (G_pass t) ^ 2
          ≤ (I0.card : ℝ)⁻¹ * ∑ _t ∈ I0,
              ((C_row / c_pass ^ 2) * ((2 ^ (J_off + 1) : ℕ) : ℝ) ^ (6 - 2 * pMinus) / criticalA m) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpass_en) (by positivity)
        _ = ((C_row / c_pass ^ 2) * ((2 ^ (J_off + 1) : ℕ) : ℝ) ^ (6 - 2 * pMinus) / criticalA m) * 1 := by
            rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hI0_pos.ne', mul_one]
        _ ≤ ((C_row / c_pass ^ 2) * ((2 ^ (J_off + 1) : ℕ) : ℝ) ^ (6 - 2 * pMinus) / criticalA m) * K :=
            mul_le_mul_of_nonneg_left hK_ge1 (by positivity)
        _ = _ := by ring
    calc (I0.card : ℝ)⁻¹ * ∑ t ∈ I0, recEnergy J (D_layer t) ^ 2
        ≤ (I0.card : ℝ)⁻¹ * ∑ t ∈ I0, (recEnergy J (G_pass t) ^ 2 + recEnergy J (D_fail t) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsplit_t) (by positivity)
      _ = (I0.card : ℝ)⁻¹ * ∑ t ∈ I0, recEnergy J (G_pass t) ^ 2 +
          (I0.card : ℝ)⁻¹ * ∑ t ∈ I0, recEnergy J (D_fail t) ^ 2 := by
          rw [Finset.sum_add_distrib, mul_add]
      _ ≤ (C_row / c_pass ^ 2) * ((2 ^ (J_off + 1) : ℕ) : ℝ) ^ (6 - 2 * pMinus) * K / criticalA m +
          C_fail * K / criticalA m := add_le_add hpass_avg hfail_avg
      _ = ((C_row / c_pass ^ 2) * ((2 ^ (J_off + 1) : ℕ) : ℝ) ^ (6 - 2 * pMinus) + C_fail) *
            K / criticalA m := by ring
      _ ≤ C_rec * K / criticalA m :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)) (hA_pos m).le

/-! ### 4. Geometric Interval Recursion for `posPred` & Main Theorems (`15 * m` and `20 * m`) -/

set_option maxHeartbeats 1200000 in
/-- **Geometric interval recursion for `posPred` on `I₀`:**
for any vertex `i : V` and geometric family `(I, I_far)` separating `i` from `D_t` (`t ∈ I_j`)
across `I_far (j + 1)`, we have
`(1 / |I₀|) ∑_{t ∈ I₀} posPred J D_t i ^ 2 ≤ C_pred * K ^ P_pred * h_i ^ 2 / criticalA m`! -/
private theorem band_posPred_I0_bound {V : Type} [Fintype V] [DecidableEq V]
    (hPosPred : HuangPositivePrediction) (hVisit : HuangVisitMoments)
    {pMinus pPlus c_A C_A c_F C_F C_sh C_row C_loc : ℝ} {j_off j₀ : ℕ}
    (hpM1 : 1 < pMinus) (hpM_lt : pMinus < 3 / 2) (hpP1 : pMinus < pPlus) (hpP2 : pPlus < 3 / 2)
    (hc_A : 0 < c_A) (hC_A : 0 < C_A) (hc_F : 0 < c_F) (hC_F : 0 < C_F)
    (hC_row : 0 < C_row) (hC_loc : 0 < C_loc) (hjoff2 : 2 ≤ j_off)
    (hA_pos : ∀ r, 0 < criticalA r)
    (hA_ratio : ∀ r r' : ℕ, 1 ≤ r → r ≤ r' →
      c_A * ((r' : ℝ) / (r : ℝ)) ^ pMinus ≤ criticalA r / criticalA r' ∧
      criticalA r / criticalA r' ≤ C_A * ((r' : ℝ) / (r : ℝ)) ^ pPlus)
    (F J : FiniteGraph V) (ι : Site → Option V) (β : ℝ) (z : Site) (m : ℕ)
    (v_def i : V) (hm1 : 1 ≤ m) (hHom : IsHomogeneousInCube F ι β z (15 * m))
    (hJF : J.IsSubgraph F)
    (hloc_i : ∀ (q : Site) (d : ℕ), 1 ≤ d → d ≤ m →
      boxMean β (closedCube q d) (boundaryField β (closedCube q d) (fun _ => 1)) q ≤
        C_loc * √(criticalA d))
    (hpass_row : ∀ (p : Site) (k_hi : ℕ) (vp : V),
      ι p = some vp → (∀ k ≤ k_hi, 2 ^ k ≤ m) →
      (∀ q ∈ bandCell (dyadicCorner z p (2 ^ k_hi)) (2 ^ k_hi), (ι q).isSome) →
      (∀ q₁ ∈ bandCell (dyadicCorner z p (2 ^ k_hi)) (2 ^ k_hi),
       ∀ q₂ ∈ bandCell (dyadicCorner z p (2 ^ k_hi)) (2 ^ k_hi), ι q₁ = ι q₂ → q₁ = q₂) →
      (∀ q₁ ∈ bandCell (dyadicCorner z p (2 ^ k_hi)) (2 ^ k_hi),
       ∀ q₂ ∈ bandCell (dyadicCorner z p (2 ^ k_hi)) (2 ^ k_hi),
       ∀ v₁ v₂ : V, ι q₁ = some v₁ → ι q₂ = some v₂ →
         F.pair v₁ v₂ ≤ C_F * criticalA (max 1 (supDist q₁ q₂))) →
      (∀ k ≤ k_hi,
        let B_k := bandCell (dyadicCorner z p (2 ^ k)) (2 ^ k)
        let α_k := embeddedUniform ι B_k
        c_F * criticalA (2 ^ k) ≤ F.pairMeasure (fun v => if v = vp then 1 else 0) α_k ∧
        F.pairMeasure (fun v => if v = vp then 1 else 0) α_k ≤ C_F * criticalA (2 ^ k) ∧
        (∀ y ∈ B_k, ∀ vy : V, ι y = some vy →
          F.pairMeasure (fun v => if v = vy then 1 else 0) α_k ≤ C_F * criticalA (2 ^ k)) ∧
        (∀ y ∈ B_k, ∀ y' ∈ B_k, ∀ (v_d : ℕ) (vy vy' : V), supDist y y' ≤ v_d →
          ι y = some vy → ι y' = some vy' →
          |F.pairMeasure (fun v => if v = vy then 1 else 0) α_k -
           F.pairMeasure (fun v => if v = vy' then 1 else 0) α_k| ≤
            C_sh * ((v_d : ℝ) / ((2 ^ k : ℕ) : ℝ) +
              (((2 ^ k : ℕ) : ℝ) / (m : ℝ)) ^ pMinus) * criticalA (2 ^ k)) ∧
        F.pairMeasure α_k α_k - J.pairMeasure α_k α_k ≤
          (((2 ^ k : ℕ) : ℝ) / (m : ℝ)) ^ ((pMinus - 1) / 4) * criticalA (2 ^ k)) →
      ∀ k ≤ k_hi, j₀ ≤ Nat.log 2 m - k →
        let B_k := bandCell (dyadicCorner z p (2 ^ k)) (2 ^ k)
        let α_k := embeddedUniform ι B_k
        (1 / 2 : ℝ) * F.pairMeasure (fun v => if v = vp then 1 else 0) α_k ≤
          J.pairMeasure (fun v => if v = vp then 1 else 0) α_k)
    (hpw_6m : ∀ a ∈ closedCube z (6 * m), ∀ b ∈ closedCube z (6 * m), ∀ va vb : V,
      ι a = some va → ι b = some vb →
      F.pair va vb ≤ C_F * criticalA (max 1 (supDist a b)))
    (hrow_6m : ∀ y ∈ closedCube z (6 * m), ∀ vy : V, ι y = some vy →
      F.pairMeasure (fun v => if v = vy then 1 else 0) (embeddedUniform ι (bandSet z m)) ≤
        C_row * criticalA m)
    (hcell_6m : ∀ (x : Site) (k : ℕ),
      let u : ℕ := 2 ^ k
      let B := bandCell x u
      let α := embeddedUniform ι B
      B ⊆ closedCube z (6 * m) → 2 ^ j_off * u ≤ m →
      (∀ y ∈ B, ∀ vy : V, ι y = some vy →
        c_F * criticalA u ≤ F.pairMeasure (fun v => if v = vy then 1 else 0) α ∧
        F.pairMeasure (fun v => if v = vy then 1 else 0) α ≤ C_F * criticalA u) ∧
      (∀ y ∈ B, ∀ y' ∈ B, ∀ (v_d : ℕ) (vy vy' : V), supDist y y' ≤ v_d →
        ι y = some vy → ι y' = some vy' →
        |F.pairMeasure (fun v => if v = vy then 1 else 0) α -
         F.pairMeasure (fun v => if v = vy' then 1 else 0) α| ≤
          C_sh * ((v_d : ℝ) / (u : ℝ) + ((u : ℝ) / (m : ℝ)) ^ pMinus) * criticalA u))
    (I_seq I_far : ℕ → Finset ℕ)
    (hI0_eq : I_seq 0 = Finset.Icc (3 * m + m / 2) (4 * m + m / 2))
    (hI_in : ∀ j, ∀ t ∈ I_seq j, 3 * m ≤ t ∧ t ≤ 5 * m)
    (hI_active : ∀ j, 16 * 2 ^ (j + 1) ≤ m →
      (m : ℝ) / (2 : ℝ) ^ (j + 2) ≤ ((I_seq j).card : ℝ) ∧
      I_far (j + 1) ⊆ I_seq (j + 1) ∧
      (I_far (j + 1)).Nonempty ∧
      ((I_seq (j + 1)).card : ℝ) ≤ 16 * ((I_far (j + 1)).card : ℝ) ∧
      (∀ t ∈ I_seq j, ∀ s ∈ I_far (j + 1),
        let gap : ℕ := if t ≥ s then t - s else s - t
        m / 2 ^ (j + 3) + 1 ≤ gap ∧ gap ≤ 2 * m) ∧
      (∀ t ∈ I_seq j, ∀ s ∈ I_far (j + 1), ∀ q ∈ (closedCube z (6 * m)).filter (fun q => supDist q z = t),
        (J.deleteVertices (((closedCube z (6 * m)).filter (fun w => supDist w z = s)).image
          (fun w => (ι w).getD v_def))).pair i ((ι q).getD v_def) = 0)) :
    let ν₀ : ℝ := (pMinus - 1) / 4
    let ζ : ℝ := (3 / 2) * (pMinus - 1)
    let J_off : ℕ := max j_off (j₀ + 1)
    let emb : Site → V := fun q => (ι q).getD v_def
    let S_layer (t : ℕ) : Finset Site := (closedCube z (6 * m)).filter fun q => supDist q z = t
    let D_layer (t : ℕ) : Finset V := (S_layer t).image emb
    let Vm := embeddedUniform ι (bandSet z m)
    let K := bandLoss F J ι z m ν₀
    let c_pass : ℝ := (c_F / (2 * (13 : ℝ) ^ 3)) * c_A
    let C_cell : ℝ := max (criticalA 1) (32 * C_F / c_F ^ 2 * c_A⁻¹)
    let C_fail : ℝ := C_cell * c_A⁻¹ * c_A⁻¹ * ((2 : ℝ) ^ ζ / ((2 : ℝ) ^ ζ - 1))
    let C_buf : ℝ := 64 * C_loc ^ 2 * C_A * (2 : ℝ) ^ (4 * pPlus)
    let C_F1 : ℝ := 4 * C_buf * C_fail
    let E_0 : ℝ := pPlus + (1 + pPlus) * (12 - 4 * pMinus) / ζ
    let lam_exp : ℝ := max (E_0 + 1) (max 9 (9 * (1 + pPlus) / ζ))
    let lam : ℝ := (2 : ℝ) ^ (-lam_exp)
    let C_pass_p : ℝ := 2 * C_row / c_pass ^ 2
    let C_u_base : ℝ := max ((2 : ℝ) ^ (J_off + 2)) (2 * (2 * C_F1 / lam) ^ (1 / ζ))
    let C_step : ℝ := (C_pass_p ^ 2 * C_buf / (2 * lam)) * C_u_base ^ (12 - 4 * pMinus)
    let C_stop : ℝ := (13 : ℝ) ^ 9 * (criticalA 1 / c_A) *
      max ((32 : ℝ) ^ 9) (max (((2 : ℝ) ^ (J_off + 1)) ^ 9) ((2 * C_F1 / lam) ^ (9 / ζ)))
    let P_pred : ℝ := max 1 (max ((12 - 4 * pMinus) / ζ) (9 / ζ))
    let C_pred : ℝ := C_stop + 2 * C_step
    ((I_seq 0).card : ℝ)⁻¹ * ∑ t ∈ I_seq 0, posPred J (D_layer t) i ^ 2 ≤
      C_pred * K ^ P_pred * J.pairMeasure (fun w => if w = i then 1 else 0) Vm ^ 2 / criticalA m := by
  classical
  intro ν₀ ζ J_off emb S_layer D_layer Vm K c_pass C_cell C_fail C_buf C_F1
    E_0 lam_exp lam C_pass_p C_u_base C_step C_stop P_pred C_pred
  have hζ_pos : 0 < ζ := by dsimp [ζ]; linarith
  have h2ζ_gt1 : 1 < (2 : ℝ) ^ ζ := Real.one_lt_rpow one_lt_two hζ_pos
  have hcpass_pos : 0 < c_pass := by dsimp [c_pass]; positivity
  have hCcell_pos : 0 < C_cell := lt_of_lt_of_le (hA_pos 1) (le_max_left _ _)
  have hCfail_pos : 0 < C_fail := by dsimp [C_fail]; positivity
  have hCbuf_pos : 0 < C_buf := by dsimp [C_buf]; positivity
  have hCF1_pos : 0 < C_F1 := by dsimp [C_F1]; positivity
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos zero_lt_two _
  have hCubase_pos : 0 < C_u_base := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hCstep_pos : 0 < C_step := by dsimp [C_step]; positivity
  have hCstop_pos : 0 < C_stop := by
    have hA1 := hA_pos 1
    dsimp [C_stop]; positivity
  have h12_pos : 0 < 12 - 4 * pMinus := by linarith
  have hK_ge1 : 1 ≤ K := by
    dsimp [K, bandLoss]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun j _ =>
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (Finset.sum_nonneg fun c _ =>
        div_nonneg ?_ (hA_pos m).le))
    unfold FiniteGraph.pairMeasure; rw [sub_nonneg]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (fg_pair_mono hJF a b)
        (mul_nonneg (Finset.sum_nonneg fun _ _ => by unfold uniformWeight; split_ifs <;> positivity)
          (Finset.sum_nonneg fun _ _ => by unfold uniformWeight; split_ifs <;> positivity))
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge1
  have h6_sub15 : closedCube z (6 * m) ⊆ closedCube z (15 * m) :=
    AppA1Local261GProof.closedCube_mono z (by omega)
  have hemb_eq : ∀ q ∈ closedCube z (15 * m), ι q = some (emb q) := fun q hq => by
    have hsome := hHom.emb_some q hq
    dsimp [emb]; cases h : ι q with
    | none => simp [h] at hsome
    | some v => rfl
  let h_i : ℝ := J.pairMeasure (fun w => if w = i then 1 else 0) Vm
  have hhi_nn : 0 ≤ h_i := by
    dsimp [h_i, FiniteGraph.pairMeasure]
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (by split_ifs <;> norm_num)
        (Finset.sum_nonneg fun _ _ => by unfold uniformWeight; split_ifs <;> positivity))
        (fg_pair_nonneg J a b)
  let P (j : ℕ) : ℝ :=
    if (I_seq j).Nonempty then ((I_seq j).card : ℝ)⁻¹ * ∑ t ∈ I_seq j, posPred J (D_layer t) i ^ 2
    else 0
  have hP_nn : ∀ j, 0 ≤ P j := fun j => by
    dsimp [P]; split_ifs
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · exact le_rfl
  have hI0_ne : (I_seq 0).Nonempty := by
    rw [hI0_eq]; exact ⟨3 * m + m / 2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hP0_eq : P 0 = ((I_seq 0).card : ℝ)⁻¹ * ∑ t ∈ I_seq 0, posPred J (D_layer t) i ^ 2 := by
    dsimp [P]; rw [if_pos hI0_ne]
  -- Define target real scale `r_tgt j` and active condition
  let r_tgt (j : ℕ) : ℝ :=
    (m : ℝ) * min ((2 : ℝ) ^ (-(J_off + 1 : ℤ)))
      ((lam / (2 * C_F1 * K * (2 : ℝ) ^ ((1 + pPlus) * (j : ℝ)))) ^ (1 / ζ))
  let active (j : ℕ) : Prop := 16 * 2 ^ (j + 1) ≤ m ∧ 1 ≤ r_tgt j
  -- Find first non-active `J` (exists since `16 * 2^(m + 1) > m`)
  have hex_stop : ∃ j : ℕ, ¬ active j := by
    refine ⟨m, fun h => ?_⟩
    have hpow : m < 2 ^ (m + 1) := Nat.lt_pow_self (by omega : 1 < 2) |>.trans
      (Nat.pow_lt_pow_right (by omega) (by omega : m < m + 1))
    omega
  let J_stop : ℕ := Nat.find hex_stop
  have hJ_not_act : ¬ active J_stop := Nat.find_spec hex_stop
  have hJ_lt_act : ∀ j < J_stop, active j := fun j hj => by
    have := Nat.find_min hex_stop hj; push Not at this; exact this
  -- 1. One-step inequality for every `j < J_stop`:
  --    `P j ≤ lam * P (j + 1) + (C_step * K^{P_pred} * h_i^2 / A_m) * (2^{E_0})^j`
  have hstep : ∀ j < J_stop,
      P j ≤ lam * P (j + 1) +
        (C_step * K ^ P_pred * h_i ^ 2 / criticalA m) * ((2 : ℝ) ^ E_0) ^ j := by
    intro j hj
    obtain ⟨hm_ge_j, hr_ge1⟩ := hJ_lt_act j hj
    obtain ⟨hIj_card, hfar_sub, hfar_ne, hfar_ratio, hgap_bd, hsep_j⟩ := hI_active j hm_ge_j
    have hIj_ne : (I_seq j).Nonempty := by
      have hpos : (0 : ℝ) < ((I_seq j).card : ℝ) := lt_of_lt_of_le (by positivity) hIj_card
      exact Finset.card_pos.mp (by exact_mod_cast hpos)
    have hIj1_ne : (I_seq (j + 1)).Nonempty := hfar_ne.mono hfar_sub
    have hPj_eq : P j = ((I_seq j).card : ℝ)⁻¹ * ∑ t ∈ I_seq j, posPred J (D_layer t) i ^ 2 := by
      dsimp [P]; rw [if_pos hIj_ne]
    have hPj1_eq : P (j + 1) =
        ((I_seq (j + 1)).card : ℝ)⁻¹ * ∑ s ∈ I_seq (j + 1), posPred J (D_layer s) i ^ 2 := by
      dsimp [P]; rw [if_pos hIj1_ne]
    -- Buffer bound: for all `t ∈ I_seq j` and `v ∈ D_layer t`,
    -- `J.pair i v ≤ q_max := √(C_buf * 2^{pPlus * j} * A_m * P (j + 1))`
    let q_max : ℝ := √(C_buf * (2 : ℝ) ^ (pPlus * (j : ℝ)) * criticalA m * P (j + 1))
    have hq_nn : 0 ≤ q_max := Real.sqrt_nonneg _
    have hq_sq : q_max ^ 2 = C_buf * (2 : ℝ) ^ (pPlus * (j : ℝ)) * criticalA m * P (j + 1) :=
      Real.sq_sqrt (mul_nonneg (mul_nonneg (mul_nonneg hCbuf_pos.le (by positivity)) (hA_pos m).le) (hP_nn _))
    have hbuf : ∀ t ∈ I_seq j, ∀ v ∈ D_layer t, J.pair i v ≤ q_max := by
      intro t ht v hv
      obtain ⟨q, hq_layer, rfl⟩ := Finset.mem_image.mp hv
      have hq_in6 : q ∈ closedCube z (6 * m) := (Finset.mem_filter.mp hq_layer).1
      have hqt : supDist q z = t := (Finset.mem_filter.mp hq_layer).2
      have hpt_s : ∀ s ∈ I_far (j + 1),
          J.pair i (emb q) ^ 2 ≤
            4 * C_loc ^ 2 * C_A * (2 : ℝ) ^ (4 * pPlus) * (2 : ℝ) ^ (pPlus * (j : ℝ)) *
              criticalA m * posPred J (D_layer s) i ^ 2 := by
        intro s hs
        have hdel0 : (J.deleteVertices (D_layer s)).pair i (emb q) = 0 :=
          hsep_j t ht s hs q hq_layer
        have hpp := hPosPred J (D_layer s) i (emb q)
        rw [hdel0, sub_zero] at hpp
        -- Local box `closedCube q d` with `d = min m (gap - 1)` is disjoint from `S_layer s`
        let gap : ℕ := if t ≥ s then t - s else s - t
        have hgap := hgap_bd t ht s hs
        let d : ℕ := min m (gap - 1)
        have hd1 : 1 ≤ d := by
          have h4m : 4 * 2 ^ (j + 3) ≤ m := by rw [pow_succ, pow_succ] at *; omega
          have hdiv1 : 1 ≤ m / 2 ^ (j + 3) :=
            Nat.div_pos (by omega) (Nat.one_le_pow _ 2 (by omega))
          have hg1 : m / 2 ^ (j + 3) + 1 ≤ gap := hgap.1
          dsimp [d]; omega
        have hd_le_m : d ≤ m := min_le_left _ _
        have hQd_sub : closedCube q d ⊆ closedCube z (15 * m - 1) := by
          intro w hw
          have h1 := (mem_closedCube_iff_supDist q w d).mp hw
          have h2 := (mem_closedCube_iff_supDist z q (6 * m)).mp hq_in6
          have htri := supDist_triangle_bc w q z
          exact (mem_closedCube_iff_supDist z w (15 * m - 1)).mpr (by omega)
        have hQd_disj : ∀ w ∈ closedCube q d, ∀ vw : V, ι w = some vw → vw ∉ D_layer s := by
          intro w hw vw hιw hmem
          obtain ⟨w', hw'_l, hww'⟩ := Finset.mem_image.mp hmem
          have hw'_in6 : w' ∈ closedCube z (6 * m) := (Finset.mem_filter.mp hw'_l).1
          have hw'_s : supDist w' z = s := (Finset.mem_filter.mp hw'_l).2
          have hw_15 : w ∈ closedCube z (15 * m) :=
            AppA1Local261GProof.closedCube_mono z (by omega) (hQd_sub hw)
          have hιw' : ι w' = some vw := (hemb_eq w' (h6_sub15 hw'_in6)).trans (congrArg some hww')
          have heq : w = w' := hHom.emb_inj w hw_15 w' (h6_sub15 hw'_in6) (hιw.trans hιw'.symm)
          subst heq
          have h1 := (mem_closedCube_iff_supDist q w d).mp hw
          have htri1 := supDist_triangle_bc w q z
          have htri2 := supDist_triangle_bc q w z
          rw [supDist_symm_bc q w] at htri2
          have hd_le_gap : d ≤ gap - 1 := min_le_right _ _
          have hgap_pos : 1 ≤ gap := by have := hgap.1; omega
          have hle_gap1 : supDist w q ≤ gap - 1 := h1.trans hd_le_gap
          have hle_gap2 : supDist q w ≤ gap - 1 := by rw [supDist_symm_bc]; exact hle_gap1
          have htri2' : supDist q z ≤ supDist q w + supDist w z := supDist_triangle_bc q w z
          dsimp [gap] at hle_gap1 hle_gap2 hgap_pos
          split_ifs at hle_gap1 hle_gap2 hgap_pos <;> omega
        have hq_not_Ds : emb q ∉ D_layer s :=
          hQd_disj q ((mem_closedCube_iff_supDist q q d).mpr (by simp [supDist, supNorm]))
            (emb q) (hemb_eq q (h6_sub15 hq_in6))
        have hpred_v : posPred J (D_layer s) (emb q) ≤
            J.condMeanOnConst (D_layer s) true (fun σ => spin (σ (emb q))) :=
          posPred_le_condMeanOnConst J (D_layer s) (emb q) hq_not_Ds
        have hcm_le : J.condMeanOnConst (D_layer s) true (fun σ => spin (σ (emb q))) ≤
            C_loc * √(criticalA d) :=
          (fg_condMeanOnConst_le_boxMean_plus F J ι β z (15 * m) (by omega) hHom hJF
            (closedCube q d) hQd_sub q
            ((mem_closedCube_iff_supDist q q d).mpr (by simp [supDist, supNorm]))
            (emb q) (hemb_eq q (h6_sub15 hq_in6)) (D_layer s) hQd_disj).trans
            (hloc_i q d hd1 hd_le_m)
        -- Bound `criticalA d ≤ C_A * 2^{4 pPlus} * 2^{pPlus * j} * criticalA m`
        have hd_ge : (m : ℝ) / (2 : ℝ) ^ (j + 4) ≤ (d : ℝ) := by
          have hm_div : m / 2 ^ (j + 3) ≤ d := by
            have hg1 := hgap.1
            have hle_m : m / 2 ^ (j + 3) ≤ m := Nat.div_le_self _ _
            dsimp [d]; omega
          have h2q : m ≤ 2 * (2 ^ (j + 3) * (m / 2 ^ (j + 3))) := by
            have hq1 : 1 ≤ m / 2 ^ (j + 3) := by
              have : 4 * 2 ^ (j + 3) ≤ m := by rw [pow_succ, pow_succ] at *; omega
              exact Nat.div_pos (by omega) (Nat.one_le_pow _ 2 (by omega))
            have hrem := Nat.div_add_mod m (2 ^ (j + 3))
            have hmlt := Nat.mod_lt m (Nat.pow_pos (show 0 < 2 by omega) (n := j + 3))
            nlinarith
          have hcast : (m : ℝ) ≤ (2 : ℝ) ^ (j + 4) * (d : ℝ) := by
            have : m ≤ 2 ^ (j + 4) * d := by
              calc m ≤ 2 * (2 ^ (j + 3) * (m / 2 ^ (j + 3))) := h2q
                _ = 2 ^ (j + 4) * (m / 2 ^ (j + 3)) := by rw [pow_succ]; ring
                _ ≤ 2 ^ (j + 4) * d := Nat.mul_le_mul_left _ hm_div
            exact_mod_cast this
          exact (div_le_iff₀' (by positivity)).mpr hcast
        have hAd_le : criticalA d ≤
            C_A * (2 : ℝ) ^ (4 * pPlus) * (2 : ℝ) ^ (pPlus * (j : ℝ)) * criticalA m := by
          have hrat := (div_le_iff₀ (hA_pos m)).mp (hA_ratio d m hd1 hd_le_m).2
          have hmd : (m : ℝ) / (d : ℝ) ≤ (2 : ℝ) ^ (j + 4) := by
            rw [div_le_iff₀ (Nat.cast_pos.mpr hd1)]
            have := (div_le_iff₀' (by positivity : (0 : ℝ) < (2 : ℝ) ^ (j + 4))).mp hd_ge
            linarith
          have hpow : ((m : ℝ) / (d : ℝ)) ^ pPlus ≤
              (2 : ℝ) ^ (4 * pPlus) * (2 : ℝ) ^ (pPlus * (j : ℝ)) := by
            calc ((m : ℝ) / (d : ℝ)) ^ pPlus
                ≤ ((2 : ℝ) ^ (j + 4)) ^ pPlus := Real.rpow_le_rpow (by positivity) hmd (by linarith)
              _ = (2 : ℝ) ^ (((j + 4 : ℕ) : ℝ) * pPlus) := by
                  rw [← Real.rpow_natCast (2 : ℝ) (j + 4), ← Real.rpow_mul zero_le_two]
              _ = (2 : ℝ) ^ (4 * pPlus) * (2 : ℝ) ^ (pPlus * (j : ℝ)) := by
                  rw [← Real.rpow_add zero_lt_two]; congr 1; push_cast; ring
          have hmul_ca := mul_le_mul_of_nonneg_left hpow hC_A.le
          rw [← mul_assoc] at hmul_ca
          exact hrat.trans (mul_le_mul_of_nonneg_right hmul_ca (hA_pos m).le)
        have hpair_le : J.pair i (emb q) ≤ 2 * (C_loc * √(criticalA d)) * posPred J (D_layer s) i := by
          have h1 := hpred_v.trans hcm_le
          have h2 : 2 * posPred J (D_layer s) i * posPred J (D_layer s) (emb q) ≤
              2 * posPred J (D_layer s) i * (C_loc * √(criticalA d)) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two (posPred_nonneg _ _ _))
          linarith
        have hsq := pow_le_pow_left₀ (fg_pair_nonneg J i (emb q)) hpair_le 2
        calc J.pair i (emb q) ^ 2
            ≤ (2 * (C_loc * √(criticalA d)) * posPred J (D_layer s) i) ^ 2 := hsq
          _ = 4 * C_loc ^ 2 * criticalA d * posPred J (D_layer s) i ^ 2 := by
              rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (hA_pos d).le]; ring
          _ ≤ 4 * C_loc ^ 2 * (C_A * (2 : ℝ) ^ (4 * pPlus) * (2 : ℝ) ^ (pPlus * (j : ℝ)) *
                criticalA m) * posPred J (D_layer s) i ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hAd_le (by positivity)) (sq_nonneg _)
          _ = _ := by ring
      -- Average over `s ∈ I_far (j + 1)`
      have hfar_pos : (0 : ℝ) < ((I_far (j + 1)).card : ℝ) :=
        Nat.cast_pos.mpr hfar_ne.card_pos
      have hIj1_pos : (0 : ℝ) < ((I_seq (j + 1)).card : ℝ) :=
        Nat.cast_pos.mpr hIj1_ne.card_pos
      have hsum_far : ∑ s ∈ I_far (j + 1), posPred J (D_layer s) i ^ 2 ≤
          16 * ((I_far (j + 1)).card : ℝ) * P (j + 1) := by
        rw [hPj1_eq]
        have hsub_s : ∑ s ∈ I_far (j + 1), posPred J (D_layer s) i ^ 2 ≤
            ∑ s ∈ I_seq (j + 1), posPred J (D_layer s) i ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hfar_sub fun _ _ _ => sq_nonneg _
        have h1 : 16 * ((I_far (j + 1)).card : ℝ) *
            (((I_seq (j + 1)).card : ℝ)⁻¹ * ∑ s ∈ I_seq (j + 1), posPred J (D_layer s) i ^ 2) =
            (16 * ((I_far (j + 1)).card : ℝ) / ((I_seq (j + 1)).card : ℝ)) *
              ∑ s ∈ I_seq (j + 1), posPred J (D_layer s) i ^ 2 := by ring
        rw [h1]
        have hge1 : 1 ≤ 16 * ((I_far (j + 1)).card : ℝ) / ((I_seq (j + 1)).card : ℝ) :=
          (one_le_div hIj1_pos).mpr hfar_ratio
        exact hsub_s.trans (le_mul_of_one_le_left
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) hge1)
      have hsq_le : J.pair i (emb q) ^ 2 ≤ q_max ^ 2 := by
        rw [hq_sq]
        have hsum_pt : ((I_far (j + 1)).card : ℝ) * J.pair i (emb q) ^ 2 ≤
            (4 * C_loc ^ 2 * C_A * (2 : ℝ) ^ (4 * pPlus) * (2 : ℝ) ^ (pPlus * (j : ℝ)) *
              criticalA m) * ∑ s ∈ I_far (j + 1), posPred J (D_layer s) i ^ 2 := by
          calc ((I_far (j + 1)).card : ℝ) * J.pair i (emb q) ^ 2
              = ∑ _s ∈ I_far (j + 1), J.pair i (emb q) ^ 2 := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ s ∈ I_far (j + 1),
                  4 * C_loc ^ 2 * C_A * (2 : ℝ) ^ (4 * pPlus) * (2 : ℝ) ^ (pPlus * (j : ℝ)) *
                    criticalA m * posPred J (D_layer s) i ^ 2 := Finset.sum_le_sum hpt_s
            _ = _ := (Finset.mul_sum _ _ _).symm
        have h2 := hsum_pt.trans (mul_le_mul_of_nonneg_left hsum_far
          (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (hA_pos m).le))
        have h3 : ((I_far (j + 1)).card : ℝ) * J.pair i (emb q) ^ 2 ≤
            ((I_far (j + 1)).card : ℝ) *
              (C_buf * (2 : ℝ) ^ (pPlus * (j : ℝ)) * criticalA m * P (j + 1)) := by
          refine h2.trans (le_of_eq ?_); dsimp [C_buf]; ring
        exact le_of_mul_le_mul_left h3 hfar_pos
      exact Real.le_sqrt_of_sq_le (hq_sq ▸ hsq_le)
    -- Pick dyadic scale `k_j := Nat.log 2 ⌊r_tgt j⌋₊`
    let n_r : ℕ := ⌊r_tgt j⌋₊
    have hnr1 : 1 ≤ n_r := Nat.le_floor (by simpa using hr_ge1)
    let k_j : ℕ := Nat.log 2 n_r
    have huk_le_r : ((2 ^ k_j : ℕ) : ℝ) ≤ r_tgt j := by
      have h1 : 2 ^ k_j ≤ n_r := Nat.pow_log_le_self 2 (by omega)
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by linarith))
    have hr_lt_2uk : r_tgt j < 2 * ((2 ^ k_j : ℕ) : ℝ) := by
      have h1 : n_r < 2 ^ (k_j + 1) := Nat.lt_pow_succ_log_self (by omega) n_r
      have h2 : r_tgt j < (n_r : ℝ) + 1 := Nat.lt_floor_add_one (r_tgt j)
      have h3 : (n_r : ℝ) + 1 ≤ ((2 ^ (k_j + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      calc r_tgt j < (n_r : ℝ) + 1 := h2
        _ ≤ ((2 ^ (k_j + 1) : ℕ) : ℝ) := h3
        _ = 2 * ((2 ^ k_j : ℕ) : ℝ) := by push_cast; rw [pow_succ]; ring
    have hkj_ok : 2 ^ J_off * 2 ^ k_j ≤ m := by
      have hle_min : ((2 ^ k_j : ℕ) : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ (-(J_off + 1 : ℤ)) :=
        huk_le_r.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg m))
      have hmul : ((2 ^ (J_off + 1) : ℕ) : ℝ) * ((2 ^ k_j : ℕ) : ℝ) ≤ (m : ℝ) := by
        have hz : (2 : ℝ) ^ (-(J_off + 1 : ℤ)) = (((2 ^ (J_off + 1) : ℕ) : ℝ))⁻¹ := by
          rw [show (-(J_off + 1 : ℤ)) = -(((J_off + 1 : ℕ) : ℤ)) by push_cast; ring,
              zpow_neg, zpow_natCast]; push_cast; rfl
        rw [hz] at hle_min
        have hpos_p : (0 : ℝ) < ((2 ^ (J_off + 1) : ℕ) : ℝ) := by positivity
        have h1 := mul_le_mul_of_nonneg_left hle_min hpos_p.le
        have h2 : ((2 ^ (J_off + 1) : ℕ) : ℝ) * ((m : ℝ) * (((2 ^ (J_off + 1) : ℕ) : ℝ))⁻¹) = (m : ℝ) := by
          field_simp [hpos_p.ne']
        exact h1.trans_eq h2
      have hnat : 2 ^ (J_off + 1) * 2 ^ k_j ≤ m := by exact_mod_cast hmul
      exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ J_off))).trans hnat
    obtain ⟨G_pass, D_fail, hcov, hpass_bd, hfail_sum⟩ :=
      layer_pass_fail_decomposition hpM1 hc_A hc_F hC_F hC_row hjoff2 hA_pos hA_ratio
        F J ι β z m k_j v_def hm1 hHom hJF hkj_ok hpass_row hpw_6m hrow_6m hcell_6m
        (I_seq j) (hI_in j)
    -- Split `posPred J (D_layer t) i ^ 2 ≤ posPred J (G_pass t) i ^ 2 + posPred J (D_fail t) i ^ 2`
    have hsplit_p : ∀ t ∈ I_seq j, posPred J (D_layer t) i ^ 2 ≤
        posPred J (G_pass t) i ^ 2 + posPred J (D_fail t) i ^ 2 := by
      intro t ht
      have hsub : D_layer t ⊆ ({true, false} : Finset Bool).biUnion
          (fun b => if b then G_pass t else D_fail t) := by
        intro v hv
        rcases Finset.mem_union.mp ((hcov t ht).1 hv) with h1 | h2
        · exact Finset.mem_biUnion.mpr ⟨true, by simp, h1⟩
        · exact Finset.mem_biUnion.mpr ⟨false, by simp, h2⟩
      have hsubadd := posPred_sq_subadd J (D_layer t) i ({true, false} : Finset Bool)
        (fun b => if b then G_pass t else D_fail t) hsub
      rw [Finset.sum_pair (by decide)] at hsubadd
      simpa using hsubadd
    -- Failing term: `≤ (lam / 2) * P (j + 1)`
    have hfail_part : ((I_seq j).card : ℝ)⁻¹ * ∑ t ∈ I_seq j, posPred J (D_fail t) i ^ 2 ≤
        (lam / 2) * P (j + 1) := by
      have hpt_f : ∀ t ∈ I_seq j, posPred J (D_fail t) i ^ 2 ≤ q_max ^ 2 * recEnergy J (D_fail t) ^ 2 := by
        intro t ht
        have h1 := posPred_le_max_pair_mul_recEnergy J (D_fail t) i hq_nn
          (fun v hv => hbuf t ht v ((hcov t ht).2.2 hv))
        have h2 := pow_le_pow_left₀ (posPred_nonneg _ _ _) h1 2
        rwa [mul_pow] at h2
      have hIj_inv : ((I_seq j).card : ℝ)⁻¹ * (m : ℝ) ≤ (2 : ℝ) ^ (j + 2) := by
        have hpos : (0 : ℝ) < ((I_seq j).card : ℝ) := lt_of_lt_of_le (by positivity) hIj_card
        rw [inv_mul_le_iff₀ hpos]
        have h1 := mul_le_mul_of_nonneg_left hIj_card (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (j + 2))
        have hne : (2 : ℝ) ^ (j + 2) ≠ 0 := by positivity
        rw [mul_div_cancel₀ _ hne] at h1
        linarith
      have huk_fail : (((2 ^ k_j : ℕ) : ℝ) / (m : ℝ)) ^ ζ ≤
          lam / (2 * C_F1 * K * (2 : ℝ) ^ ((1 + pPlus) * (j : ℝ))) := by
        have h1 : ((2 ^ k_j : ℕ) : ℝ) / (m : ℝ) ≤
            (lam / (2 * C_F1 * K * (2 : ℝ) ^ ((1 + pPlus) * (j : ℝ)))) ^ (1 / ζ) := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr hm1)]
          have := huk_le_r.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg m))
          linarith
        have h2 := Real.rpow_le_rpow (by positivity) h1 hζ_pos.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hζ_pos.ne', Real.rpow_one] at h2
        exact h2
      have h2pow : (2 : ℝ) ^ (j + 2) * (2 : ℝ) ^ (pPlus * (j : ℝ)) =
          4 * (2 : ℝ) ^ ((1 + pPlus) * (j : ℝ)) := by
        calc (2 : ℝ) ^ (j + 2) * (2 : ℝ) ^ (pPlus * (j : ℝ))
            = (2 : ℝ) ^ j * (2 : ℝ) ^ 2 * (2 : ℝ) ^ (pPlus * (j : ℝ)) := by rw [pow_add]
          _ = 4 * ((2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (pPlus * (j : ℝ))) := by
              rw [show (2 : ℝ) ^ 2 = 4 by norm_num, Real.rpow_natCast]; ring
          _ = 4 * (2 : ℝ) ^ ((1 + pPlus) * (j : ℝ)) := by
              rw [← Real.rpow_add zero_lt_two]; congr 2; ring
      have hAm_ne : criticalA m ≠ 0 := (hA_pos m).ne'
      have hden_ne : 2 * C_F1 * K * (2 : ℝ) ^ ((1 + pPlus) * (j : ℝ)) ≠ 0 := by positivity
      calc ((I_seq j).card : ℝ)⁻¹ * ∑ t ∈ I_seq j, posPred J (D_fail t) i ^ 2
          ≤ ((I_seq j).card : ℝ)⁻¹ * ∑ t ∈ I_seq j, (q_max ^ 2 * recEnergy J (D_fail t) ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt_f) (by positivity)
        _ = q_max ^ 2 * (((I_seq j).card : ℝ)⁻¹ * ∑ t ∈ I_seq j, recEnergy J (D_fail t) ^ 2) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ q_max ^ 2 * (((I_seq j).card : ℝ)⁻¹ *
              (C_fail * (m : ℝ) * (K / criticalA m) * (((2 ^ k_j : ℕ) : ℝ) / (m : ℝ)) ^ ζ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfail_sum (by positivity)) (sq_nonneg _)
        _ = C_buf * C_fail * (((I_seq j).card : ℝ)⁻¹ * (m : ℝ)) * (2 : ℝ) ^ (pPlus * (j : ℝ)) *
              K * (((2 ^ k_j : ℕ) : ℝ) / (m : ℝ)) ^ ζ * P (j + 1) := by
            rw [hq_sq]; field_simp [hAm_ne]
        _ ≤ C_buf * C_fail * (2 : ℝ) ^ (j + 2) * (2 : ℝ) ^ (pPlus * (j : ℝ)) *
              K * (((2 ^ k_j : ℕ) : ℝ) / (m : ℝ)) ^ ζ * P (j + 1) := by
            have h1 := mul_le_mul_of_nonneg_left hIj_inv (mul_nonneg hCbuf_pos.le hCfail_pos.le)
            have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (2 : ℝ) ^ (pPlus * (j : ℝ)) *
              K * (((2 ^ k_j : ℕ) : ℝ) / (m : ℝ)) ^ ζ * P (j + 1))
            linarith
        _ = (C_F1 * K * (2 : ℝ) ^ ((1 + pPlus) * (j : ℝ))) *
              (((2 ^ k_j : ℕ) : ℝ) / (m : ℝ)) ^ ζ * P (j + 1) := by
            have hrew : C_buf * C_fail * (2 : ℝ) ^ (j + 2) * (2 : ℝ) ^ (pPlus * (j : ℝ)) =
                C_F1 * (2 : ℝ) ^ ((1 + pPlus) * (j : ℝ)) := by
              calc C_buf * C_fail * (2 : ℝ) ^ (j + 2) * (2 : ℝ) ^ (pPlus * (j : ℝ))
                  = (C_buf * C_fail) * ((2 : ℝ) ^ (j + 2) * (2 : ℝ) ^ (pPlus * (j : ℝ))) := by ring
                _ = (C_buf * C_fail) * (4 * (2 : ℝ) ^ ((1 + pPlus) * (j : ℝ))) := by rw [h2pow]
                _ = C_F1 * (2 : ℝ) ^ ((1 + pPlus) * (j : ℝ)) := by dsimp [C_F1]; ring
            rw [hrew]; ring
        _ ≤ (C_F1 * K * (2 : ℝ) ^ ((1 + pPlus) * (j : ℝ))) *
              (lam / (2 * C_F1 * K * (2 : ℝ) ^ ((1 + pPlus) * (j : ℝ)))) * P (j + 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left huk_fail (by positivity)) (hP_nn _)
        _ = (lam / 2) * P (j + 1) := by field_simp [hden_ne]
    -- Passing term via `posPred_sq_of_passing_group` + AM-GM
    have hVm_nn : ∀ w, 0 ≤ Vm w := fun w =>
      Finset.sum_nonneg fun y _ => by unfold uniformWeight; split_ifs <;> positivity
    have hpass_part : ((I_seq j).card : ℝ)⁻¹ * ∑ t ∈ I_seq j, posPred J (G_pass t) i ^ 2 ≤
        (lam / 2) * P (j + 1) +
        (C_step * K ^ P_pred * h_i ^ 2 / criticalA m) * ((2 : ℝ) ^ E_0) ^ j := by
      have hpt_p : ∀ t ∈ I_seq j, posPred J (G_pass t) i ^ 2 ≤
          C_pass_p * ((m : ℝ) / ((2 ^ k_j : ℕ) : ℝ)) ^ (6 - 2 * pMinus) *
            (q_max * h_i / criticalA m) := by
        intro t ht
        have hc_lo_pos : 0 < c_pass * (((2 ^ k_j : ℕ) : ℝ) / (m : ℝ)) ^ (3 - pMinus) * criticalA m := by
          have := hA_pos m; positivity
        have hpp := posPred_sq_of_passing_group hVisit J (G_pass t) i Vm hVm_nn hc_lo_pos
          (mul_nonneg hC_row.le (hA_pos m).le) hq_nn
          (fun v hv => (hpass_bd t ht v hv).1) (fun v hv => (hpass_bd t ht v hv).2)
          (fun v hv => hbuf t ht v ((hcov t ht).2.1 hv))
        refine hpp.trans (le_of_eq ?_)
        have hum_pos : 0 < ((2 ^ k_j : ℕ) : ℝ) / (m : ℝ) := by positivity
        have hinv_pow : (((((2 ^ k_j : ℕ) : ℝ) / (m : ℝ)) ^ (3 - pMinus)) ^ 2)⁻¹ =
            ((m : ℝ) / ((2 ^ k_j : ℕ) : ℝ)) ^ (6 - 2 * pMinus) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hum_pos.le,
              ← Real.inv_rpow hum_pos.le, inv_div]
          congr 1; push_cast; ring
        have hAm_ne : criticalA m ≠ 0 := (hA_pos m).ne'
        have hne : ((((2 ^ k_j : ℕ) : ℝ) / (m : ℝ)) ^ (3 - pMinus)) ^ 2 ≠ 0 := by positivity
        dsimp [C_pass_p, h_i]
        rw [← hinv_pow]
        field_simp [hcpass_pos.ne', hAm_ne, hne]
      have hIj_pos : (0 : ℝ) < ((I_seq j).card : ℝ) := lt_of_lt_of_le (by positivity) hIj_card
      have havg_p : ((I_seq j).card : ℝ)⁻¹ * ∑ t ∈ I_seq j, posPred J (G_pass t) i ^ 2 ≤
          C_pass_p * ((m : ℝ) / ((2 ^ k_j : ℕ) : ℝ)) ^ (6 - 2 * pMinus) *
            (q_max * h_i / criticalA m) := by
        calc ((I_seq j).card : ℝ)⁻¹ * ∑ t ∈ I_seq j, posPred J (G_pass t) i ^ 2
            ≤ ((I_seq j).card : ℝ)⁻¹ * ∑ _t ∈ I_seq j,
                (C_pass_p * ((m : ℝ) / ((2 ^ k_j : ℕ) : ℝ)) ^ (6 - 2 * pMinus) *
                  (q_max * h_i / criticalA m)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt_p) (by positivity)
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hIj_pos.ne']
      -- AM-GM: `a * b ≤ (lam / 2) * a^2 + (1 / (2 * lam)) * b^2` with `a = √(P (j + 1))`
      let a_gm : ℝ := √(P (j + 1))
      let b_gm : ℝ := C_pass_p * ((m : ℝ) / ((2 ^ k_j : ℕ) : ℝ)) ^ (6 - 2 * pMinus) *
          √(C_buf * (2 : ℝ) ^ (pPlus * (j : ℝ))) * (h_i / √(criticalA m))
      have hab_eq : C_pass_p * ((m : ℝ) / ((2 ^ k_j : ℕ) : ℝ)) ^ (6 - 2 * pMinus) *
          (q_max * h_i / criticalA m) = a_gm * b_gm := by
        dsimp [a_gm, b_gm, q_max]
        have hAm_nn : 0 ≤ criticalA m := (hA_pos m).le
        rw [Real.sqrt_mul (mul_nonneg (mul_nonneg hCbuf_pos.le (by positivity)) hAm_nn),
            Real.sqrt_mul (mul_nonneg hCbuf_pos.le (by positivity))]
        have hsA : 0 < √(criticalA m) := Real.sqrt_pos.mpr (hA_pos m)
        have hsqA : √(criticalA m) * √(criticalA m) = criticalA m := Real.mul_self_sqrt hAm_nn
        calc C_pass_p * ((m : ℝ) / ((2 ^ k_j : ℕ) : ℝ)) ^ (6 - 2 * pMinus) *
              (√(C_buf * (2 : ℝ) ^ (pPlus * (j : ℝ))) * √(criticalA m) * √(P (j + 1)) * h_i / criticalA m)
            = √(P (j + 1)) * (C_pass_p * ((m : ℝ) / ((2 ^ k_j : ℕ) : ℝ)) ^ (6 - 2 * pMinus) *
                √(C_buf * (2 : ℝ) ^ (pPlus * (j : ℝ))) * (h_i * (√(criticalA m) / criticalA m))) := by ring
          _ = √(P (j + 1)) * (C_pass_p * ((m : ℝ) / ((2 ^ k_j : ℕ) : ℝ)) ^ (6 - 2 * pMinus) *
                √(C_buf * (2 : ℝ) ^ (pPlus * (j : ℝ))) * (h_i / √(criticalA m))) := by
              congr 1; congr 1
              have hdiv_eq : √(criticalA m) / criticalA m = (√(criticalA m))⁻¹ := by
                calc √(criticalA m) / criticalA m
                    = √(criticalA m) / (√(criticalA m) * √(criticalA m)) := by rw [hsqA]
                  _ = (√(criticalA m))⁻¹ := by field_simp [hsA.ne']
              rw [hdiv_eq, div_eq_mul_inv]
      have hamgm : a_gm * b_gm ≤ (lam / 2) * a_gm ^ 2 + (1 / (2 * lam)) * b_gm ^ 2 := by
        have hsq0 : 0 ≤ (√(lam / 2) * a_gm - √(1 / (2 * lam)) * b_gm) ^ 2 := sq_nonneg _
        have hmul : √(lam / 2) * √(1 / (2 * lam)) = 1 / 2 := by
          rw [← Real.sqrt_mul (by positivity)]
          have : (lam / 2) * (1 / (2 * lam)) = (1 / 2) ^ 2 := by field_simp [hlam_pos.ne']
          rw [this, Real.sqrt_sq (by norm_num)]
        have h1 : (√(lam / 2) * a_gm) ^ 2 = (lam / 2) * a_gm ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
        have h2 : (√(1 / (2 * lam)) * b_gm) ^ 2 = (1 / (2 * lam)) * b_gm ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hexp : (√(lam / 2) * a_gm - √(1 / (2 * lam)) * b_gm) ^ 2 =
            (lam / 2) * a_gm ^ 2 + (1 / (2 * lam)) * b_gm ^ 2 - a_gm * b_gm := by
          calc _ = (√(lam / 2) * a_gm) ^ 2 + (√(1 / (2 * lam)) * b_gm) ^ 2 -
                  2 * (√(lam / 2) * √(1 / (2 * lam))) * (a_gm * b_gm) := by ring
            _ = _ := by rw [h1, h2, hmul]; ring
        linarith
      -- Bound `m / 2^{k_j} ≤ C_u_base * K^{1/ζ} * 2^{((1 + pPlus)/ζ) * j}`
      have hmu_le : (m : ℝ) / ((2 ^ k_j : ℕ) : ℝ) ≤
          C_u_base * K ^ (1 / ζ) * (2 : ℝ) ^ (((1 + pPlus) / ζ) * (j : ℝ)) := by
        have h2mr : (m : ℝ) / ((2 ^ k_j : ℕ) : ℝ) ≤ 2 * ((m : ℝ) / r_tgt j) := by
          have hr_pos : 0 < r_tgt j := by linarith
          rw [div_le_iff₀ (by positivity)]
          calc (m : ℝ) = (m : ℝ) / r_tgt j * r_tgt j := by field_simp [hr_pos.ne']
            _ ≤ (m : ℝ) / r_tgt j * (2 * ((2 ^ k_j : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hr_lt_2uk.le (by positivity)
            _ = 2 * ((m : ℝ) / r_tgt j) * ((2 ^ k_j : ℕ) : ℝ) := by ring
        have hmr_le : 2 * ((m : ℝ) / r_tgt j) ≤
            C_u_base * K ^ (1 / ζ) * (2 : ℝ) ^ (((1 + pPlus) / ζ) * (j : ℝ)) := by
          dsimp [r_tgt]
          have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm1).ne'
          rw [div_mul_eq_div_div, div_self hm_ne]
          rcases min_cases ((2 : ℝ) ^ (-(J_off + 1 : ℤ)))
            ((lam / (2 * C_F1 * K * (2 : ℝ) ^ ((1 + pPlus) * (j : ℝ)))) ^ (1 / ζ)) with
            ⟨heq, _⟩ | ⟨heq, _⟩
          · rw [heq]
            have hz : 2 * (1 / (2 : ℝ) ^ (-(J_off + 1 : ℤ))) = (2 : ℝ) ^ (J_off + 2) := by
              rw [show (-(J_off + 1 : ℤ)) = -(((J_off + 1 : ℕ) : ℤ)) by push_cast; ring,
                  zpow_neg, zpow_natCast, div_inv_eq_mul, one_mul, pow_succ]; ring
            rw [hz]
            have hK1 : 1 ≤ K ^ (1 / ζ) := Real.one_le_rpow hK_ge1 (by positivity)
            have h1p_nn : 0 ≤ ((1 + pPlus) / ζ) * (j : ℝ) := by
              have : 0 ≤ 1 + pPlus := by linarith
              positivity
            have h2j1 : 1 ≤ (2 : ℝ) ^ (((1 + pPlus) / ζ) * (j : ℝ)) :=
              Real.one_le_rpow one_le_two h1p_nn
            have hle_cu : (2 : ℝ) ^ (J_off + 2) ≤ C_u_base := le_max_left _ _
            calc (2 : ℝ) ^ (J_off + 2)
                ≤ C_u_base * 1 * 1 := by linarith
              _ ≤ C_u_base * K ^ (1 / ζ) * (2 : ℝ) ^ (((1 + pPlus) / ζ) * (j : ℝ)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hK1 hCubase_pos.le) h2j1 zero_le_one
                    (mul_nonneg hCubase_pos.le (Real.rpow_nonneg hK_pos.le _))
          · rw [heq]
            have hinv : 1 / ((lam / (2 * C_F1 * K * (2 : ℝ) ^ ((1 + pPlus) * (j : ℝ)))) ^ (1 / ζ)) =
                (2 * C_F1 / lam) ^ (1 / ζ) * K ^ (1 / ζ) * (2 : ℝ) ^ (((1 + pPlus) / ζ) * (j : ℝ)) := by
              rw [one_div, ← Real.inv_rpow (by positivity), inv_div,
                  show 2 * C_F1 * K * (2 : ℝ) ^ ((1 + pPlus) * (j : ℝ)) / lam =
                    (2 * C_F1 / lam) * K * (2 : ℝ) ^ ((1 + pPlus) * (j : ℝ)) by ring,
                  Real.mul_rpow (by positivity) (by positivity),
                  Real.mul_rpow (by positivity) (by positivity),
                  ← Real.rpow_mul zero_le_two]
              congr 2; ring
            rw [hinv, ← mul_assoc, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)
        exact h2mr.trans hmr_le
      -- Square `b_gm` and simplify exponents
      have hb_sq : (1 / (2 * lam)) * b_gm ^ 2 ≤
          (C_step * K ^ P_pred * h_i ^ 2 / criticalA m) * ((2 : ℝ) ^ E_0) ^ j := by
        have hmu_pow : (((m : ℝ) / ((2 ^ k_j : ℕ) : ℝ)) ^ (6 - 2 * pMinus)) ^ 2 ≤
            C_u_base ^ (12 - 4 * pMinus) * K ^ ((12 - 4 * pMinus) / ζ) *
              (2 : ℝ) ^ (((1 + pPlus) * (12 - 4 * pMinus) / ζ) * (j : ℝ)) := by
          have h1 : (((m : ℝ) / ((2 ^ k_j : ℕ) : ℝ)) ^ (6 - 2 * pMinus)) ^ 2 =
              ((m : ℝ) / ((2 ^ k_j : ℕ) : ℝ)) ^ (12 - 4 * pMinus) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
          rw [h1]
          calc ((m : ℝ) / ((2 ^ k_j : ℕ) : ℝ)) ^ (12 - 4 * pMinus)
              ≤ (C_u_base * K ^ (1 / ζ) * (2 : ℝ) ^ (((1 + pPlus) / ζ) * (j : ℝ))) ^ (12 - 4 * pMinus) :=
                Real.rpow_le_rpow (by positivity) hmu_le h12_pos.le
            _ = C_u_base ^ (12 - 4 * pMinus) * (K ^ (1 / ζ)) ^ (12 - 4 * pMinus) *
                  ((2 : ℝ) ^ (((1 + pPlus) / ζ) * (j : ℝ))) ^ (12 - 4 * pMinus) := by
                rw [Real.mul_rpow (by positivity) (by positivity),
                    Real.mul_rpow (by positivity) (by positivity)]
            _ = _ := by
                rw [← Real.rpow_mul hK_pos.le, ← Real.rpow_mul zero_le_two,
                    show 1 / ζ * (12 - 4 * pMinus) = (12 - 4 * pMinus) / ζ by ring,
                    show (1 + pPlus) / ζ * (j : ℝ) * (12 - 4 * pMinus) =
                      (1 + pPlus) * (12 - 4 * pMinus) / ζ * (j : ℝ) by ring]
        have hK_pow : K ^ ((12 - 4 * pMinus) / ζ) ≤ K ^ P_pred :=
          Real.rpow_le_rpow_of_exponent_le hK_ge1 ((le_max_left _ _).trans (le_max_right _ _))
        have h2_E0 : (2 : ℝ) ^ (pPlus * (j : ℝ)) *
            (2 : ℝ) ^ (((1 + pPlus) * (12 - 4 * pMinus) / ζ) * (j : ℝ)) =
            ((2 : ℝ) ^ E_0) ^ j := by
          rw [← Real.rpow_add zero_lt_two, ← Real.rpow_natCast _ j, ← Real.rpow_mul zero_le_two]
          congr 1; dsimp [E_0]; ring
        have hbsq_eq : (1 / (2 * lam)) * b_gm ^ 2 =
            (C_pass_p ^ 2 * C_buf / (2 * lam)) *
              (((m : ℝ) / ((2 ^ k_j : ℕ) : ℝ)) ^ (6 - 2 * pMinus)) ^ 2 *
              (2 : ℝ) ^ (pPlus * (j : ℝ)) * (h_i ^ 2 / criticalA m) := by
          dsimp [b_gm]
          have hdiv_sq : (h_i / √(criticalA m)) ^ 2 = h_i ^ 2 / criticalA m := by
            rw [div_pow, Real.sq_sqrt (hA_pos m).le]
          rw [mul_pow, mul_pow, mul_pow, hdiv_sq,
              Real.sq_sqrt (by positivity : 0 ≤ C_buf * (2 : ℝ) ^ (pPlus * (j : ℝ)))]
          ring
        rw [hbsq_eq]
        have hAm_nn : 0 ≤ criticalA m := (hA_pos m).le
        calc (C_pass_p ^ 2 * C_buf / (2 * lam)) *
                (((m : ℝ) / ((2 ^ k_j : ℕ) : ℝ)) ^ (6 - 2 * pMinus)) ^ 2 *
                (2 : ℝ) ^ (pPlus * (j : ℝ)) * (h_i ^ 2 / criticalA m)
            ≤ (C_pass_p ^ 2 * C_buf / (2 * lam)) *
                (C_u_base ^ (12 - 4 * pMinus) * K ^ P_pred *
                  (2 : ℝ) ^ (((1 + pPlus) * (12 - 4 * pMinus) / ζ) * (j : ℝ))) *
                (2 : ℝ) ^ (pPlus * (j : ℝ)) * (h_i ^ 2 / criticalA m) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (hmu_pow.trans (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hK_pow (by positivity)) (by positivity)))
                  (by positivity)) (by positivity)) (by positivity)
          _ = (C_step * K ^ P_pred * h_i ^ 2 / criticalA m) *
                ((2 : ℝ) ^ (pPlus * (j : ℝ)) *
                  (2 : ℝ) ^ (((1 + pPlus) * (12 - 4 * pMinus) / ζ) * (j : ℝ))) := by
              dsimp [C_step]; ring
          _ = (C_step * K ^ P_pred * h_i ^ 2 / criticalA m) * ((2 : ℝ) ^ E_0) ^ j := by rw [h2_E0]
      have ha_sq : a_gm ^ 2 = P (j + 1) := Real.sq_sqrt (hP_nn (j + 1))
      calc ((I_seq j).card : ℝ)⁻¹ * ∑ t ∈ I_seq j, posPred J (G_pass t) i ^ 2
          ≤ a_gm * b_gm := hab_eq ▸ havg_p
        _ ≤ (lam / 2) * P (j + 1) + (1 / (2 * lam)) * b_gm ^ 2 := ha_sq ▸ hamgm
        _ ≤ (lam / 2) * P (j + 1) +
              (C_step * K ^ P_pred * h_i ^ 2 / criticalA m) * ((2 : ℝ) ^ E_0) ^ j :=
            add_le_add le_rfl hb_sq
    -- Combine failing + passing parts
    rw [hPj_eq]
    calc ((I_seq j).card : ℝ)⁻¹ * ∑ t ∈ I_seq j, posPred J (D_layer t) i ^ 2
        ≤ ((I_seq j).card : ℝ)⁻¹ * ∑ t ∈ I_seq j, (posPred J (G_pass t) i ^ 2 + posPred J (D_fail t) i ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsplit_p) (by positivity)
      _ = ((I_seq j).card : ℝ)⁻¹ * ∑ t ∈ I_seq j, posPred J (G_pass t) i ^ 2 +
          ((I_seq j).card : ℝ)⁻¹ * ∑ t ∈ I_seq j, posPred J (D_fail t) i ^ 2 := by
          rw [Finset.sum_add_distrib, mul_add]
      _ ≤ ((lam / 2) * P (j + 1) +
            (C_step * K ^ P_pred * h_i ^ 2 / criticalA m) * ((2 : ℝ) ^ E_0) ^ j) +
          (lam / 2) * P (j + 1) := add_le_add hpass_part hfail_part
      _ = lam * P (j + 1) +
            (C_step * K ^ P_pred * h_i ^ 2 / criticalA m) * ((2 : ℝ) ^ E_0) ^ j := by ring
  -- 2. Base-case bound at `J_stop`: `lam ^ J_stop * P J_stop ≤ C_stop * K^{P_pred} * h_i^2 / A_m`
  have hbase : lam ^ J_stop * P J_stop ≤ C_stop * K ^ P_pred * h_i ^ 2 / criticalA m := by
    -- Trivial bound `P J_stop ≤ (13 * m)^9 * h_i^2`
    have hP_triv : P J_stop ≤ (13 : ℝ) ^ 9 * (m : ℝ) ^ 9 * h_i ^ 2 := by
      dsimp [P]; split_ifs with hne
      · have hband_card_le : (bandSet z m).card ≤ (13 * m) ^ 3 := by
          have h1 : (bandSet z m).card ≤ (closedCube z (6 * m)).card :=
            Finset.card_le_card Finset.sdiff_subset
          rw [card_closedCube_eq] at h1
          exact h1.trans (Nat.pow_le_pow_left (by omega) 3)
        have hpt_t : ∀ t ∈ I_seq J_stop, posPred J (D_layer t) i ^ 2 ≤
            (13 : ℝ) ^ 9 * (m : ℝ) ^ 9 * h_i ^ 2 := by
          intro t ht
          have hpair_hi : ∀ v ∈ D_layer t, J.pair i v ≤ ((13 * m : ℕ) : ℝ) ^ 3 * h_i := by
            intro v hv
            obtain ⟨q, hq_l, rfl⟩ := Finset.mem_image.mp hv
            have hqt : supDist q z = t := (Finset.mem_filter.mp hq_l).2
            have ht_bd := hI_in J_stop t ht
            have hq_band : q ∈ bandSet z m := by
              unfold bandSet; rw [Finset.mem_sdiff, mem_closedCube_iff_supDist]
              refine ⟨by omega, fun hopen => ?_⟩
              unfold openCube at hopen; rw [Fintype.mem_piFinset] at hopen
              have hlt : supDist q z < 2 * m := by
                unfold supDist supNorm
                have hbot : (⊥ : ℕ) < 2 * m := by change (0 : ℕ) < 2 * m; omega
                rw [Finset.sup_lt_iff hbot]
                intro idx _; have := Finset.mem_Ioo.mp (hopen idx)
                have hsub : (q - z) idx = q idx - z idx := rfl
                rw [hsub]; omega
              omega
            have hVm_ge : (((13 * m : ℕ) : ℝ) ^ 3)⁻¹ ≤ Vm (emb q) := by
              dsimp [Vm]; unfold embeddedUniform embeddedWeight
              have hsing := Finset.single_le_sum
                (f := fun y => if ι y = some (emb q) then uniformWeight (bandSet z m) y else 0)
                (fun y _ => by unfold uniformWeight; split_ifs <;> positivity) hq_band
              rw [hemb_eq q (h6_sub15 (Finset.mem_filter.mp hq_l).1), if_pos rfl] at hsing
              unfold uniformWeight at hsing; rw [if_pos hq_band] at hsing
              have hpos_b : (0 : ℝ) < ((bandSet z m).card : ℝ) :=
                Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨q, hq_band⟩)
              exact (inv_anti₀ hpos_b (by exact_mod_cast hband_card_le)).trans hsing
            have hhi_ge : Vm (emb q) * J.pair i (emb q) ≤ h_i := by
              dsimp [h_i, FiniteGraph.pairMeasure]
              rw [Finset.sum_eq_single i (fun a _ ha => by simp [ha])
                (fun h => absurd (Finset.mem_univ i) h)]
              simp only [↓reduceIte, one_mul]
              exact Finset.single_le_sum (f := fun b => Vm b * J.pair i b)
                (fun b _ => mul_nonneg (Finset.sum_nonneg fun _ _ => by unfold uniformWeight; split_ifs <;> positivity)
                  (fg_pair_nonneg J i b)) (Finset.mem_univ (emb q))
            have hmul := (mul_le_mul_of_nonneg_right hVm_ge (fg_pair_nonneg J i (emb q))).trans hhi_ge
            have hpos3 : (0 : ℝ) < ((13 * m : ℕ) : ℝ) ^ 3 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hmul hpos3.le
            rw [← mul_assoc, mul_inv_cancel₀ hpos3.ne', one_mul] at h2
            exact h2
          have hbi : D_layer t ⊆ (D_layer t).biUnion (fun v => ({v} : Finset V)) := fun v hv =>
            Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_singleton_self v⟩
          have hsubadd := posPred_sq_subadd J (D_layer t) i (D_layer t) (fun v => {v}) hbi
          have hD_card : (D_layer t).card ≤ (13 * m) ^ 3 := by
            calc (D_layer t).card ≤ (S_layer t).card := Finset.card_image_le
              _ ≤ (closedCube z (6 * m)).card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = (2 * (6 * m) + 1) ^ 3 := card_closedCube_eq z (6 * m)
              _ ≤ (13 * m) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          calc posPred J (D_layer t) i ^ 2
              ≤ ∑ v ∈ D_layer t, posPred J {v} i ^ 2 := hsubadd
            _ ≤ ∑ v ∈ D_layer t, (((13 * m : ℕ) : ℝ) ^ 3 * h_i) ^ 2 :=
                Finset.sum_le_sum fun v hv =>
                  pow_le_pow_left₀ (posPred_nonneg _ _ _)
                    ((posPred_singleton_le J v i).trans (hpair_hi v hv)) 2
            _ = ((D_layer t).card : ℝ) * (((13 * m : ℕ) : ℝ) ^ 3 * h_i) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (((13 * m : ℕ) : ℝ) ^ 3) * (((13 * m : ℕ) : ℝ) ^ 3 * h_i) ^ 2 :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hD_card) (sq_nonneg _)
            _ = (13 : ℝ) ^ 9 * (m : ℝ) ^ 9 * h_i ^ 2 := by push_cast; ring
        have hpos : (0 : ℝ) < ((I_seq J_stop).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
        calc ((I_seq J_stop).card : ℝ)⁻¹ * ∑ t ∈ I_seq J_stop, posPred J (D_layer t) i ^ 2
            ≤ ((I_seq J_stop).card : ℝ)⁻¹ * ∑ _t ∈ I_seq J_stop, ((13 : ℝ) ^ 9 * (m : ℝ) ^ 9 * h_i ^ 2) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt_t) (by positivity)
          _ = (13 : ℝ) ^ 9 * (m : ℝ) ^ 9 * h_i ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hpos.ne']
      · positivity
    -- Bound `lam ^ J_stop * (m : ℝ) ^ 9` from `¬ active J_stop`
    have hlam_m9 : lam ^ J_stop * (m : ℝ) ^ 9 ≤
        max ((32 : ℝ) ^ 9) (max (((2 : ℝ) ^ (J_off + 1)) ^ 9) ((2 * C_F1 / lam) ^ (9 / ζ))) *
          K ^ P_pred := by
      have hlam_le1 : lam ^ J_stop ≤ 1 := by
        have h1 : lam ≤ 1 := by
          dsimp [lam]
          exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two
            (neg_nonpos.mpr (le_trans (by norm_num) (le_trans (le_max_left 9 _) (le_max_right _ _))))
        exact pow_le_one₀ hlam_pos.le h1
      have hK_pow_ge1 : 1 ≤ K ^ P_pred := Real.one_le_rpow hK_ge1 (le_trans zero_le_one (le_max_left _ _))
      dsimp [active] at hJ_not_act
      rw [not_and_or] at hJ_not_act
      rcases hJ_not_act with hm_lt | hr_lt
      · push Not at hm_lt
        have hm_le : (m : ℝ) ≤ 32 * (2 : ℝ) ^ J_stop := by
          have : m ≤ 32 * 2 ^ J_stop := by rw [pow_succ] at hm_lt; omega
          exact_mod_cast this
        have hlam29 : lam * (2 : ℝ) ^ 9 ≤ 1 := by
          dsimp [lam]
          have h9eq : (2 : ℝ) ^ (9 : ℕ) = (2 : ℝ) ^ (9 : ℝ) := by norm_cast
          rw [h9eq, ← Real.rpow_add zero_lt_two]
          exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two
            (by
              have hle : (9 : ℝ) ≤ lam_exp := (le_max_left (9 : ℝ) _).trans (le_max_right (E_0 + 1) _)
              linarith)
        have hpow_le1 : (lam * (2 : ℝ) ^ 9) ^ J_stop ≤ 1 := pow_le_one₀ (by positivity) hlam29
        calc lam ^ J_stop * (m : ℝ) ^ 9
            ≤ lam ^ J_stop * (32 * (2 : ℝ) ^ J_stop) ^ 9 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 9) (by positivity)
          _ = (32 : ℝ) ^ 9 * (lam * (2 : ℝ) ^ 9) ^ J_stop := by rw [mul_pow, mul_pow, ← pow_mul, mul_comm J_stop 9, pow_mul]; ring
          _ ≤ (32 : ℝ) ^ 9 * 1 := mul_le_mul_of_nonneg_left hpow_le1 (by positivity)
          _ ≤ max ((32 : ℝ) ^ 9) _ * K ^ P_pred :=
              mul_le_mul (le_max_left _ _) hK_pow_ge1 zero_le_one (by positivity)
      · push Not at hr_lt
        dsimp [r_tgt] at hr_lt
        rcases min_cases ((2 : ℝ) ^ (-(J_off + 1 : ℤ)))
          ((lam / (2 * C_F1 * K * (2 : ℝ) ^ ((1 + pPlus) * (J_stop : ℝ)))) ^ (1 / ζ)) with
          ⟨heq, _⟩ | ⟨heq, _⟩
        · rw [heq] at hr_lt
          have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ (J_off + 1) := by
            rw [show (-(J_off + 1 : ℤ)) = -(((J_off + 1 : ℕ) : ℤ)) by push_cast; ring,
                zpow_neg, zpow_natCast] at hr_lt
            have h1 := mul_le_mul_of_nonneg_right hr_lt.le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (J_off + 1))
            have hne : (2 : ℝ) ^ (J_off + 1) ≠ 0 := by positivity
            simpa [mul_assoc, inv_mul_cancel₀ hne] using h1
          calc lam ^ J_stop * (m : ℝ) ^ 9
              ≤ 1 * ((2 : ℝ) ^ (J_off + 1)) ^ 9 :=
                mul_le_mul hlam_le1 (pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 9) (by positivity) zero_le_one
            _ ≤ max ((32 : ℝ) ^ 9) _ * K ^ P_pred := by
                rw [one_mul]
                exact (le_mul_of_one_le_right (by positivity) hK_pow_ge1).trans
                  (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
        · rw [heq] at hr_lt
          have hm_le : (m : ℝ) ≤
              (2 * C_F1 / lam) ^ (1 / ζ) * K ^ (1 / ζ) * (2 : ℝ) ^ (((1 + pPlus) / ζ) * (J_stop : ℝ)) := by
            have hpos_r : 0 < (lam / (2 * C_F1 * K * (2 : ℝ) ^ ((1 + pPlus) * (J_stop : ℝ)))) ^ (1 / ζ) := by
              positivity
            have h1 := (lt_div_iff₀ hpos_r).mpr hr_lt
            refine h1.le.trans (le_of_eq ?_)
            rw [one_div, ← Real.inv_rpow (by positivity), inv_div,
                show 2 * C_F1 * K * (2 : ℝ) ^ ((1 + pPlus) * (J_stop : ℝ)) / lam =
                  (2 * C_F1 / lam) * K * (2 : ℝ) ^ ((1 + pPlus) * (J_stop : ℝ)) by ring,
                Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_mul zero_le_two,
                show (1 + pPlus) * (J_stop : ℝ) * (1 / ζ) = (1 + pPlus) / ζ * (J_stop : ℝ) by ring]
          have hm9_le : (m : ℝ) ^ 9 ≤
              (2 * C_F1 / lam) ^ (9 / ζ) * K ^ (9 / ζ) *
                ((2 : ℝ) ^ (9 * (1 + pPlus) / ζ)) ^ J_stop := by
            have h1 := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 9
            refine h1.trans (le_of_eq ?_)
            have hp1 : ((2 * C_F1 / lam) ^ (1 / ζ)) ^ (9 : ℕ) = (2 * C_F1 / lam) ^ (9 / ζ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
                  show 1 / ζ * ((9 : ℕ) : ℝ) = 9 / ζ by push_cast; ring]
            have hp2 : (K ^ (1 / ζ)) ^ (9 : ℕ) = K ^ (9 / ζ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le,
                  show 1 / ζ * ((9 : ℕ) : ℝ) = 9 / ζ by push_cast; ring]
            have hp3 : ((2 : ℝ) ^ (((1 + pPlus) / ζ) * (J_stop : ℝ))) ^ (9 : ℕ) =
                ((2 : ℝ) ^ (9 * (1 + pPlus) / ζ)) ^ J_stop := by
              rw [← Real.rpow_natCast _ 9, ← Real.rpow_mul zero_le_two,
                  ← Real.rpow_natCast _ J_stop, ← Real.rpow_mul zero_le_two]
              congr 1; push_cast; ring
            rw [mul_pow, mul_pow, hp1, hp2, hp3]
          have hlam2 : lam * (2 : ℝ) ^ (9 * (1 + pPlus) / ζ) ≤ 1 := by
            dsimp [lam]; rw [← Real.rpow_add zero_lt_two]
            exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two
              (by
                have hle : 9 * (1 + pPlus) / ζ ≤ lam_exp :=
                  (le_max_right (9 : ℝ) _).trans (le_max_right (E_0 + 1) _)
                linarith)
          have hK_pow : K ^ (9 / ζ) ≤ K ^ P_pred :=
            Real.rpow_le_rpow_of_exponent_le hK_ge1 ((le_max_right _ _).trans (le_max_right _ _))
          calc lam ^ J_stop * (m : ℝ) ^ 9
              ≤ lam ^ J_stop * ((2 * C_F1 / lam) ^ (9 / ζ) * K ^ (9 / ζ) *
                  ((2 : ℝ) ^ (9 * (1 + pPlus) / ζ)) ^ J_stop) :=
                mul_le_mul_of_nonneg_left hm9_le (by positivity)
            _ = (2 * C_F1 / lam) ^ (9 / ζ) * K ^ (9 / ζ) *
                  (lam * (2 : ℝ) ^ (9 * (1 + pPlus) / ζ)) ^ J_stop := by rw [mul_pow]; ring
            _ ≤ (2 * C_F1 / lam) ^ (9 / ζ) * K ^ P_pred * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hK_pow (by positivity))
                  (pow_le_one₀ (by positivity) hlam2) (by positivity) (by positivity)
            _ ≤ max ((32 : ℝ) ^ 9) _ * K ^ P_pred := by
                rw [mul_one]
                exact mul_le_mul_of_nonneg_right
                  ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)
    -- `1 ≤ (criticalA 1 / c_A) / criticalA m`
    have h1_le : (1 : ℝ) ≤ (criticalA 1 / c_A) / criticalA m := by
      rw [one_le_div (hA_pos m)]
      have hrat := (hA_ratio 1 m le_rfl hm1).1
      have hge1 : (1 : ℝ) ≤ (m : ℝ) / ((1 : ℕ) : ℝ) := by simp; exact_mod_cast hm1
      have hca : c_A * criticalA m ≤ criticalA 1 :=
        (le_div_iff₀ (hA_pos m)).mp
          ((le_mul_of_one_le_right hc_A.le (Real.one_le_rpow hge1 (by linarith))).trans hrat)
      have hca' : criticalA m * c_A ≤ criticalA 1 := by linarith
      exact (le_div_iff₀ hc_A).mpr hca'
    calc lam ^ J_stop * P J_stop
        ≤ lam ^ J_stop * ((13 : ℝ) ^ 9 * (m : ℝ) ^ 9 * h_i ^ 2) :=
          mul_le_mul_of_nonneg_left hP_triv (by positivity)
      _ = (13 : ℝ) ^ 9 * (lam ^ J_stop * (m : ℝ) ^ 9) * h_i ^ 2 * 1 := by ring
      _ ≤ (13 : ℝ) ^ 9 * (max ((32 : ℝ) ^ 9) (max (((2 : ℝ) ^ (J_off + 1)) ^ 9)
            ((2 * C_F1 / lam) ^ (9 / ζ))) * K ^ P_pred) * h_i ^ 2 *
          ((criticalA 1 / c_A) / criticalA m) :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlam_m9 (by positivity)) (sq_nonneg _))
            h1_le zero_le_one (by positivity)
      _ = C_stop * K ^ P_pred * h_i ^ 2 / criticalA m := by dsimp [C_stop]; ring
  -- 3. Unfold via `geom_recursion`
  have hlamR : lam * (2 : ℝ) ^ E_0 ≤ 1 / 2 := by
    dsimp [lam]; rw [← Real.rpow_add zero_lt_two]
    have hexp_le : -lam_exp + E_0 ≤ (-1 : ℝ) := by
      have := le_max_left (E_0 + 1) (max (9 : ℝ) (9 * (1 + pPlus) / ζ)); linarith
    calc (2 : ℝ) ^ (-lam_exp + E_0)
        ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
      _ = 1 / 2 := by norm_num
  have hrec := geom_recursion hlam_pos.le (by positivity)
    (div_nonneg (mul_nonneg (mul_nonneg hCstep_pos.le (by positivity)) (sq_nonneg _)) (hA_pos m).le)
    hlamR J_stop hstep
  rw [← hP0_eq]
  calc P 0
      ≤ lam ^ J_stop * P J_stop + 2 * (C_step * K ^ P_pred * h_i ^ 2 / criticalA m) := hrec
    _ ≤ C_stop * K ^ P_pred * h_i ^ 2 / criticalA m +
          2 * (C_step * K ^ P_pred * h_i ^ 2 / criticalA m) := add_le_add hbase le_rfl
    _ = C_pred * K ^ P_pred * h_i ^ 2 / criticalA m := by dsimp [C_pred]; ring

/-- Helper: vertex-cutset separation by spherical layer `D_s = (S_layer s).image emb`
in any graph `J ≤ F` where `F` is homogeneous in `closedCube z (15 * m)` (`1 ≤ s ≤ 6 * m`). -/
private lemma layer_separates_inner_outer {V : Type} [Fintype V] [DecidableEq V]
    (F J : FiniteGraph V) (ι : Site → Option V) (β : ℝ) (z : Site) (m s : ℕ)
    (v_def : V) (hm1 : 1 ≤ m) (hs : s ≤ 6 * m) (hHom : IsHomogeneousInCube F ι β z (15 * m))
    (hJF : J.IsSubgraph F) :
    let emb : Site → V := fun q => (ι q).getD v_def
    let C_s : Finset V := (closedCube z s).image emb
    let D_s : Finset V := ((closedCube z (6 * m)).filter fun q => supDist q z = s).image emb
    ∀ a ∈ C_s, a ∉ D_s → ∀ b, b ∉ C_s → J.J a b = 0 := by
  intro emb C_s D_s a ha haD b hb
  obtain ⟨q, hq_s, rfl⟩ := Finset.mem_image.mp ha
  have hq_dist_le : supDist q z ≤ s := (mem_closedCube_iff_supDist z q s).mp hq_s
  have hq_dist_lt : supDist q z < s := by
    by_contra hge
    have heq : supDist q z = s := by omega
    apply haD
    exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr
      ⟨AppA1Local261GProof.closedCube_mono z hs hq_s, heq⟩, rfl⟩
  have hq_15 : q ∈ closedCube z (15 * m) :=
    AppA1Local261GProof.closedCube_mono z (by omega) hq_s
  have hemb_eq : ∀ w ∈ closedCube z (15 * m), ι w = some (emb w) := fun w hw => by
    have hsome := hHom.emb_some w hw
    dsimp [emb]; cases h : ι w with
    | none => simp [h] at hsome
    | some v => rfl
  have hF0 : F.J (emb q) b = 0 := by
    rw [hHom.interior_bonds q (by omega) (emb q) (hemb_eq q hq_15) b]
    rw [if_neg]
    rintro ⟨y, hy15, hιy, hadj⟩
    have hd1 : supDist y q ≤ 1 := by rw [supDist_symm_bc]; exact supDist_adj_le_one_bc hadj
    have htri := supDist_triangle_bc y q z
    have hy_s : y ∈ closedCube z s := (mem_closedCube_iff_supDist z y s).mpr (by omega)
    have hby : emb y = b := Option.some.inj ((hemb_eq y hy15).symm.trans hιy)
    exact hb (Finset.mem_image.mpr ⟨y, hy_s, hby⟩)
  exact le_antisymm ((hJF (emb q) b).trans hF0.le) (J.nonneg (emb q) b)

set_option maxHeartbeats 1500000 in
/-- **MAIN THEOREM (`15 * m` version, shared by `B2` and `B9`):**
Band-cut inequality `(a)` and subgraph pin inequality `(b)` for any `J ≤ F` with `F`
homogeneous in `Q_{15 m}(z)` (`(15 * m : ℝ) ≤ cstar * N`), discharged completely from
`Stage1PublishedInputs Δ E δ`, `HuangPositivePrediction`, and `HuangVisitMoments`! -/
theorem therm_ordered_band_and_pin_15m {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hPosPred : HuangPositivePrediction) (hVisit : HuangVisitMoments) :
    ∃ cstar P' C_band ν₀ : ℝ, 0 < cstar ∧ 1 ≤ P' ∧ 1 ≤ C_band ∧ 0 < ν₀ ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        let N := firstExcessScale β δ
        ∀ {V : Type} [Fintype V] [DecidableEq V] (F J : FiniteGraph V) (ι : Site → Option V)
          (z : Site) (m : ℕ),
          1 ≤ m → ((15 * m : ℕ) : ℝ) ≤ cstar * (N : ℝ) →
          IsHomogeneousInCube F ι β z (15 * m) → J.IsSubgraph F →
          let K := bandLoss F J ι z m ν₀
          let Vm := embeddedUniform ι (bandSet z m)
          (∀ (x : Site) (vx j : V), x ∈ closedCube z m → ι x = some vx →
            (∀ y ∈ closedCube z (8 * m - 1), ι y ≠ some j) →
            J.pair vx j ≤ C_band * K ^ P' *
              J.pairMeasure (fun v => if v = vx then 1 else 0) Vm *
              J.pairMeasure (fun v => if v = j then 1 else 0) Vm / criticalA m) ∧
          (∀ (P_set : Finset V) (j : V),
            P_set.Nonempty →
            (∀ p ∈ P_set, ∃ x ∈ closedCube z m, ι x = some p) →
            (∀ y ∈ closedCube z (8 * m - 1), ι y ≠ some j) →
            J.condMeanOnConst P_set true (fun σ => spin (σ j)) ≤
              C_band * K ^ P' * J.pairMeasure (fun v => if v = j then 1 else 0) Vm / √(criticalA m)) := by
  let pMinus : ℝ := (1 + 2 * Δ) / 2
  let pPlus : ℝ := (2 * Δ + 3 / 2) / 2
  have hpM1 : 1 < pMinus := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpM_lt : pMinus < 2 * Δ := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpP1 : 2 * Δ < pPlus := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  have hpP2 : pPlus < 3 / 2 := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  have hpMP : pMinus < pPlus := hpM_lt.trans hpP1
  have hpM_32 : pMinus < 3 / 2 := hpMP.trans hpP2
  obtain ⟨c_A, C_A, hc_A, hC_A, _, hA_ratio⟩ :=
    h.critical.critical_pair_bounds pMinus pPlus hpM1 hpM_lt hpP1 hpP2
  have hA_pos : ∀ r, 0 < criticalA r := h.critical.criticalA_pos
  obtain ⟨cstar_h, c_F, C_F, C_sh, C_row, j_off, hcstar_h, hc_F, hC_F, hC_sh, hC_row, hjoff2, hhom_ev⟩ :=
    hom15_cell_bounds h hpM1 hpMP hpP2 hc_A hC_A hA_ratio
  obtain ⟨cstar_p, C_sep_s, C_pin, hcstar_p, hCsep1, hCpin1, hpin_ev⟩ :=
    dss_wired_pin_bound h hpM1 hpMP hpP2 hc_A hC_A hA_ratio
  obtain ⟨cstar_l, _, C_loc, hcstar_l, _, hC_loc, hloc_ev⟩ := h.upstream.local_est.exists_cstar
  obtain ⟨j₀, hj₀16, hpass_row_all⟩ :=
    passing_cube_lower_row hVisit hpM1 hpMP hpP2 hc_A hC_A hc_F hC_F hC_sh hA_pos hA_ratio
  -- Assemble all uniform constants (depending ONLY on `Δ, E, δ`)
  let ν₀ : ℝ := (pMinus - 1) / 4
  let ζ : ℝ := (3 / 2) * (pMinus - 1)
  let J_off : ℕ := max j_off (j₀ + 1)
  let c_pass : ℝ := (c_F / (2 * (13 : ℝ) ^ 3)) * c_A
  let C_cell : ℝ := max (criticalA 1) (32 * C_F / c_F ^ 2 * c_A⁻¹)
  let C_fail : ℝ := C_cell * c_A⁻¹ * c_A⁻¹ * ((2 : ℝ) ^ ζ / ((2 : ℝ) ^ ζ - 1))
  let C_rec : ℝ := max ((13 * ((2 ^ J_off : ℕ) : ℝ)) ^ 3 * (criticalA 1 / c_A))
    ((C_row / c_pass ^ 2) * ((2 ^ (J_off + 1) : ℕ) : ℝ) ^ (6 - 2 * pMinus) + C_fail)
  let C_buf : ℝ := 64 * C_loc ^ 2 * C_A * (2 : ℝ) ^ (4 * pPlus)
  let C_F1 : ℝ := 4 * C_buf * C_fail
  let E_0 : ℝ := pPlus + (1 + pPlus) * (12 - 4 * pMinus) / ζ
  let lam_exp : ℝ := max (E_0 + 1) (max 9 (9 * (1 + pPlus) / ζ))
  let lam : ℝ := (2 : ℝ) ^ (-lam_exp)
  let C_pass_p : ℝ := 2 * C_row / c_pass ^ 2
  let C_u_base : ℝ := max ((2 : ℝ) ^ (J_off + 2)) (2 * (2 * C_F1 / lam) ^ (1 / ζ))
  let C_step : ℝ := (C_pass_p ^ 2 * C_buf / (2 * lam)) * C_u_base ^ (12 - 4 * pMinus)
  let C_stop : ℝ := (13 : ℝ) ^ 9 * (criticalA 1 / c_A) *
    max ((32 : ℝ) ^ 9) (max (((2 : ℝ) ^ (J_off + 1)) ^ 9) ((2 * C_F1 / lam) ^ (9 / ζ)))
  let P_pred : ℝ := max 1 (max ((12 - 4 * pMinus) / ζ) (9 / ζ))
  let C_pred : ℝ := C_stop + 2 * C_step
  have hζ_pos : 0 < ζ := by dsimp [ζ]; linarith
  have h2ζ_gt1 : 1 < (2 : ℝ) ^ ζ := Real.one_lt_rpow one_lt_two hζ_pos
  have hν₀_pos : 0 < ν₀ := by dsimp [ν₀]; linarith
  have hCrec_pos : 0 < C_rec := lt_of_lt_of_le (by have := hA_pos 1; positivity) (le_max_left _ _)
  have hCpred_pos : 0 < C_pred := by
    have hlam_pos : 0 < lam := Real.rpow_pos_of_pos zero_lt_two _
    have hA1 := hA_pos 1
    have hCstop_pos : 0 < C_stop := by dsimp [C_stop]; positivity
    have hCub_pos : 0 < C_u_base := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hCstep_pos : 0 < C_step := by dsimp [C_step, C_pass_p, c_pass, C_buf]; positivity
    linarith
  -- Pin confinement parameters: `D_0` so `2 * (C_pin * A_m / √(A_s))^2 * (4 * C_rec * K / A_m) ≤ 1/2`
  let D_0 : ℝ := max 1 ((16 * C_pin ^ 2 * C_rec / c_A) ^ (1 / pMinus))
  have hD0_ge1 : 1 ≤ D_0 := le_max_left _ _
  -- Final exponent `P'` and constant `C_band`
  let P' : ℝ := max P_pred (max (6 / pMinus) (1 / 2 + P_pred / 2 + 3 / pMinus))
  have hP'_ge1 : 1 ≤ P' := le_trans (le_max_left 1 _) (le_max_left _ _)
  let C_pin_small : ℝ := (13 : ℝ) ^ 6 * (4 * D_0 * C_sep_s) ^ 6 * √(criticalA 1 / c_A)
  let C_pin_large : ℝ := 16 * (11 * D_0 * C_sep_s) ^ 3 * C_pin *
    √(c_A⁻¹) * √C_rec * √C_pred
  let C_band : ℝ := max 1 (max (2 * C_pred) (max C_pin_small C_pin_large))
  let cstar : ℝ := min cstar_h (min cstar_p cstar_l)
  refine ⟨cstar, P', C_band, ν₀, lt_min hcstar_h (lt_min hcstar_p hcstar_l), hP'_ge1,
    le_max_left _ _, hν₀_pos, ?_⟩
  filter_upwards [hhom_ev, hpin_ev, hloc_ev] with β hhomβ hpinβ hlocβ
  obtain ⟨hβ_nn, hhom_b⟩ := hhomβ
  dsimp only
  intro V _ _ F J ι z m hm1 h15m_N hHom hJF
  have h15m_h : ((15 * m : ℕ) : ℝ) ≤ cstar_h * (firstExcessScale β δ : ℝ) :=
    h15m_N.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  have h15m_p : ((15 * m : ℕ) : ℝ) ≤ cstar_p * (firstExcessScale β δ : ℝ) :=
    h15m_N.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (Nat.cast_nonneg _))
  have h15m_l : ((15 * m : ℕ) : ℝ) ≤ cstar_l * (firstExcessScale β δ : ℝ) :=
    h15m_N.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (Nat.cast_nonneg _))
  obtain ⟨hpw_6m, hrow_6m, hcell_6m⟩ := hhom_b F ι z m hm1 h15m_h hHom
  have hloc_m : ∀ (q : Site) (d : ℕ), 1 ≤ d → d ≤ m →
      boxMean β (closedCube q d) (boundaryField β (closedCube q d) (fun _ => 1)) q ≤
        C_loc * √(criticalA d) := fun q d hd1 hdm =>
    (hlocβ.1 q d hd1 ((by exact_mod_cast (by omega : d ≤ 15 * m) : (d : ℝ) ≤ ((15 * m : ℕ) : ℝ)).trans h15m_l)).2
  let K : ℝ := bandLoss F J ι z m ν₀
  let Vm := embeddedUniform ι (bandSet z m)
  have hK_ge1 : 1 ≤ K := by
    dsimp [K, bandLoss]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun j _ =>
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (Finset.sum_nonneg fun c _ =>
        div_nonneg ?_ (hA_pos m).le))
    unfold FiniteGraph.pairMeasure; rw [sub_nonneg]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (fg_pair_mono hJF a b)
        (mul_nonneg (Finset.sum_nonneg fun _ _ => by unfold uniformWeight; split_ifs <;> positivity)
          (Finset.sum_nonneg fun _ _ => by unfold uniformWeight; split_ifs <;> positivity))
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge1
  let I0 : Finset ℕ := Finset.Icc (3 * m + m / 2) (4 * m + m / 2)
  have hI0_card : I0.card = m + 1 := by dsimp [I0]; rw [Nat.card_Icc]; omega
  have hI0_pos : (0 : ℝ) < (I0.card : ℝ) := by rw [hI0_card]; positivity
  -- Helper: outer geometric family for any `j_out` outside `closedCube z (8 * m - 1)`
  let I_out (k : ℕ) : Finset ℕ :=
    if k = 0 then I0 else Finset.Icc (5 * m - m / 2 ^ k + 1) (5 * m - m / 2 ^ (k + 1))
  let I_out_far (k : ℕ) : Finset ℕ :=
    Finset.Icc (5 * m - m / 2 ^ (k + 1) - m / 2 ^ (k + 3) + 1) (5 * m - m / 2 ^ (k + 1))
  have houter_pred : ∀ (v_def j_out : V),
      (∀ y ∈ closedCube z (8 * m - 1), ι y ≠ some j_out) →
      let emb : Site → V := fun q => (ι q).getD v_def
      let S_layer (t : ℕ) : Finset Site := (closedCube z (6 * m)).filter fun q => supDist q z = t
      let D_layer (t : ℕ) : Finset V := (S_layer t).image emb
      (I0.card : ℝ)⁻¹ * ∑ t ∈ I0, posPred J (D_layer t) j_out ^ 2 ≤
        C_pred * K ^ P_pred * J.pairMeasure (fun v => if v = j_out then 1 else 0) Vm ^ 2 / criticalA m := by
    intro v_def j_out hj_out emb S_layer D_layer
    have hI0_eq : I_out 0 = I0 := if_pos rfl
    rw [← hI0_eq]
    refine band_posPred_I0_bound hPosPred hVisit hpM1 hpM_32 hpMP hpP2 hc_A hC_A hc_F hC_F
      hC_row hC_loc hjoff2 hA_pos hA_ratio F J ι β z m v_def j_out hm1 hHom hJF hloc_m
      (fun p k_hi vp hιp => hpass_row_all F J ι z p m k_hi vp hJF hm1 hιp)
      hpw_6m hrow_6m hcell_6m I_out I_out_far hI0_eq ?_ ?_
    · intro k t ht
      dsimp [I_out] at ht
      split_ifs at ht with hk0
      · have := Finset.mem_Icc.mp ht; omega
      · obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
        have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        have h2k : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk1
        have hle : m / 2 ^ k ≤ m / 2 := Nat.div_le_div_left h2k (by omega)
        refine ⟨?_, ht2.trans (Nat.sub_le _ _)⟩
        have hsub_ge : 5 * m - m / 2 ≤ 5 * m - m / 2 ^ k := Nat.sub_le_sub_left hle (5 * m)
        have h3m : 3 * m ≤ 5 * m - m / 2 := by omega
        exact h3m.trans (hsub_ge.trans ((Nat.le_succ _).trans ht1))
    · intro k hk_m
      set N_k : ℕ := m / 2 ^ (k + 1)
      have hNk16 : 16 ≤ N_k := Nat.le_div_iff_mul_le (Nat.pow_pos (by omega)) |>.mpr hk_m
      have hdiv2 : m / 2 ^ (k + 2) = N_k / 2 := by
        dsimp [N_k]; rw [pow_succ, Nat.div_div_eq_div_mul]
      have hdiv4 : m / 2 ^ (k + 4) = N_k / 8 := by
        dsimp [N_k]; rw [show k + 4 = (k + 1) + 3 by omega, pow_add, show (2 : ℕ) ^ 3 = 8 by norm_num,
          Nat.div_div_eq_div_mul]
      have hdiv3 : m / 2 ^ (k + 3) = N_k / 4 := by
        dsimp [N_k]; rw [show k + 3 = (k + 1) + 2 by omega, pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num,
          Nat.div_div_eq_div_mul]
      have hIk_card : (m : ℝ) / (2 : ℝ) ^ (k + 2) ≤ ((I_out k).card : ℝ) := by
        dsimp [I_out]; split_ifs with hk0
        · rw [hI0_card]
          have : (m : ℝ) / (2 : ℝ) ^ (k + 2) ≤ (m : ℝ) := div_le_self (Nat.cast_nonneg m)
            (by exact_mod_cast (Nat.one_le_pow (k + 2) 2 (by omega)))
          linarith [show (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : m ≤ m + 1)]
        · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
          have hdiv_prev : m / 2 ^ k = 2 * N_k + (m / 2 ^ k) % 2 := by
            have : (m / 2 ^ k) / 2 = N_k := by dsimp [N_k]; rw [pow_succ, Nat.div_div_eq_div_mul]
            rw [← this]; exact (Nat.div_add_mod _ 2).symm
          have hle_m : m / 2 ^ k ≤ m := Nat.div_le_self _ _
          have hcard_eq : (Finset.Icc (5 * m - m / 2 ^ k + 1) (5 * m - N_k)).card =
              m / 2 ^ k - N_k := by rw [Nat.card_Icc]; omega
          have hge_Nk : N_k ≤ m / 2 ^ k - N_k := by omega
          have hcast : (m : ℝ) ≤ (2 : ℝ) ^ (k + 2) * (N_k : ℝ) := by
            have hrem := Nat.div_add_mod m (2 ^ (k + 1))
            have hmlt := Nat.mod_lt m (Nat.pow_pos (show 0 < 2 by omega) (n := k + 1))
            have h2eq : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ]; ring
            have hle : m ≤ 2 ^ (k + 2) * N_k := by rw [h2eq]; dsimp [N_k] at hNk16 ⊢; nlinarith
            exact_mod_cast hle
          rw [hcard_eq]
          exact (div_le_iff₀' (by positivity)).mpr (hcast.trans (mul_le_mul_of_nonneg_left
            (by exact_mod_cast hge_Nk) (by positivity)))
      have hfar_sub : I_out_far (k + 1) ⊆ I_out (k + 1) := by
        intro s hs
        dsimp [I_out_far, I_out] at hs ⊢
        rw [Finset.mem_Icc] at hs ⊢
        rw [show k + 1 + 1 = k + 2 by omega, show k + 1 + 3 = k + 4 by omega, hdiv2, hdiv4] at hs
        rw [show k + 1 + 1 = k + 2 by omega, show m / 2 ^ (k + 1) = N_k from rfl, hdiv2]
        omega
      have hfar_ne : (I_out_far (k + 1)).Nonempty := by
        refine ⟨5 * m - N_k / 2, ?_⟩
        dsimp [I_out_far]
        rw [Finset.mem_Icc, show k + 1 + 1 = k + 2 by omega, show k + 1 + 3 = k + 4 by omega, hdiv2, hdiv4]
        have hNk_le_m : N_k ≤ m := Nat.div_le_self _ _
        omega
      have hfar_ratio : ((I_out (k + 1)).card : ℝ) ≤ 16 * ((I_out_far (k + 1)).card : ℝ) := by
        dsimp [I_out, I_out_far]
        rw [Nat.card_Icc, Nat.card_Icc, show k + 1 + 1 = k + 2 by omega,
            show k + 1 + 3 = k + 4 by omega, show m / 2 ^ (k + 1) = N_k from rfl, hdiv2, hdiv4]
        have hnat : 5 * m - N_k / 2 + 1 - (5 * m - N_k + 1) ≤
            16 * (5 * m - N_k / 2 + 1 - (5 * m - N_k / 2 - N_k / 8 + 1)) := by omega
        exact_mod_cast hnat
      have hgap : ∀ t ∈ I_out k, ∀ s ∈ I_out_far (k + 1),
          let gap : ℕ := if t ≥ s then t - s else s - t
          m / 2 ^ (k + 3) + 1 ≤ gap ∧ gap ≤ 2 * m := by
        intro t ht s hs
        dsimp [I_out, I_out_far] at ht hs
        rw [Finset.mem_Icc, show k + 1 + 1 = k + 2 by omega, show k + 1 + 3 = k + 4 by omega, hdiv2, hdiv4] at hs
        have ht_hi : t ≤ 5 * m - N_k := by
          split_ifs at ht with hk0
          · subst hk0; have := Finset.mem_Icc.mp ht; dsimp [N_k] at *; omega
          · have := Finset.mem_Icc.mp ht; exact this.2
        have ht_lo : 3 * m ≤ t := by
          split_ifs at ht with hk0
          · have := Finset.mem_Icc.mp ht; omega
          · have := Finset.mem_Icc.mp ht
            have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
            have h2k : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk1
            have hle : m / 2 ^ k ≤ m / 2 := Nat.div_le_div_left h2k (by omega)
            omega
        dsimp only
        rw [hdiv3]; split_ifs <;> omega
      have hsep_out : ∀ t ∈ I_out k, ∀ s ∈ I_out_far (k + 1),
          ∀ q ∈ S_layer t, (J.deleteVertices (D_layer s)).pair j_out (emb q) = 0 := by
        intro t ht s hs q hq
        rw [fg_pair_symm]
        have hqt : supDist q z = t := (Finset.mem_filter.mp hq).2
        have ht_lt_s : t < s := by
          have hg := (hgap t ht s hs).1
          dsimp [I_out, I_out_far] at ht hs
          rw [Finset.mem_Icc, show k + 1 + 1 = k + 2 by omega, show k + 1 + 3 = k + 4 by omega, hdiv2, hdiv4] at hs
          have ht_hi : t ≤ 5 * m - N_k := by
            split_ifs at ht with hk0
            · subst hk0; have := Finset.mem_Icc.mp ht; dsimp [N_k] at *; omega
            · exact (Finset.mem_Icc.mp ht).2
          omega
        have hs_le_5m : s ≤ 5 * m := by
          dsimp [I_out_far] at hs; exact (Finset.mem_Icc.mp hs).2.trans (Nat.sub_le _ _)
        let C_s : Finset V := (closedCube z s).image emb
        have hq_in_Cs : emb q ∈ C_s :=
          Finset.mem_image.mpr ⟨q, (mem_closedCube_iff_supDist z q s).mpr (by omega), rfl⟩
        have hj_not_Cs : j_out ∉ C_s := by
          intro hmem
          obtain ⟨y, hy_s, hy_eq⟩ := Finset.mem_image.mp hmem
          have hy8 : y ∈ closedCube z (8 * m - 1) :=
            AppA1Local261GProof.closedCube_mono z (by omega) hy_s
          have hy15 : y ∈ closedCube z (15 * m) :=
            AppA1Local261GProof.closedCube_mono z (by omega) hy_s
          have hsome := hHom.emb_some y hy15
          have hιy : ι y = some (emb y) := by
            dsimp [emb]; cases h : ι y with
            | none => simp [h] at hsome
            | some v => rfl
          exact hj_out y hy8 (hιy.trans (congrArg some hy_eq))
        have hq_not_Ds : emb q ∉ D_layer s := by
          intro hmem
          obtain ⟨w, hw_l, hw_eq⟩ := Finset.mem_image.mp hmem
          have hq15 := AppA1Local261GProof.closedCube_mono z (by omega : 6 * m ≤ 15 * m)
            (Finset.mem_filter.mp hq).1
          have hw15 := AppA1Local261GProof.closedCube_mono z (by omega : 6 * m ≤ 15 * m)
            (Finset.mem_filter.mp hw_l).1
          have hιw : ι w = some (emb w) := by
            have hsome := hHom.emb_some w hw15
            dsimp [emb]; cases h : ι w with | none => simp [h] at hsome | some _ => rfl
          have hιq : ι q = some (emb q) := by
            have hsome := hHom.emb_some q hq15
            dsimp [emb]; cases h : ι q with | none => simp [h] at hsome | some _ => rfl
          have heq := hHom.emb_inj w hw15 q hq15 (hιw.trans ((congrArg some hw_eq).trans hιq.symm))
          have hws := (Finset.mem_filter.mp hw_l).2
          rw [heq, hqt] at hws; omega
        have hj_not_Ds : j_out ∉ D_layer s := fun hmem => by
          obtain ⟨y, hy_l, hy_eq⟩ := Finset.mem_image.mp hmem
          have hy8 : y ∈ closedCube z (8 * m - 1) :=
            AppA1Local261GProof.closedCube_mono z (by omega) (Finset.mem_filter.mp hy_l).1
          have hy15 : y ∈ closedCube z (15 * m) :=
            AppA1Local261GProof.closedCube_mono z (by omega) (Finset.mem_filter.mp hy_l).1
          have hιy : ι y = some (emb y) := by
            have hsome := hHom.emb_some y hy15
            dsimp [emb]; cases h : ι y with | none => simp [h] at hsome | some _ => rfl
          exact hj_out y hy8 (hιy.trans (congrArg some hy_eq))
        exact fg_pairDeleted_eq_zero_of_sep J C_s (D_layer s) (emb q) j_out
          hq_in_Cs hj_not_Cs hq_not_Ds hj_not_Ds
          (layer_separates_inner_outer F J ι β z m s v_def hm1 (by omega) hHom hJF)
      exact ⟨hIk_card, hfar_sub, hfar_ne, hfar_ratio, hgap, hsep_out⟩
  -- Helper: inner geometric family for any `vx` with `x ∈ closedCube z m`
  let I_in (k : ℕ) : Finset ℕ :=
    if k = 0 then I0 else Finset.Icc (3 * m + m / 2 ^ (k + 1)) (3 * m + m / 2 ^ k - 1)
  let I_in_far (k : ℕ) : Finset ℕ :=
    Finset.Icc (3 * m + m / 2 ^ (k + 1)) (3 * m + m / 2 ^ (k + 1) + m / 2 ^ (k + 3) - 1)
  have hinner_pred : ∀ (x : Site) (vx : V), x ∈ closedCube z m → ι x = some vx →
      let emb : Site → V := fun q => (ι q).getD vx
      let S_layer (t : ℕ) : Finset Site := (closedCube z (6 * m)).filter fun q => supDist q z = t
      let D_layer (t : ℕ) : Finset V := (S_layer t).image emb
      (I0.card : ℝ)⁻¹ * ∑ t ∈ I0, posPred J (D_layer t) vx ^ 2 ≤
        C_pred * K ^ P_pred * J.pairMeasure (fun v => if v = vx then 1 else 0) Vm ^ 2 / criticalA m := by
    intro x vx hx hιx emb S_layer D_layer
    have hI0_eq : I_in 0 = I0 := if_pos rfl
    rw [← hI0_eq]
    refine band_posPred_I0_bound hPosPred hVisit hpM1 hpM_32 hpMP hpP2 hc_A hC_A hc_F hC_F
      hC_row hC_loc hjoff2 hA_pos hA_ratio F J ι β z m vx vx hm1 hHom hJF hloc_m
      (fun p k_hi vp hιp => hpass_row_all F J ι z p m k_hi vp hJF hm1 hιp)
      hpw_6m hrow_6m hcell_6m I_in I_in_far hI0_eq ?_ ?_
    · intro k t ht
      dsimp [I_in] at ht; split_ifs at ht with hk0
      · have := Finset.mem_Icc.mp ht; omega
      · obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
        have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        have h2k : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk1
        have hle : m / 2 ^ k ≤ m / 2 := Nat.div_le_div_left h2k (by omega)
        refine ⟨(Nat.le_add_right (3 * m) _).trans ht1, ?_⟩
        exact ht2.trans ((Nat.sub_le _ 1).trans (by omega))
    · intro k hk_m
      set N_k : ℕ := m / 2 ^ (k + 1)
      have hNk16 : 16 ≤ N_k := Nat.le_div_iff_mul_le (Nat.pow_pos (by omega)) |>.mpr hk_m
      have hdiv2 : m / 2 ^ (k + 2) = N_k / 2 := by
        dsimp [N_k]; rw [pow_succ, Nat.div_div_eq_div_mul]
      have hdiv3 : m / 2 ^ (k + 3) = N_k / 4 := by
        dsimp [N_k]; rw [show k + 3 = (k + 1) + 2 by omega, pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num,
          Nat.div_div_eq_div_mul]
      have hdiv4 : m / 2 ^ (k + 4) = N_k / 8 := by
        dsimp [N_k]; rw [show k + 4 = (k + 1) + 3 by omega, pow_add, show (2 : ℕ) ^ 3 = 8 by norm_num,
          Nat.div_div_eq_div_mul]
      have hIk_card : (m : ℝ) / (2 : ℝ) ^ (k + 2) ≤ ((I_in k).card : ℝ) := by
        dsimp [I_in]; split_ifs with hk0
        · rw [hI0_card]
          have : (m : ℝ) / (2 : ℝ) ^ (k + 2) ≤ (m : ℝ) := div_le_self (Nat.cast_nonneg m)
            (by exact_mod_cast (Nat.one_le_pow (k + 2) 2 (by omega)))
          linarith [show (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : m ≤ m + 1)]
        · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
          have hdiv_prev : m / 2 ^ k = 2 * N_k + (m / 2 ^ k) % 2 := by
            have : (m / 2 ^ k) / 2 = N_k := by dsimp [N_k]; rw [pow_succ, Nat.div_div_eq_div_mul]
            rw [← this]; exact (Nat.div_add_mod _ 2).symm
          have hcard_eq : (Finset.Icc (3 * m + N_k) (3 * m + m / 2 ^ k - 1)).card =
              m / 2 ^ k - N_k := by rw [Nat.card_Icc]; omega
          have hge_Nk : N_k ≤ m / 2 ^ k - N_k := by omega
          have hcast : (m : ℝ) ≤ (2 : ℝ) ^ (k + 2) * (N_k : ℝ) := by
            have hrem := Nat.div_add_mod m (2 ^ (k + 1))
            have hmlt := Nat.mod_lt m (Nat.pow_pos (show 0 < 2 by omega) (n := k + 1))
            have h2eq : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ]; ring
            have hle : m ≤ 2 ^ (k + 2) * N_k := by rw [h2eq]; dsimp [N_k] at hNk16 ⊢; nlinarith
            exact_mod_cast hle
          rw [hcard_eq]
          exact (div_le_iff₀' (by positivity)).mpr (hcast.trans (mul_le_mul_of_nonneg_left
            (by exact_mod_cast hge_Nk) (by positivity)))
      have hfar_sub : I_in_far (k + 1) ⊆ I_in (k + 1) := by
        intro s hs
        dsimp [I_in_far, I_in] at hs ⊢
        rw [Finset.mem_Icc] at hs ⊢
        rw [show k + 1 + 1 = k + 2 by omega, show k + 1 + 3 = k + 4 by omega, hdiv2, hdiv4] at hs
        rw [show k + 1 + 1 = k + 2 by omega, show m / 2 ^ (k + 1) = N_k from rfl, hdiv2]
        omega
      have hfar_ne : (I_in_far (k + 1)).Nonempty := by
        refine ⟨3 * m + N_k / 2, ?_⟩
        dsimp [I_in_far]
        rw [Finset.mem_Icc, show k + 1 + 1 = k + 2 by omega, show k + 1 + 3 = k + 4 by omega, hdiv2, hdiv4]
        omega
      have hfar_ratio : ((I_in (k + 1)).card : ℝ) ≤ 16 * ((I_in_far (k + 1)).card : ℝ) := by
        dsimp [I_in, I_in_far]
        rw [Nat.card_Icc, Nat.card_Icc, show k + 1 + 1 = k + 2 by omega,
            show k + 1 + 3 = k + 4 by omega, show m / 2 ^ (k + 1) = N_k from rfl, hdiv2, hdiv4]
        have hnat : 3 * m + N_k - 1 + 1 - (3 * m + N_k / 2) ≤
            16 * (3 * m + N_k / 2 + N_k / 8 - 1 + 1 - (3 * m + N_k / 2)) := by omega
        exact_mod_cast hnat
      have hgap : ∀ t ∈ I_in k, ∀ s ∈ I_in_far (k + 1),
          let gap : ℕ := if t ≥ s then t - s else s - t
          m / 2 ^ (k + 3) + 1 ≤ gap ∧ gap ≤ 2 * m := by
        intro t ht s hs
        dsimp [I_in, I_in_far] at ht hs
        rw [Finset.mem_Icc, show k + 1 + 1 = k + 2 by omega, show k + 1 + 3 = k + 4 by omega, hdiv2, hdiv4] at hs
        have ht_lo : 3 * m + N_k ≤ t := by
          split_ifs at ht with hk0
          · subst hk0; have := Finset.mem_Icc.mp ht; dsimp [N_k] at *; omega
          · exact (Finset.mem_Icc.mp ht).1
        have ht_hi : t ≤ 5 * m := by
          split_ifs at ht with hk0
          · have := Finset.mem_Icc.mp ht; omega
          · have := Finset.mem_Icc.mp ht
            have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
            have h2k : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk1
            have hle : m / 2 ^ k ≤ m / 2 := Nat.div_le_div_left h2k (by omega)
            omega
        dsimp only
        rw [hdiv3]; split_ifs <;> omega
      have hsep_in : ∀ t ∈ I_in k, ∀ s ∈ I_in_far (k + 1),
          ∀ q ∈ S_layer t, (J.deleteVertices (D_layer s)).pair vx (emb q) = 0 := by
        intro t ht s hs q hq
        have hqt : supDist q z = t := (Finset.mem_filter.mp hq).2
        have hs_lt_t : s < t := by
          dsimp [I_in, I_in_far] at ht hs
          rw [Finset.mem_Icc, show k + 1 + 1 = k + 2 by omega, show k + 1 + 3 = k + 4 by omega, hdiv2, hdiv4] at hs
          have ht_lo : 3 * m + N_k ≤ t := by
            split_ifs at ht with hk0
            · subst hk0; have := Finset.mem_Icc.mp ht; dsimp [N_k] at *; omega
            · exact (Finset.mem_Icc.mp ht).1
          omega
        have hs_ge_3m : 3 * m ≤ s := by
          dsimp [I_in_far] at hs
          exact (Nat.le_add_right (3 * m) _).trans (Finset.mem_Icc.mp hs).1
        have hs_le_5m : s ≤ 5 * m := by
          dsimp [I_in_far] at hs
          rw [Finset.mem_Icc, show k + 1 + 1 = k + 2 by omega, show k + 1 + 3 = k + 4 by omega, hdiv2, hdiv4] at hs
          have : N_k ≤ m := Nat.div_le_self _ _; omega
        let C_s : Finset V := (closedCube z s).image emb
        have hx15 : x ∈ closedCube z (15 * m) := AppA1Local261GProof.closedCube_mono z (by omega) hx
        have hemb_x : emb x = vx := by
          dsimp [emb]; rw [hιx]; rfl
        have hvx_in_Cs : vx ∈ C_s :=
          Finset.mem_image.mpr ⟨x, AppA1Local261GProof.closedCube_mono z (by omega) hx, hemb_x⟩
        have hq_not_Cs : emb q ∉ C_s := by
          intro hmem
          obtain ⟨w, hw_s, hw_eq⟩ := Finset.mem_image.mp hmem
          have hq15 := AppA1Local261GProof.closedCube_mono z (by omega : 6 * m ≤ 15 * m)
            (Finset.mem_filter.mp hq).1
          have hw15 := AppA1Local261GProof.closedCube_mono z (by omega : s ≤ 15 * m) hw_s
          have hιw : ι w = some (emb w) := by
            have hsome := hHom.emb_some w hw15
            dsimp [emb]; cases h : ι w with | none => simp [h] at hsome | some _ => rfl
          have hιq : ι q = some (emb q) := by
            have hsome := hHom.emb_some q hq15
            dsimp [emb]; cases h : ι q with | none => simp [h] at hsome | some _ => rfl
          have heq := hHom.emb_inj w hw15 q hq15 (hιw.trans ((congrArg some hw_eq).trans hιq.symm))
          have hws := (mem_closedCube_iff_supDist z w s).mp hw_s
          rw [heq, hqt] at hws; omega
        have hvx_not_Ds : vx ∉ D_layer s := by
          intro hmem
          obtain ⟨w, hw_l, hw_eq⟩ := Finset.mem_image.mp hmem
          have hw15 := AppA1Local261GProof.closedCube_mono z (by omega : 6 * m ≤ 15 * m)
            (Finset.mem_filter.mp hw_l).1
          have hιw : ι w = some (emb w) := by
            have hsome := hHom.emb_some w hw15
            dsimp [emb]; cases h : ι w with | none => simp [h] at hsome | some _ => rfl
          have heq := hHom.emb_inj w hw15 x hx15 (hιw.trans ((congrArg some hw_eq).trans hιx.symm))
          have hws := (Finset.mem_filter.mp hw_l).2
          have hxm := (mem_closedCube_iff_supDist z x m).mp hx
          rw [heq] at hws; omega
        have hq_not_Ds : emb q ∉ D_layer s := fun hmem =>
          hq_not_Cs (Finset.image_subset_image (fun w hw =>
            (mem_closedCube_iff_supDist z w s).mpr (Finset.mem_filter.mp hw).2.le) hmem)
        exact fg_pairDeleted_eq_zero_of_sep J C_s (D_layer s) vx (emb q)
          hvx_in_Cs hq_not_Cs hvx_not_Ds hq_not_Ds
          (layer_separates_inner_outer F J ι β z m s vx hm1 (by omega) hHom hJF)
      exact ⟨hIk_card, hfar_sub, hfar_ne, hfar_ratio, hgap, hsep_in⟩
  refine ⟨?_, ?_⟩
  · -- **(a) Band-cut inequality:** average `J.pair vx j ≤ 2 * posPred J D_t vx * posPred J D_t j` over `I0`!
    intro x vx j hx hιx hj_out
    let emb : Site → V := fun q => (ι q).getD vx
    let S_layer (t : ℕ) : Finset Site := (closedCube z (6 * m)).filter fun q => supDist q z = t
    let D_layer (t : ℕ) : Finset V := (S_layer t).image emb
    have hpt_t : ∀ t ∈ I0, J.pair vx j ≤ 2 * posPred J (D_layer t) vx * posPred J (D_layer t) j := by
      intro t ht
      have ht_bd := Finset.mem_Icc.mp ht
      let C_t : Finset V := (closedCube z t).image emb
      have hx15 : x ∈ closedCube z (15 * m) := AppA1Local261GProof.closedCube_mono z (by omega) hx
      have hvx_in_Ct : vx ∈ C_t :=
        Finset.mem_image.mpr ⟨x, AppA1Local261GProof.closedCube_mono z (by omega) hx, by dsimp [emb]; rw [hιx]; rfl⟩
      have hj_not_Ct : j ∉ C_t := fun hmem => by
        obtain ⟨y, hy_t, hy_eq⟩ := Finset.mem_image.mp hmem
        have hy8 : y ∈ closedCube z (8 * m - 1) := AppA1Local261GProof.closedCube_mono z (by omega) hy_t
        have hy15 : y ∈ closedCube z (15 * m) := AppA1Local261GProof.closedCube_mono z (by omega) hy_t
        have hιy : ι y = some (emb y) := by
          have hsome := hHom.emb_some y hy15
          dsimp [emb]; cases h : ι y with | none => simp [h] at hsome | some _ => rfl
        exact hj_out y hy8 (hιy.trans (congrArg some hy_eq))
      have hvx_not_Dt : vx ∉ D_layer t := fun hmem => by
        obtain ⟨w, hw_l, hw_eq⟩ := Finset.mem_image.mp hmem
        have hw15 := AppA1Local261GProof.closedCube_mono z (by omega : 6 * m ≤ 15 * m) (Finset.mem_filter.mp hw_l).1
        have hιw : ι w = some (emb w) := by
          have hsome := hHom.emb_some w hw15
          dsimp [emb]; cases h : ι w with | none => simp [h] at hsome | some _ => rfl
        have heq := hHom.emb_inj w hw15 x hx15 (hιw.trans ((congrArg some hw_eq).trans hιx.symm))
        have hwt := (Finset.mem_filter.mp hw_l).2
        have hxm := (mem_closedCube_iff_supDist z x m).mp hx
        rw [heq] at hwt; omega
      have hj_not_Dt : j ∉ D_layer t := fun hmem =>
        hj_not_Ct (Finset.image_subset_image (fun w hw =>
          (mem_closedCube_iff_supDist z w t).mpr (Finset.mem_filter.mp hw).2.le) hmem)
      have hdel0 : (J.deleteVertices (D_layer t)).pair vx j = 0 :=
        fg_pairDeleted_eq_zero_of_sep J C_t (D_layer t) vx j hvx_in_Ct hj_not_Ct hvx_not_Dt hj_not_Dt
          (layer_separates_inner_outer F J ι β z m t vx hm1 (by omega) hHom hJF)
      have hpp := hPosPred J (D_layer t) vx j
      linarith
    -- Average over `I0` and apply Cauchy–Schwarz!
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq I0
      (fun t => posPred J (D_layer t) vx) (fun t => posPred J (D_layer t) j)
    have hsum_le : (I0.card : ℝ) * J.pair vx j ≤
        2 * ∑ t ∈ I0, posPred J (D_layer t) vx * posPred J (D_layer t) j := by
      calc (I0.card : ℝ) * J.pair vx j
          = ∑ _t ∈ I0, J.pair vx j := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ t ∈ I0, (2 * posPred J (D_layer t) vx * posPred J (D_layer t) j) := Finset.sum_le_sum hpt_t
        _ = 2 * ∑ t ∈ I0, posPred J (D_layer t) vx * posPred J (D_layer t) j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    have havg_cs : J.pair vx j ^ 2 ≤
        4 * ((I0.card : ℝ)⁻¹ * ∑ t ∈ I0, posPred J (D_layer t) vx ^ 2) *
            ((I0.card : ℝ)⁻¹ * ∑ t ∈ I0, posPred J (D_layer t) j ^ 2) := by
      have h1 : J.pair vx j ≤ 2 * ((I0.card : ℝ)⁻¹ * ∑ t ∈ I0, posPred J (D_layer t) vx * posPred J (D_layer t) j) := by
        have := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hI0_pos.le)
        rw [inv_mul_cancel_left₀ hI0_pos.ne'] at this; linarith
      have hsq := pow_le_pow_left₀ (fg_pair_nonneg J vx j) h1 2
      calc J.pair vx j ^ 2
          ≤ (2 * ((I0.card : ℝ)⁻¹ * ∑ t ∈ I0, posPred J (D_layer t) vx * posPred J (D_layer t) j)) ^ 2 := hsq
        _ = 4 * ((I0.card : ℝ)⁻¹) ^ 2 * (∑ t ∈ I0, posPred J (D_layer t) vx * posPred J (D_layer t) j) ^ 2 := by ring
        _ ≤ 4 * ((I0.card : ℝ)⁻¹) ^ 2 *
              ((∑ t ∈ I0, posPred J (D_layer t) vx ^ 2) * (∑ t ∈ I0, posPred J (D_layer t) j ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = _ := by ring
    have hP_vx := hinner_pred x vx hx hιx
    have hP_j := houter_pred vx j hj_out
    have hKP : K ^ P_pred ≤ K ^ P' := Real.rpow_le_rpow_of_exponent_le hK_ge1 (le_max_left _ _)
    have hVm_nn : ∀ w, 0 ≤ Vm w := fun w =>
      Finset.sum_nonneg fun _ _ => by unfold uniformWeight; split_ifs <;> positivity
    have h_vx_nn : 0 ≤ J.pairMeasure (fun v => if v = vx then 1 else 0) Vm := by
      unfold FiniteGraph.pairMeasure
      exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ if a = vx then 1 else 0 by split_ifs <;> norm_num) (hVm_nn b))
          (fg_pair_nonneg J a b)
    have h_j_nn : 0 ≤ J.pairMeasure (fun v => if v = j then 1 else 0) Vm := by
      unfold FiniteGraph.pairMeasure
      exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ if a = j then 1 else 0 by split_ifs <;> norm_num) (hVm_nn b))
          (fg_pair_nonneg J a b)
    have hAm_nn : 0 ≤ criticalA m := (hA_pos m).le
    have hsq_final : J.pair vx j ^ 2 ≤
        (2 * C_pred * K ^ P_pred *
          J.pairMeasure (fun v => if v = vx then 1 else 0) Vm *
          J.pairMeasure (fun v => if v = j then 1 else 0) Vm / criticalA m) ^ 2 := by
      calc J.pair vx j ^ 2
          ≤ 4 * (C_pred * K ^ P_pred * J.pairMeasure (fun v => if v = vx then 1 else 0) Vm ^ 2 / criticalA m) *
                (C_pred * K ^ P_pred * J.pairMeasure (fun v => if v = j then 1 else 0) Vm ^ 2 / criticalA m) :=
            havg_cs.trans (mul_le_mul (mul_le_mul_of_nonneg_left hP_vx (by norm_num)) hP_j
              (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity))
        _ = _ := by ring
    have hlin := Real.le_sqrt_of_sq_le hsq_final
    rw [Real.sqrt_sq (by positivity)] at hlin
    have h2Cp : 2 * C_pred ≤ C_band := (le_max_left _ _).trans (le_max_right _ _)
    calc J.pair vx j
        ≤ 2 * C_pred * K ^ P_pred *
            J.pairMeasure (fun v => if v = vx then 1 else 0) Vm *
            J.pairMeasure (fun v => if v = j then 1 else 0) Vm / criticalA m := hlin
      _ ≤ C_band * K ^ P' *
            J.pairMeasure (fun v => if v = vx then 1 else 0) Vm *
            J.pairMeasure (fun v => if v = j then 1 else 0) Vm / criticalA m := by
          refine div_le_div_of_nonneg_right ?_ (hA_pos m).le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul h2Cp hKP (by positivity) (by linarith)) h_vx_nn) h_j_nn
  · -- **(b) Subgraph pin inequality:** Markov pick `t* ∈ I0` + subcube decomposition + `dss_wired_pin_bound` + `lem_rj_confine`!
    intro P_set j hP_ne hP_in hj_out
    obtain ⟨p0, hp0⟩ := hP_ne
    let emb : Site → V := fun q => (ι q).getD p0
    let S_layer (t : ℕ) : Finset Site := (closedCube z (6 * m)).filter fun q => supDist q z = t
    let D_layer (t : ℕ) : Finset V := (S_layer t).image emb
    let h_j : ℝ := J.pairMeasure (fun v => if v = j then 1 else 0) Vm
    have hVm_nn : ∀ w, 0 ≤ Vm w := fun w =>
      Finset.sum_nonneg fun _ _ => by unfold uniformWeight; split_ifs <;> positivity
    have hhj_nn : 0 ≤ h_j := by
      dsimp [h_j, FiniteGraph.pairMeasure]
      exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (mul_nonneg (by split_ifs <;> norm_num) (hVm_nn b)) (fg_pair_nonneg J a b)
    -- Step 1: Pick `t* ∈ I0` by Markov so BOTH `recEnergy^2 ≤ 4 C_rec K / A_m` AND `posPred^2 ≤ 4 C_pred K^{P_pred} h_j^2 / A_m`
    have hrec_avg : (I0.card : ℝ)⁻¹ * ∑ t ∈ I0, recEnergy J (D_layer t) ^ 2 ≤ C_rec * K / criticalA m :=
      layer_recEnergy_I0_avg_le hpM1 hpM_32 hc_A hc_F hC_F hC_row hjoff2 hA_pos hA_ratio
        F J ι β z m p0 hm1 hHom hJF
        (fun p k_hi vp hιp => hpass_row_all F J ι z p m k_hi vp hJF hm1 hιp)
        hpw_6m hrow_6m hcell_6m
    have hpred_avg : (I0.card : ℝ)⁻¹ * ∑ t ∈ I0, posPred J (D_layer t) j ^ 2 ≤
        C_pred * K ^ P_pred * h_j ^ 2 / criticalA m := houter_pred p0 j hj_out
    let A_rec : ℝ := C_rec * K / criticalA m
    let A_pred : ℝ := C_pred * K ^ P_pred * h_j ^ 2 / criticalA m
    have hArec_pos : 0 < A_rec := div_pos (mul_pos hCrec_pos hK_pos) (hA_pos m)
    have hApred_nn : 0 ≤ A_pred := by
      have hAm_nn : 0 ≤ criticalA m := (hA_pos m).le
      dsimp [A_pred]; positivity
    -- Existence of good `t* ∈ I0`
    have hex_t : ∃ t ∈ I0, recEnergy J (D_layer t) ^ 2 ≤ 4 * A_rec ∧
        posPred J (D_layer t) j ^ 2 ≤ 4 * A_pred := by
      by_contra hnone; push Not at hnone
      by_cases hAp0 : A_pred = 0
      · -- If `A_pred = 0`, then `posPred J (D_layer t) j = 0` for all `t ∈ I0`!
        have hpred0 : ∀ t ∈ I0, posPred J (D_layer t) j ^ 2 = 0 := by
          have hsum0 : ∑ t ∈ I0, posPred J (D_layer t) j ^ 2 ≤ 0 := by
            have hpred_avg' : (I0.card : ℝ)⁻¹ * ∑ t ∈ I0, posPred J (D_layer t) j ^ 2 ≤ A_pred := hpred_avg
            rw [hAp0] at hpred_avg'
            have := mul_le_mul_of_nonneg_left hpred_avg' hI0_pos.le
            rwa [mul_inv_cancel_left₀ hI0_pos.ne', mul_zero] at this
          have hge0 : ∀ t ∈ I0, 0 ≤ posPred J (D_layer t) j ^ 2 := fun _ _ => sq_nonneg _
          exact fun t ht => le_antisymm ((Finset.single_le_sum hge0 ht).trans hsum0) (sq_nonneg _)
        have hsum_gt : (I0.card : ℝ) * (4 * A_rec) < ∑ t ∈ I0, recEnergy J (D_layer t) ^ 2 := by
          have hI0_ne : I0.Nonempty := ⟨3 * m + m / 2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
          calc (I0.card : ℝ) * (4 * A_rec)
              = ∑ _t ∈ I0, (4 * A_rec) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ < ∑ t ∈ I0, recEnergy J (D_layer t) ^ 2 :=
                Finset.sum_lt_sum_of_nonempty hI0_ne fun t ht => by
                  by_contra hle; push Not at hle
                  have hbad := hnone t ht hle
                  rw [hpred0 t ht, hAp0, mul_zero] at hbad; linarith
        have h1 := mul_le_mul_of_nonneg_left hrec_avg hI0_pos.le
        rw [mul_inv_cancel_left₀ hI0_pos.ne'] at h1
        have : (I0.card : ℝ) * (4 * A_rec) < (I0.card : ℝ) * A_rec := hsum_gt.trans_le h1
        have : 4 * A_rec < A_rec := lt_of_mul_lt_mul_left this hI0_pos.le
        linarith
      · have hAp_pos : 0 < A_pred := lt_of_le_of_ne hApred_nn (Ne.symm hAp0)
        have hsum_comb : ∑ t ∈ I0, (recEnergy J (D_layer t) ^ 2 / (4 * A_rec) +
            posPred J (D_layer t) j ^ 2 / (4 * A_pred)) ≤ (1 / 2 : ℝ) * (I0.card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
          have h1 : ∑ t ∈ I0, recEnergy J (D_layer t) ^ 2 ≤ (I0.card : ℝ) * A_rec := by
            have := mul_le_mul_of_nonneg_left hrec_avg hI0_pos.le
            rwa [mul_inv_cancel_left₀ hI0_pos.ne'] at this
          have h2 : ∑ t ∈ I0, posPred J (D_layer t) j ^ 2 ≤ (I0.card : ℝ) * A_pred := by
            have := mul_le_mul_of_nonneg_left hpred_avg hI0_pos.le
            rwa [mul_inv_cancel_left₀ hI0_pos.ne'] at this
          have h1' : (∑ t ∈ I0, recEnergy J (D_layer t) ^ 2) / (4 * A_rec) ≤ (1 / 4 : ℝ) * (I0.card : ℝ) := by
            rw [div_le_iff₀ (by positivity)]; linarith
          have h2' : (∑ t ∈ I0, posPred J (D_layer t) j ^ 2) / (4 * A_pred) ≤ (1 / 4 : ℝ) * (I0.card : ℝ) := by
            rw [div_le_iff₀ (by positivity)]; linarith
          linarith
        have hsum_gt : (I0.card : ℝ) < ∑ t ∈ I0, (recEnergy J (D_layer t) ^ 2 / (4 * A_rec) +
            posPred J (D_layer t) j ^ 2 / (4 * A_pred)) := by
          have hI0_ne : I0.Nonempty := ⟨3 * m + m / 2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
          calc (I0.card : ℝ) = ∑ _t ∈ I0, (1 : ℝ) := by simp
            _ < ∑ t ∈ I0, (recEnergy J (D_layer t) ^ 2 / (4 * A_rec) +
                  posPred J (D_layer t) j ^ 2 / (4 * A_pred)) :=
                Finset.sum_lt_sum_of_nonempty hI0_ne fun t ht => by
                  by_cases h1 : recEnergy J (D_layer t) ^ 2 ≤ 4 * A_rec
                  · have h2 := hnone t ht h1
                    have hgt1 : 1 < posPred J (D_layer t) j ^ 2 / (4 * A_pred) :=
                      (one_lt_div (by positivity)).mpr h2
                    have hnn : 0 ≤ recEnergy J (D_layer t) ^ 2 / (4 * A_rec) := by positivity
                    linarith
                  · push Not at h1
                    have hgt1 : 1 < recEnergy J (D_layer t) ^ 2 / (4 * A_rec) :=
                      (one_lt_div (by positivity)).mpr h1
                    have hnn : 0 ≤ posPred J (D_layer t) j ^ 2 / (4 * A_pred) := by positivity
                    linarith
        linarith
    obtain ⟨tstar, htstar_I0, htstar_rec, htstar_pred⟩ := hex_t
    have htstar_bd := Finset.mem_Icc.mp htstar_I0
    -- Define real subdivision parameter `D_real := D_0 * K ^ (1 / pMinus)`
    let D_real : ℝ := D_0 * K ^ (1 / pMinus)
    have hDreal_ge1 : 1 ≤ D_real := by
      have : 1 ≤ K ^ (1 / pMinus) := Real.one_le_rpow hK_ge1 (by positivity)
      dsimp [D_real]; nlinarith
    let C_t : Finset V := (closedCube z tstar).image emb
    have hemb_eq : ∀ q ∈ closedCube z (15 * m), ι q = some (emb q) := fun q hq => by
      have hsome := hHom.emb_some q hq
      dsimp [emb]; cases h : ι q with | none => simp [h] at hsome | some _ => rfl
    have hsep_t : ∀ a ∈ C_t, a ∉ D_layer tstar → ∀ b, b ∉ C_t → J.J a b = 0 :=
      layer_separates_inner_outer F J ι β z m tstar p0 hm1 (by omega) hHom hJF
    have hj_not_Ct : j ∉ C_t := fun hmem => by
      obtain ⟨y, hy_t, hy_eq⟩ := Finset.mem_image.mp hmem
      have hy8 : y ∈ closedCube z (8 * m - 1) := AppA1Local261GProof.closedCube_mono z (by omega) hy_t
      have hy15 : y ∈ closedCube z (15 * m) := AppA1Local261GProof.closedCube_mono z (by omega) hy_t
      exact hj_out y hy8 ((hemb_eq y hy15).trans (congrArg some hy_eq))
    have hj_not_Dt : j ∉ D_layer tstar := fun hmem =>
      hj_not_Ct (Finset.image_subset_image (fun w hw =>
        (mem_closedCube_iff_supDist z w tstar).mpr (Finset.mem_filter.mp hw).2.le) hmem)
    -- Split by whether `m < 2 * D_real * C_sep_s` (small `m`) or `2 * D_real * C_sep_s ≤ m` (large `m`)
    by_cases hm_small_pin : (m : ℝ) < 2 * D_real * C_sep_s
    · -- Small `m`: `J.condMeanOnConst P_set true σ_j ≤ J.condMeanOnConst D_{t*} true σ_j ≤ |D_{t*}| * |bandSet| * h_j`
      have hP_sub_Ct : P_set ⊆ C_t := fun p hp => by
        obtain ⟨x, hx, hιx⟩ := hP_in p hp
        have hx15 := AppA1Local261GProof.closedCube_mono z (by omega : m ≤ 15 * m) hx
        exact Finset.mem_image.mpr ⟨x, AppA1Local261GProof.closedCube_mono z (by omega) hx,
          Option.some.inj ((hemb_eq x hx15).symm.trans hιx)⟩
      have hsep_le := fg_condMeanOnConst_sep_le J C_t (D_layer tstar) P_set j hP_sub_Ct hj_not_Ct hsep_t
      have hbi : (D_layer tstar).biUnion (fun v => ({v} : Finset V)) = D_layer tstar := by ext v; simp
      have hsum_s : J.condMeanOnConst (D_layer tstar) true (fun σ => spin (σ j)) ≤
          ∑ v ∈ D_layer tstar, J.pair v j := by
        calc J.condMeanOnConst (D_layer tstar) true (fun σ => spin (σ j))
            = J.condMeanOnConst ((D_layer tstar).biUnion (fun v => ({v} : Finset V))) true
                (fun σ => spin (σ j)) := by rw [hbi]
          _ ≤ ∑ v ∈ D_layer tstar, J.condMeanOnConst {v} true (fun σ => spin (σ j)) :=
              dss_condMeanOnConst_biUnion_le J (D_layer tstar) (fun v => {v}) j
          _ = ∑ v ∈ D_layer tstar, J.pair v j :=
              Finset.sum_congr rfl fun v _ => fg_condMeanOnConst_singleton J v j
      have hband_card_le : (bandSet z m).card ≤ (13 * m) ^ 3 := by
        have h1 : (bandSet z m).card ≤ (closedCube z (6 * m)).card := Finset.card_le_card Finset.sdiff_subset
        rw [card_closedCube_eq] at h1; exact h1.trans (Nat.pow_le_pow_left (by omega) 3)
      have hD_card_le : (D_layer tstar).card ≤ (13 * m) ^ 3 := by
        calc (D_layer tstar).card ≤ (S_layer tstar).card := Finset.card_image_le
          _ ≤ (closedCube z (6 * m)).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = (2 * (6 * m) + 1) ^ 3 := card_closedCube_eq z (6 * m)
          _ ≤ (13 * m) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have hpair_hi : ∀ v ∈ D_layer tstar, J.pair v j ≤ ((13 * m : ℕ) : ℝ) ^ 3 * h_j := by
        intro v hv
        rw [fg_pair_symm]
        obtain ⟨q, hq_l, rfl⟩ := Finset.mem_image.mp hv
        have hqt : supDist q z = tstar := (Finset.mem_filter.mp hq_l).2
        have hq_band : q ∈ bandSet z m := by
          unfold bandSet; rw [Finset.mem_sdiff, mem_closedCube_iff_supDist]
          refine ⟨by omega, fun hopen => ?_⟩
          unfold openCube at hopen; rw [Fintype.mem_piFinset] at hopen
          have hlt : supDist q z < 2 * m := by
            unfold supDist supNorm
            have hbot : (⊥ : ℕ) < 2 * m := by change (0 : ℕ) < 2 * m; omega
            rw [Finset.sup_lt_iff hbot]
            intro idx _; have := Finset.mem_Ioo.mp (hopen idx)
            have hsub : (q - z) idx = q idx - z idx := rfl
            rw [hsub]; omega
          omega
        have hVm_ge : (((13 * m : ℕ) : ℝ) ^ 3)⁻¹ ≤ Vm (emb q) := by
          dsimp [Vm]; unfold embeddedUniform embeddedWeight
          have hsing := Finset.single_le_sum
            (f := fun y => if ι y = some (emb q) then uniformWeight (bandSet z m) y else 0)
            (fun y _ => by unfold uniformWeight; split_ifs <;> positivity) hq_band
          rw [hemb_eq q (AppA1Local261GProof.closedCube_mono z (by omega : 6 * m ≤ 15 * m)
            (Finset.mem_filter.mp hq_l).1), if_pos rfl] at hsing
          unfold uniformWeight at hsing; rw [if_pos hq_band] at hsing
          have hpos_b : (0 : ℝ) < ((bandSet z m).card : ℝ) :=
            Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨q, hq_band⟩)
          exact (inv_anti₀ hpos_b (by exact_mod_cast hband_card_le)).trans hsing
        have hhj_ge : Vm (emb q) * J.pair j (emb q) ≤ h_j := by
          dsimp [h_j, FiniteGraph.pairMeasure]
          rw [Finset.sum_eq_single j (fun a _ ha => by simp [ha])
            (fun h => absurd (Finset.mem_univ j) h)]
          simp only [↓reduceIte, one_mul]
          exact Finset.single_le_sum (f := fun b => Vm b * J.pair j b)
            (fun b _ => mul_nonneg (hVm_nn b) (fg_pair_nonneg J j b)) (Finset.mem_univ (emb q))
        have hmul := (mul_le_mul_of_nonneg_right hVm_ge (fg_pair_nonneg J j (emb q))).trans hhj_ge
        have hpos3 : (0 : ℝ) < ((13 * m : ℕ) : ℝ) ^ 3 := by positivity
        have h2 := mul_le_mul_of_nonneg_left hmul hpos3.le
        rw [← mul_assoc, mul_inv_cancel₀ hpos3.ne', one_mul] at h2
        exact h2
      have h1_le_sqrt : (1 : ℝ) ≤ √(criticalA 1 / c_A) / √(criticalA m) := by
        rw [one_le_div (Real.sqrt_pos.mpr (hA_pos m))]
        refine Real.sqrt_le_sqrt ?_
        have hrat := (hA_ratio 1 m le_rfl hm1).1
        have hge1 : (1 : ℝ) ≤ (m : ℝ) / ((1 : ℕ) : ℝ) := by simp; exact_mod_cast hm1
        have hca : c_A * criticalA m ≤ criticalA 1 :=
          (le_div_iff₀ (hA_pos m)).mp
            ((le_mul_of_one_le_right hc_A.le (Real.one_le_rpow hge1 (by linarith))).trans hrat)
        exact (le_div_iff₀ hc_A).mpr (by linarith)
      have hm6 : (m : ℝ) ^ 6 ≤ (4 * D_0 * C_sep_s) ^ 6 * K ^ P' := by
        have hm_le : (m : ℝ) ≤ (4 * D_0 * C_sep_s) * K ^ (1 / pMinus) := by
          dsimp [D_real] at hm_small_pin; linarith [show (0 : ℝ) ≤ D_0 * K ^ (1 / pMinus) * C_sep_s by positivity]
        have hpow := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 6
        rw [mul_pow, ← Real.rpow_natCast (K ^ (1 / pMinus)) 6, ← Real.rpow_mul hK_pos.le] at hpow
        have hK_le : K ^ (1 / pMinus * (6 : ℕ)) ≤ K ^ P' := by
          refine Real.rpow_le_rpow_of_exponent_le hK_ge1 ?_
          rw [show (1 / pMinus * ((6 : ℕ) : ℝ)) = 6 / pMinus by push_cast; ring]
          exact (le_max_left _ _).trans (le_max_right _ _)
        exact hpow.trans (mul_le_mul_of_nonneg_left hK_le (by positivity))
      have hCsmall : C_pin_small ≤ C_band :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      calc J.condMeanOnConst P_set true (fun σ => spin (σ j))
          ≤ ∑ v ∈ D_layer tstar, J.pair v j := hsep_le.trans hsum_s
        _ ≤ ∑ _v ∈ D_layer tstar, (((13 * m : ℕ) : ℝ) ^ 3 * h_j) := Finset.sum_le_sum hpair_hi
        _ = ((D_layer tstar).card : ℝ) * (((13 * m : ℕ) : ℝ) ^ 3 * h_j) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (((13 * m : ℕ) : ℝ) ^ 3) * (((13 * m : ℕ) : ℝ) ^ 3 * h_j) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hD_card_le) (by positivity)
        _ = (13 : ℝ) ^ 6 * (m : ℝ) ^ 6 * h_j * 1 := by push_cast; ring
        _ ≤ (13 : ℝ) ^ 6 * ((4 * D_0 * C_sep_s) ^ 6 * K ^ P') * h_j *
              (√(criticalA 1 / c_A) / √(criticalA m)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hm6 (by positivity)) hhj_nn) h1_le_sqrt zero_le_one (by positivity)
        _ = C_pin_small * K ^ P' * h_j / √(criticalA m) := by dsimp [C_pin_small]; ring
        _ ≤ C_band * K ^ P' * h_j / √(criticalA m) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCsmall (by positivity)) hhj_nn)
              (Real.sqrt_nonneg _)
    · -- Large `m ≥ 2 * D_real * C_sep_s`: subdivide `closedCube z m` into subcubes of radius `s`!
      push Not at hm_small_pin
      let s : ℕ := ⌊(m : ℝ) / (2 * D_real * C_sep_s)⌋₊
      have hs1 : 1 ≤ s := Nat.le_floor (by simpa using (one_le_div (by positivity)).mpr hm_small_pin)
      have hs_le_real : (s : ℝ) ≤ (m : ℝ) / (2 * D_real * C_sep_s) := Nat.floor_le (by positivity)
      have hs_ge_real : (m : ℝ) / (4 * D_real * C_sep_s) ≤ (s : ℝ) := by
        have hlt : (m : ℝ) / (2 * D_real * C_sep_s) < (s : ℝ) + 1 := Nat.lt_floor_add_one _
        have hs_ge1_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
        have h2x : (m : ℝ) / (2 * D_real * C_sep_s) = 2 * ((m : ℝ) / (4 * D_real * C_sep_s)) := by ring
        linarith
      have hCsep_s_le : C_sep_s * (s : ℝ) ≤ (m : ℝ) := by
        have h1 := (le_div_iff₀ (by positivity : 0 < 2 * D_real * C_sep_s)).mp hs_le_real
        have h2 : C_sep_s * (s : ℝ) ≤ (s : ℝ) * (2 * D_real * C_sep_s) := by
          have : (1 : ℝ) ≤ 2 * D_real := by linarith
          calc C_sep_s * (s : ℝ) = (s : ℝ) * (1 * C_sep_s) := by ring
            _ ≤ (s : ℝ) * (2 * D_real * C_sep_s) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (by linarith)) (Nat.cast_nonneg s)
        exact h2.trans h1
      have hs_le_m : s ≤ m := by
        have : (s : ℝ) ≤ (m : ℝ) :=
          (le_mul_of_one_le_left (Nat.cast_nonneg s) hCsep1).trans hCsep_s_le
        exact_mod_cast this
      -- Cover `closedCube z m` by subcubes `closedCube w s` centered on a grid of step `s` in `closedCube z m`
      let k_grid : ℕ := m / s + 1
      let idx_grid : Finset (Fin 3 → ℤ) :=
        Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(k_grid : ℤ)) (k_grid : ℤ)
      let center (c : Fin 3 → ℤ) : Site := fun i =>
        max (z i - (m : ℤ)) (min (z i + (m : ℤ)) (z i + c i * (s : ℤ)))
      have hcenter_in : ∀ c, center c ∈ closedCube z m := fun c => by
        rw [mem_closedCube_iff_supDist]; unfold supDist supNorm
        refine Finset.sup_le fun i _ => ?_
        change (center c i - z i).natAbs ≤ m
        dsimp [center]; omega
      have hcover_Qm : ∀ x ∈ closedCube z m, ∃ c ∈ idx_grid, x ∈ closedCube (center c) s := by
        intro x hx
        have hxm := (mem_closedCube_iff_supDist z x m).mp hx
        let c : Fin 3 → ℤ := fun i => (x i - z i) / (s : ℤ)
        have hc_mem : c ∈ idx_grid := by
          rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc]
          have hxi : ((x - z) i).natAbs ≤ m :=
            (Finset.le_sup (f := fun j : Fin 3 => ((x - z) j).natAbs) (Finset.mem_univ i)).trans hxm
          have habs : |x i - z i| ≤ (m : ℤ) := (Int.abs_eq_natAbs _).trans_le (Int.ofNat_le.mpr hxi)
          have hs_pos_z : (0 : ℤ) < (s : ℤ) := Nat.cast_pos.mpr hs1
          have hq_le : (m : ℤ) / (s : ℤ) ≤ (k_grid : ℤ) := by
            dsimp [k_grid]; omega
          have h1 : (x i - z i) / (s : ℤ) ≤ (m : ℤ) / (s : ℤ) :=
            Int.ediv_le_ediv hs_pos_z (abs_le.mp habs).2
          have h2 : -((k_grid : ℤ)) ≤ (x i - z i) / (s : ℤ) := by
            have hlow : -((k_grid : ℤ)) * (s : ℤ) ≤ x i - z i := by
              have hms : (m : ℤ) < (k_grid : ℤ) * (s : ℤ) := by
                have := Nat.lt_mul_div_succ m (show 0 < s by omega)
                dsimp [k_grid]; exact_mod_cast (by linarith : m < (m / s + 1) * s)
              have := (abs_le.mp habs).1
              linarith
            exact (Int.le_ediv_iff_mul_le hs_pos_z).mpr hlow
          dsimp [c]; omega
        refine ⟨c, hc_mem, ?_⟩
        rw [mem_closedCube_iff_supDist]; unfold supDist supNorm
        refine Finset.sup_le fun i _ => ?_
        have hxi : ((x - z) i).natAbs ≤ m :=
          (Finset.le_sup (f := fun j : Fin 3 => ((x - z) j).natAbs) (Finset.mem_univ i)).trans hxm
        have habs : |x i - z i| ≤ (m : ℤ) := (Int.abs_eq_natAbs _).trans_le (Int.ofNat_le.mpr hxi)
        have hrem_lo : 0 ≤ (x i - z i) % (s : ℤ) := Int.emod_nonneg _ (Nat.cast_ne_zero.mpr (by omega))
        have hrem_hi : (x i - z i) % (s : ℤ) < (s : ℤ) := Int.emod_lt_of_pos _ (Nat.cast_pos.mpr hs1)
        have hdiv_eq : (s : ℤ) * c i + (x i - z i) % (s : ℤ) = x i - z i :=
          Int.mul_ediv_add_emod (x i - z i) (s : ℤ)
        have hsub_c : (x - center c) i = x i - center c i := rfl
        rw [hsub_c]
        have hbounds := abs_le.mp habs
        have hci_eq : z i + c i * (s : ℤ) = x i - (x i - z i) % (s : ℤ) := by linarith
        dsimp [center]
        rw [hci_eq]
        omega
      -- Subcube pin set `P_c := P_set.filter (fun p => ∃ q ∈ closedCube (center c) s, ι q = some p)`
      let P_sub (c : Fin 3 → ℤ) : Finset V :=
        P_set.filter fun p => ∃ q ∈ closedCube (center c) s, ι q = some p
      have hP_biUnion : P_set = idx_grid.biUnion P_sub := by
        ext p; constructor
        · intro hp
          obtain ⟨x, hx, hιx⟩ := hP_in p hp
          obtain ⟨c, hc, hxc⟩ := hcover_Qm x hx
          exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨hp, x, hxc, hιx⟩⟩
        · intro hp
          obtain ⟨c, _, hpc⟩ := Finset.mem_biUnion.mp hp
          exact (Finset.mem_filter.mp hpc).1
      -- Uniform `M₀ = C_pin * A_m / √(A_s)` satisfies `2 * M₀^2 * recEnergy J D_{t*}^2 ≤ 1 / 2`!
      let M₀ : ℝ := C_pin * criticalA m / √(criticalA s)
      have hM0_nn : 0 ≤ M₀ := by
        have hAm_nn : 0 ≤ criticalA m := (hA_pos m).le
        dsimp [M₀]; positivity
      have hsmall : 2 * M₀ ^ 2 * recEnergy J (D_layer tstar) ^ 2 ≤ 1 / 2 := by
        have hrat := (hA_ratio s m hs1 hs_le_m).1
        have hms_ge : D_real ≤ (m : ℝ) / (s : ℝ) := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr hs1)]
          have h1 := (le_div_iff₀ (by positivity : 0 < 2 * D_real * C_sep_s)).mp hs_le_real
          have h2 : (1 : ℝ) ≤ 2 * C_sep_s := by linarith
          calc D_real * (s : ℝ) = (s : ℝ) * (D_real * 1) := by ring
            _ ≤ (s : ℝ) * (D_real * (2 * C_sep_s)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by linarith)) (Nat.cast_nonneg s)
            _ = (s : ℝ) * (2 * D_real * C_sep_s) := by ring
            _ ≤ (m : ℝ) := h1
        have hD_pow : 16 * C_pin ^ 2 * C_rec / c_A * K ≤ D_real ^ pMinus := by
          have h1 : (16 * C_pin ^ 2 * C_rec / c_A) ^ (1 / pMinus) ≤ D_0 := le_max_right _ _
          have h2 := Real.rpow_le_rpow (by positivity) h1 (by linarith : 0 ≤ pMinus)
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : pMinus ≠ 0),
              Real.rpow_one] at h2
          dsimp [D_real]
          rw [Real.mul_rpow (by linarith) (by positivity),
              ← Real.rpow_mul hK_pos.le, one_div_mul_cancel (by linarith : pMinus ≠ 0),
              Real.rpow_one]
          exact mul_le_mul_of_nonneg_right h2 hK_pos.le
        have hAm_over_As : criticalA m / criticalA s ≤ 1 / (16 * C_pin ^ 2 * C_rec * K) := by
          have hca : c_A * D_real ^ pMinus ≤ criticalA s / criticalA m :=
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hms_ge (by linarith)) hc_A.le).trans hrat
          have hlb : 16 * C_pin ^ 2 * C_rec * K ≤ criticalA s / criticalA m := by
            have h1 := mul_le_mul_of_nonneg_left hD_pow hc_A.le
            have h2 : c_A * (16 * C_pin ^ 2 * C_rec / c_A * K) = 16 * C_pin ^ 2 * C_rec * K := by
              field_simp [hc_A.ne']
            linarith
          have h1 := one_div_le_one_div_of_le (by positivity) hlb
          rwa [one_div_div] at h1
        have hM0_sq : M₀ ^ 2 = C_pin ^ 2 * criticalA m * (criticalA m / criticalA s) := by
          dsimp [M₀]; rw [div_pow, mul_pow, Real.sq_sqrt (hA_pos s).le]; ring
        have hAm_ne : criticalA m ≠ 0 := (hA_pos m).ne'
        have hK_ne : K ≠ 0 := hK_pos.ne'
        have hCp_ne : C_pin ≠ 0 := by linarith
        have hCr_ne : C_rec ≠ 0 := hCrec_pos.ne'
        calc 2 * M₀ ^ 2 * recEnergy J (D_layer tstar) ^ 2
            ≤ 2 * M₀ ^ 2 * (4 * (C_rec * K / criticalA m)) :=
              mul_le_mul_of_nonneg_left htstar_rec (by positivity)
          _ = 8 * C_pin ^ 2 * C_rec * K * (criticalA m / criticalA s) := by
              rw [hM0_sq]; field_simp [hAm_ne]; ring
          _ ≤ 8 * C_pin ^ 2 * C_rec * K * (1 / (16 * C_pin ^ 2 * C_rec * K)) :=
              mul_le_mul_of_nonneg_left hAm_over_As (by positivity)
          _ = 1 / 2 := by field_simp [hCp_ne, hCr_ne, hK_ne]; ring
      -- Apply `lem_rj_confine` to every `P_sub c` (`c ∈ idx_grid`)!
      have hper_c : ∀ c ∈ idx_grid,
          J.condMeanOnConst (P_sub c) true (fun σ => spin (σ j)) ≤
            4 * M₀ * √(4 * A_rec) * √(4 * A_pred) := by
        intro c _
        have hPc_sub_Ct : P_sub c ⊆ C_t := fun p hp => by
          obtain ⟨x, hx, hιx⟩ := hP_in p (Finset.mem_filter.mp hp).1
          have hx15 := AppA1Local261GProof.closedCube_mono z (by omega : m ≤ 15 * m) hx
          exact Finset.mem_image.mpr ⟨x, AppA1Local261GProof.closedCube_mono z (by omega) hx,
            Option.some.inj ((hemb_eq x hx15).symm.trans hιx)⟩
        have hPc_disj_Dt : Disjoint (P_sub c) (D_layer tstar) :=
          Finset.disjoint_left.mpr fun p hp hpD => by
            obtain ⟨x, hx, hιx⟩ := hP_in p (Finset.mem_filter.mp hp).1
            obtain ⟨w, hw_l, hw_eq⟩ := Finset.mem_image.mp hpD
            have hx15 := AppA1Local261GProof.closedCube_mono z (by omega : m ≤ 15 * m) hx
            have hw15 := AppA1Local261GProof.closedCube_mono z (by omega : 6 * m ≤ 15 * m) (Finset.mem_filter.mp hw_l).1
            have heq := hHom.emb_inj w hw15 x hx15 ((hemb_eq w hw15).trans ((congrArg some hw_eq).trans hιx.symm))
            have hwt := (Finset.mem_filter.mp hw_l).2
            have hxm := (mem_closedCube_iff_supDist z x m).mp hx
            rw [heq] at hwt; omega
        have hM0_bd : ∀ a ∈ D_layer tstar,
            J.condMeanOnConst (P_sub c) true (fun σ => spin (σ a)) ≤ M₀ := by
          intro a ha
          obtain ⟨q, hq_l, rfl⟩ := Finset.mem_image.mp ha
          have hqt := (Finset.mem_filter.mp hq_l).2
          have hq5 : q ∈ closedCube z (5 * m) := (mem_closedCube_iff_supDist z q (5 * m)).mpr (by omega)
          have hqw : 2 * m ≤ supDist q (center c) := by
            have hcw := (mem_closedCube_iff_supDist z (center c) m).mp (hcenter_in c)
            have htri := supDist_triangle_bc q (center c) z
            omega
          exact hpinβ F J ι z (center c) q m s (emb q) (P_sub c) hm1 hs1 hCsep_s_le h15m_p hHom hJF
            (hcenter_in c) hq5 hqw
            (hemb_eq q (AppA1Local261GProof.closedCube_mono z (by omega : 5 * m ≤ 15 * m) hq5))
            (fun p hp => (Finset.mem_filter.mp hp).2)
        have hconf := lem_rj_confine hPosPred J C_t (D_layer tstar) (P_sub c) j hM0_nn
          hPc_sub_Ct hPc_disj_Dt hj_not_Ct hj_not_Dt hsep_t hM0_bd hsmall
        have hrec_le : recEnergy J (D_layer tstar) ≤ √(4 * A_rec) := Real.le_sqrt_of_sq_le htstar_rec
        have hpred_le : posPred J (D_layer tstar) j ≤ √(4 * A_pred) := Real.le_sqrt_of_sq_le htstar_pred
        calc J.condMeanOnConst (P_sub c) true (fun σ => spin (σ j))
            ≤ 4 * M₀ * recEnergy J (D_layer tstar) * posPred J (D_layer tstar) j := hconf
          _ ≤ 4 * M₀ * √(4 * A_rec) * √(4 * A_pred) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hrec_le (by positivity)) hpred_le
                (posPred_nonneg _ _ _) (by positivity)
      -- Sum over `c ∈ idx_grid` via `dss_condMeanOnConst_biUnion_le`!
      have hgrid_card : (idx_grid.card : ℝ) ≤ (11 * D_real * C_sep_s) ^ 3 := by
        have hcard : idx_grid.card = (2 * k_grid + 1) ^ 3 := by
          dsimp [idx_grid]; rw [Fintype.card_piFinset]; simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          congr 1; rw [Int.card_Icc]; omega
        rw [hcard]
        have hms_ub : (m : ℝ) / (s : ℝ) ≤ 4 * D_real * C_sep_s := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr hs1)]
          have := (div_le_iff₀ (by positivity : 0 < 4 * D_real * C_sep_s)).mp hs_ge_real
          linarith
        have h2k : ((2 * k_grid + 1 : ℕ) : ℝ) ≤ 11 * D_real * C_sep_s := by
          have hk_le : (k_grid : ℝ) ≤ (m : ℝ) / (s : ℝ) + 1 := by
            dsimp [k_grid]; push_cast
            exact add_le_add (Nat.cast_div_le) le_rfl
          have hDC_ge1 : 1 ≤ D_real * C_sep_s := by nlinarith
          have h2k_eq : ((2 * k_grid + 1 : ℕ) : ℝ) = 2 * (k_grid : ℝ) + 1 := by push_cast; ring
          rw [h2k_eq]; linarith
        calc (((2 * k_grid + 1) ^ 3 : ℕ) : ℝ) = ((2 * k_grid + 1 : ℕ) : ℝ) ^ 3 := by push_cast; rfl
          _ ≤ (11 * D_real * C_sep_s) ^ 3 := pow_le_pow_left₀ (by positivity) h2k 3
      have hAs_ge_cAm : c_A * criticalA m ≤ criticalA s := by
        have hrat := (hA_ratio s m hs1 hs_le_m).1
        have hge1 : (1 : ℝ) ≤ (m : ℝ) / (s : ℝ) := by
          rw [one_le_div (Nat.cast_pos.mpr hs1)]; exact_mod_cast hs_le_m
        exact (le_div_iff₀ (hA_pos m)).mp
          ((le_mul_of_one_le_right hc_A.le (Real.one_le_rpow hge1 (by linarith))).trans hrat)
      have hinv_sqrt_As : (√(criticalA s))⁻¹ ≤ √(c_A⁻¹) / √(criticalA m) := by
        have h1 : √(c_A * criticalA m) ≤ √(criticalA s) := Real.sqrt_le_sqrt hAs_ge_cAm
        have h2 : (√(criticalA s))⁻¹ ≤ (√(c_A * criticalA m))⁻¹ :=
          inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hc_A (hA_pos m))) h1
        refine h2.trans (le_of_eq ?_)
        rw [Real.sqrt_mul hc_A.le, mul_inv, Real.sqrt_inv, div_eq_mul_inv]
      -- Simplify `4 * M₀ * √(4 * A_rec) * √(4 * A_pred)`
      have hprod_one : 4 * M₀ * √(4 * A_rec) * √(4 * A_pred) ≤
          16 * C_pin * √(c_A⁻¹) * √C_rec * √C_pred *
            K ^ (1 / 2 + P_pred / 2) * h_j / √(criticalA m) := by
        have hsqrt4 : √(4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        have hsq_rec : √(4 * A_rec) = 2 * √C_rec * K ^ (1 / 2 : ℝ) / √(criticalA m) := by
          dsimp [A_rec]
          rw [show 4 * (C_rec * K / criticalA m) = (4 * C_rec * K) / criticalA m by ring,
              Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_mul (by norm_num), hsqrt4, Real.sqrt_eq_rpow K]
        have hsq_pred : √(4 * A_pred) = 2 * √C_pred * K ^ (P_pred / 2) * h_j / √(criticalA m) := by
          dsimp [A_pred]
          rw [show 4 * (C_pred * K ^ P_pred * h_j ^ 2 / criticalA m) =
                (4 * C_pred * K ^ P_pred * h_j ^ 2) / criticalA m by ring,
              Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
              hsqrt4, Real.sqrt_sq hhj_nn,
              Real.sqrt_eq_rpow (K ^ P_pred), ← Real.rpow_mul hK_pos.le,
              show P_pred * (1 / 2 : ℝ) = P_pred / 2 by ring]
        rw [hsq_rec, hsq_pred]
        have hAm_eq : criticalA m / (√(criticalA m) * √(criticalA m)) = 1 := by
          rw [Real.mul_self_sqrt (hA_pos m).le, div_self (hA_pos m).ne']
        have hK_add : K ^ (1 / 2 : ℝ) * K ^ (P_pred / 2) = K ^ (1 / 2 + P_pred / 2) :=
          (Real.rpow_add hK_pos _ _).symm
        have hrew : 4 * M₀ * (2 * √C_rec * K ^ (1 / 2 : ℝ) / √(criticalA m)) *
            (2 * √C_pred * K ^ (P_pred / 2) * h_j / √(criticalA m)) =
            16 * C_pin * √C_rec * √C_pred * K ^ (1 / 2 + P_pred / 2) * h_j *
              (√(criticalA s))⁻¹ := by
          dsimp [M₀]
          have hsqA : √(criticalA m) * √(criticalA m) = criticalA m := Real.mul_self_sqrt (hA_pos m).le
          have hsA_ne : √(criticalA m) ≠ 0 := (Real.sqrt_pos.mpr (hA_pos m)).ne'
          rw [← hK_add]
          field_simp [hsA_ne]
          rw [show √(criticalA m) ^ 2 = criticalA m from Real.sq_sqrt (hA_pos m).le]; ring
        rw [hrew]
        calc 16 * C_pin * √C_rec * √C_pred * K ^ (1 / 2 + P_pred / 2) * h_j * (√(criticalA s))⁻¹
            ≤ 16 * C_pin * √C_rec * √C_pred * K ^ (1 / 2 + P_pred / 2) * h_j *
                (√(c_A⁻¹) / √(criticalA m)) :=
              mul_le_mul_of_nonneg_left hinv_sqrt_As (by positivity)
          _ = _ := by ring
      have hD3 : (11 * D_real * C_sep_s) ^ 3 = (11 * D_0 * C_sep_s) ^ 3 * K ^ (3 / pMinus) := by
        dsimp [D_real]
        rw [show 11 * (D_0 * K ^ (1 / pMinus)) * C_sep_s = (11 * D_0 * C_sep_s) * K ^ (1 / pMinus) by ring,
            mul_pow, ← Real.rpow_natCast (K ^ (1 / pMinus)) 3, ← Real.rpow_mul hK_pos.le]
        congr 2; push_cast; ring
      have hK_tot : K ^ (3 / pMinus) * K ^ (1 / 2 + P_pred / 2) ≤ K ^ P' := by
        rw [← Real.rpow_add hK_pos]
        refine Real.rpow_le_rpow_of_exponent_le hK_ge1 ?_
        have : 3 / pMinus + (1 / 2 + P_pred / 2) = 1 / 2 + P_pred / 2 + 3 / pMinus := by ring
        rw [this]; exact (le_max_right _ _).trans (le_max_right _ _)
      have hClarge : 16 * (11 * D_0 * C_sep_s) ^ 3 * C_pin * √(c_A⁻¹) * √C_rec * √C_pred ≤ C_band :=
        (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      calc J.condMeanOnConst P_set true (fun σ => spin (σ j))
          = J.condMeanOnConst (idx_grid.biUnion P_sub) true (fun σ => spin (σ j)) := by rw [← hP_biUnion]
        _ ≤ ∑ c ∈ idx_grid, J.condMeanOnConst (P_sub c) true (fun σ => spin (σ j)) :=
            dss_condMeanOnConst_biUnion_le J idx_grid P_sub j
        _ ≤ ∑ _c ∈ idx_grid, (4 * M₀ * √(4 * A_rec) * √(4 * A_pred)) := Finset.sum_le_sum hper_c
        _ = (idx_grid.card : ℝ) * (4 * M₀ * √(4 * A_rec) * √(4 * A_pred)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((11 * D_0 * C_sep_s) ^ 3 * K ^ (3 / pMinus)) *
              (16 * C_pin * √(c_A⁻¹) * √C_rec * √C_pred *
                K ^ (1 / 2 + P_pred / 2) * h_j / √(criticalA m)) :=
            mul_le_mul (hD3 ▸ hgrid_card) hprod_one (by positivity) (by positivity)
        _ = (16 * (11 * D_0 * C_sep_s) ^ 3 * C_pin * √(c_A⁻¹) * √C_rec * √C_pred) *
              (K ^ (3 / pMinus) * K ^ (1 / 2 + P_pred / 2)) * h_j / √(criticalA m) := by ring
        _ ≤ C_band * K ^ P' * h_j / √(criticalA m) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul hClarge hK_tot (by positivity) (by positivity)) hhj_nn)
              (Real.sqrt_nonneg _)

/-- **`20 * m` wrapper (`B2` discharge):**
band-cut and pin estimate. -/
theorem therm_ordered_band_and_pin_of_huang {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hPosPred : HuangPositivePrediction) (hVisit : HuangVisitMoments) :
    ∃ cstar P' C_band ν₀ : ℝ, 0 < cstar ∧ 1 ≤ P' ∧ 1 ≤ C_band ∧ 0 < ν₀ ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        let N := firstExcessScale β δ
        ∀ {V : Type} [Fintype V] [DecidableEq V] (F J : FiniteGraph V) (ι : Site → Option V)
          (z : Site) (m : ℕ),
          1 ≤ m → ((20 * m : ℕ) : ℝ) ≤ cstar * (N : ℝ) →
          IsHomogeneousInCube F ι β z (20 * m) → J.IsSubgraph F →
          let K := bandLoss F J ι z m ν₀
          let Vm := embeddedUniform ι (bandSet z m)
          (∀ (x : Site) (vx j : V), x ∈ closedCube z m → ι x = some vx →
            (∀ y ∈ closedCube z (8 * m - 1), ι y ≠ some j) →
            J.pair vx j ≤ C_band * K ^ P' *
              J.pairMeasure (fun v => if v = vx then 1 else 0) Vm *
              J.pairMeasure (fun v => if v = j then 1 else 0) Vm / criticalA m) ∧
          (∀ (P_set : Finset V) (j : V),
            P_set.Nonempty →
            (∀ p ∈ P_set, ∃ x ∈ closedCube z m, ι x = some p) →
            (∀ y ∈ closedCube z (8 * m - 1), ι y ≠ some j) →
            J.condMeanOnConst P_set true (fun σ => spin (σ j)) ≤
              C_band * K ^ P' * J.pairMeasure (fun v => if v = j then 1 else 0) Vm / √(criticalA m)) := by
  obtain ⟨cstar, P', C_band, ν₀, hc, hP', hCb, hν, hev⟩ :=
    therm_ordered_band_and_pin_15m h hPosPred hVisit
  refine ⟨cstar, P', C_band, ν₀, hc, hP', hCb, hν, hev.mono fun β hβ => ?_⟩
  dsimp only
  intro V _ _ F J ι z m hm1 h20m_N hHom20 hJF
  have h15m_N : ((15 * m : ℕ) : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ) :=
    (Nat.cast_le.mpr (by omega : 15 * m ≤ 20 * m)).trans h20m_N
  have hHom15 : IsHomogeneousInCube F ι β z (15 * m) :=
    { emb_some := fun x hx => hHom20.emb_some x (AppA1Local261GProof.closedCube_mono z (by omega) hx)
      emb_inj := fun x hx y hy =>
        hHom20.emb_inj x (AppA1Local261GProof.closedCube_mono z (by omega) hx)
          y (AppA1Local261GProof.closedCube_mono z (by omega) hy)
      interior_bonds := fun x hx vx hιx w => by
        rw [hHom20.interior_bonds x (by omega) vx hιx w]
        congr 1; refine propext ⟨?_, ?_⟩
        · rintro ⟨y, hy20, hιy, hadj⟩
          have hd1 : supDist y x ≤ 1 := by rw [supDist_symm_bc]; exact supDist_adj_le_one_bc hadj
          have htri := supDist_triangle_bc y x z
          exact ⟨y, (mem_closedCube_iff_supDist z y (15 * m)).mpr (by omega), hιy, hadj⟩
        · rintro ⟨y, hy15, hιy, hadj⟩
          exact ⟨y, AppA1Local261GProof.closedCube_mono z (by omega) hy15, hιy, hadj⟩ }
  exact hβ F J ι z m hm1 h15m_N hHom15 hJF

end IsingOrderedGap.AppAFull

