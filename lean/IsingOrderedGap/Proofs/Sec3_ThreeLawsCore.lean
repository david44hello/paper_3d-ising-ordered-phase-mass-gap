-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Defs.Core
public import IsingOrderedGap.Defs.Inputs
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Section 3 Core Steps: Three-Law Comparison `(3.3)`, Exponential Moments `(3.2)`, and Non-Vacuum States

Analytical/probabilistic engines of version 3 Section 3 (Theorem 3.1):
1. `sec3_step2_tv_moment_diff` (**Theorem 3.1 Step 2, `Q → B` Cauchy–Schwarz TV bound**):
   if two probability laws `Q, B` on `Site → Bool` have total variation distance `≤ ε` on a finite
   region `Ω` and uniformly bounded second moments `E[F^2] ≤ M^2` for a local observable `F`
   depending on `Ω`, then `|E_Q[F] - E_B[F]| ≤ 2 * M * √ε`.
2. `sec3_step2_product_interp` (**Theorem 3.1 Step 2, `P → Q` telescopic product difference**):
   if `X, Y : Fin ℓ → Ω → ℝ` (`ℓ ≥ 1`) satisfy `∫ |X_i - Y_i| ≤ δ` and `∫ |X_i|^{2ℓ}, ∫ |Y_i|^{2ℓ} ≤ M^{2ℓ}`
   (`M ≥ 1`), then `|∫ ∏ X_i - ∫ ∏ Y_i| ≤ 2 * ℓ * M^ℓ * √δ`.
3. `sec3_step3_exp_series_tendsto` (**Theorem 3.1 Step 3, dominated Wick series convergence**):
   termwise convergence `a i m → L m` with uniform bound `|a i m| ≤ B m` and `Summable (B m / m!)`
   implies `∑' m, a i m / m! → ∑' m, L m / m!`.
4. `sec3_step5_nonvacuum_pos` (**Theorem 3.1 Step 5, non-vacuum lower bound**):
   `cov(r) ≥ c r^{-p_-} - C` for `r ∈ (0, 1]` implies `∃ r ∈ (0, 1], cov(r) > 0`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set Finset

namespace IsingOrderedGap.Sec3ThreeLawsCore

/-! ### Helper: decomposing integrals of local observables over cylinder events -/

private theorem integral_local_eq_sum_cylinders (Ω : Finset Site)
    (P : ProbabilityMeasure (Site → Bool))
    (F : (Site → Bool) → ℝ)
    (hF_dep : ∀ σ τ : Site → Bool, (∀ x ∈ Ω, σ x = τ x) → F σ = F τ) :
    (∫ σ, F σ ∂(P : Measure (Site → Bool))) =
      ∑ τ : Ω → Bool, F (extend Ω τ) *
        (P : Measure (Site → Bool)).real {σ : Site → Bool | ∀ x : Ω, σ x.1 = τ x} := by
  let E : (Ω → Bool) → Set (Site → Bool) := fun τ => {σ : Site → Bool | ∀ x : Ω, σ x.1 = τ x}
  have hE_meas : ∀ τ : Ω → Bool, MeasurableSet (E τ) := fun τ => by
    have hEq : E τ = ⋂ x : Ω, {σ : Site → Bool | σ x.1 = τ x} := by
      ext σ; simp [E]
    rw [hEq]
    exact MeasurableSet.iInter fun x =>
      measurableSet_eq_fun (measurable_pi_apply x.1) measurable_const
  have hF_eq : F = fun σ => ∑ τ : Ω → Bool, (E τ).indicator (fun _ => F (extend Ω τ)) σ := by
    funext σ
    let τ₀ : Ω → Bool := fun x => σ x.1
    rw [Finset.sum_eq_single τ₀]
    · have hmem : σ ∈ E τ₀ := fun _ => rfl
      rw [Set.indicator_of_mem hmem]
      exact hF_dep σ (extend Ω τ₀) fun x hx => by simp [extend, hx, τ₀]
    · intro τ _ hne
      have hnmem : σ ∉ E τ := by
        intro hmem
        apply hne
        funext x
        exact (hmem x).symm
      exact Set.indicator_of_notMem hnmem _
    · intro h; exact (h (Finset.mem_univ τ₀)).elim
  conv_lhs => rw [hF_eq]
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl fun τ _ => ?_
    rw [integral_indicator_const _ (hE_meas τ), smul_eq_mul, mul_comm]
  · intro τ _
    exact (integrable_const (F (extend Ω τ))).indicator (hE_meas τ)

/-- **Theorem 3.1 Step 2 (`Q → B` TV + Cauchy–Schwarz bound):**
if `Q, B` are probability measures on `Site → Bool` with `tvDistOn Ω Q B ≤ ε`, and `F` depends
only on spins in `Ω : Finset Site` with `∫ (F σ)^2 ∂Q ≤ M^2` and `∫ (F σ)^2 ∂B ≤ M^2`, then
  `|(∫ σ, F σ ∂Q) - (∫ σ, F σ ∂B)| ≤ 2 * M * √ε`. -/
theorem sec3_step2_tv_moment_diff (Ω : Finset Site)
    (Q B : ProbabilityMeasure (Site → Bool))
    (F : (Site → Bool) → ℝ)
    (hF_dep : ∀ σ τ : Site → Bool, (∀ x ∈ Ω, σ x = τ x) → F σ = F τ)
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hTV : tvDistOn Ω (Q : Measure _) (B : Measure _) ≤ ε)
    (hQ2 : ∫ σ, F σ ^ 2 ∂(Q : Measure _) ≤ M ^ 2)
    (hB2 : ∫ σ, F σ ^ 2 ∂(B : Measure _) ≤ M ^ 2) :
    |(∫ σ, F σ ∂(Q : Measure _)) - (∫ σ, F σ ∂(B : Measure _))| ≤ 2 * M * √ε := by
  have hF2_dep : ∀ σ τ : Site → Bool, (∀ x ∈ Ω, σ x = τ x) → F σ ^ 2 = F τ ^ 2 :=
    fun σ τ h => by rw [hF_dep σ τ h]
  let f : (Ω → Bool) → ℝ := fun τ => F (extend Ω τ)
  let p : (Ω → Bool) → ℝ := fun τ => (Q : Measure _).real {σ : Site → Bool | ∀ x : Ω, σ x.1 = τ x}
  let q : (Ω → Bool) → ℝ := fun τ => (B : Measure _).real {σ : Site → Bool | ∀ x : Ω, σ x.1 = τ x}
  have hp_nn : ∀ τ, 0 ≤ p τ := fun _ => ENNReal.toReal_nonneg
  have hq_nn : ∀ τ, 0 ≤ q τ := fun _ => ENNReal.toReal_nonneg
  rw [integral_local_eq_sum_cylinders Ω Q F hF_dep,
      integral_local_eq_sum_cylinders Ω B F hF_dep]
  have hQ2' : ∑ τ : Ω → Bool, f τ ^ 2 * p τ ≤ M ^ 2 := by
    have heq := integral_local_eq_sum_cylinders Ω Q (fun σ => F σ ^ 2) hF2_dep
    simpa only [f, p, ← heq] using hQ2
  have hB2' : ∑ τ : Ω → Bool, f τ ^ 2 * q τ ≤ M ^ 2 := by
    have heq := integral_local_eq_sum_cylinders Ω B (fun σ => F σ ^ 2) hF2_dep
    simpa only [f, q, ← heq] using hB2
  have hdiff_sum : (∑ τ : Ω → Bool, f τ * p τ) - (∑ τ : Ω → Bool, f τ * q τ) =
      ∑ τ : Ω → Bool, f τ * (p τ - q τ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun τ _ => by ring
  change |(∑ τ : Ω → Bool, f τ * p τ) - (∑ τ : Ω → Bool, f τ * q τ)| ≤ 2 * M * √ε
  rw [hdiff_sum]
  have habs_le : |∑ τ : Ω → Bool, f τ * (p τ - q τ)| ≤
      ∑ τ : Ω → Bool, (|f τ| * √|p τ - q τ|) * √|p τ - q τ| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
    rw [abs_mul, mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (fun τ : Ω → Bool => |f τ| * √|p τ - q τ|) (fun τ : Ω → Bool => √|p τ - q τ|)
  have hsq1 : ∑ τ : Ω → Bool, (|f τ| * √|p τ - q τ|) ^ 2 ≤ 2 * M ^ 2 := by
    have h1 : ∀ τ : Ω → Bool, (|f τ| * √|p τ - q τ|) ^ 2 ≤ f τ ^ 2 * (p τ + q τ) := fun τ => by
      rw [mul_pow, sq_abs, Real.sq_sqrt (abs_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hp_nn τ), abs_of_nonneg (hq_nn τ)])
    calc ∑ τ : Ω → Bool, (|f τ| * √|p τ - q τ|) ^ 2
        ≤ ∑ τ : Ω → Bool, f τ ^ 2 * (p τ + q τ) := Finset.sum_le_sum fun τ _ => h1 τ
      _ = (∑ τ : Ω → Bool, f τ ^ 2 * p τ) + (∑ τ : Ω → Bool, f τ ^ 2 * q τ) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun τ _ => by ring
      _ ≤ M ^ 2 + M ^ 2 := add_le_add hQ2' hB2'
      _ = 2 * M ^ 2 := by ring
  have hsq2 : ∑ τ : Ω → Bool, (√|p τ - q τ|) ^ 2 ≤ 2 * ε := by
    have htv' : (1 / 2 : ℝ) * ∑ τ : Ω → Bool, |p τ - q τ| ≤ ε := hTV
    have heq : ∑ τ : Ω → Bool, (√|p τ - q τ|) ^ 2 = ∑ τ : Ω → Bool, |p τ - q τ| :=
      Finset.sum_congr rfl fun τ _ => Real.sq_sqrt (abs_nonneg _)
    rw [heq]; linarith
  have hS_nn : 0 ≤ ∑ τ : Ω → Bool, (|f τ| * √|p τ - q τ|) * √|p τ - q τ| :=
    Finset.sum_nonneg fun τ _ => by positivity
  have hS_sq : (∑ τ : Ω → Bool, (|f τ| * √|p τ - q τ|) * √|p τ - q τ|) ^ 2 ≤
      (2 * M * √ε) ^ 2 := by
    calc (∑ τ : Ω → Bool, (|f τ| * √|p τ - q τ|) * √|p τ - q τ|) ^ 2
        ≤ (∑ τ : Ω → Bool, (|f τ| * √|p τ - q τ|) ^ 2) *
          (∑ τ : Ω → Bool, (√|p τ - q τ|) ^ 2) := hcs
      _ ≤ (2 * M ^ 2) * (2 * ε) :=
          mul_le_mul hsq1 hsq2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = (2 * M * √ε) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hε]; ring
  have hS_le : ∑ τ : Ω → Bool, (|f τ| * √|p τ - q τ|) * √|p τ - q τ| ≤ 2 * M * √ε := by
    have hrhs_nn : 0 ≤ 2 * M * √ε := by positivity
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq hS_sq hrhs_nn)
  exact habs_le.trans hS_le

/-! ### Helper: pointwise telescoping and weighted AM-GM bound for products -/

private theorem fin_prod_sub_fin_prod {ℓ : ℕ} (a b : Fin ℓ → ℝ) :
    (∏ i : Fin ℓ, a i) - (∏ i : Fin ℓ, b i) =
      ∑ j : Fin ℓ,
        (∏ i ∈ Finset.univ.filter (· < j), a i) * (a j - b j) *
        (∏ i ∈ Finset.univ.filter (j < ·), b i) := by
  induction ℓ with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hsplit : (∏ i : Fin n, a i.castSucc) * a (Fin.last n) -
        (∏ i : Fin n, b i.castSucc) * b (Fin.last n) =
        ((∏ i : Fin n, a i.castSucc) - (∏ i : Fin n, b i.castSucc)) * b (Fin.last n) +
        (∏ i : Fin n, a i.castSucc) * (a (Fin.last n) - b (Fin.last n)) := by ring
    rw [hsplit, ih (fun i => a i.castSucc) (fun i => b i.castSucc), Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hlt : Finset.univ.filter (· < j.castSucc) =
          (Finset.univ.filter (· < j)).map Fin.castSuccEmb := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castSuccEmb_apply]
        constructor
        · intro hx
          have hval : x.val < n := lt_trans hx j.isLt
          exact ⟨⟨x.val, hval⟩, hx, by ext; rfl⟩
        · rintro ⟨y, hy, rfl⟩; exact hy
      have hgt : Finset.univ.filter (j.castSucc < ·) =
          insert (Fin.last n) ((Finset.univ.filter (j < ·)).map Fin.castSuccEmb) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_map, Fin.castSuccEmb_apply]
        constructor
        · intro hx
          induction x using Fin.lastCases with
          | last => exact Or.inl rfl
          | cast y => exact Or.inr ⟨y, hx, rfl⟩
        · rintro (rfl | ⟨y, hy, rfl⟩)
          · exact j.isLt
          · exact hy
      have hnotmem : Fin.last n ∉ (Finset.univ.filter (j < ·)).map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
        intro y _ hy
        exact Fin.castSucc_ne_last y hy
      rw [hlt, hgt, Finset.prod_map, Finset.prod_insert hnotmem, Finset.prod_map]
      simp only [Fin.castSuccEmb_apply]
      ring
    · have hlt_last : Finset.univ.filter (· < Fin.last n) =
          Finset.univ.map Fin.castSuccEmb := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castSuccEmb_apply]
        constructor
        · intro hx
          exact ⟨⟨x.val, hx⟩, by ext; rfl⟩
        · rintro ⟨y, rfl⟩; exact y.isLt
      have hgt_last : Finset.univ.filter (Fin.last n < ·) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_lt]; exact Fin.le_last x
      rw [hlt_last, hgt_last, Finset.prod_map, Finset.prod_empty, mul_one]
      rfl

private theorem prod_sq_mul_le_amgm {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (j : Fin ℓ)
    (z : Fin ℓ → ℝ) (hz : ∀ i, 0 ≤ z i) :
    (∏ i ∈ Finset.univ.erase j, z i ^ 2) * z j ≤
      ((∑ i ∈ Finset.univ.erase j, (1 / (ℓ : ℝ)) * z i ^ (2 * ℓ)) +
        (1 / (2 * (ℓ : ℝ))) * z j ^ (2 * ℓ) + 1 / (2 * (ℓ : ℝ))) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  -- Use `Option (Fin ℓ)` with weights: `i ∈ erase j` gets `1/ℓ`, `some j` gets `1/(2ℓ)`, `none` gets `1/(2ℓ)`.
  let w : Option (Fin ℓ) → ℝ := fun o =>
    match o with
    | none => 1 / (2 * (ℓ : ℝ))
    | some i => if i = j then 1 / (2 * (ℓ : ℝ)) else 1 / (ℓ : ℝ)
  let g : Option (Fin ℓ) → ℝ := fun o =>
    match o with
    | none => 1
    | some i => z i ^ (2 * ℓ)
  have hw_nn : ∀ o ∈ (Finset.univ : Finset (Option (Fin ℓ))), 0 ≤ w o := fun o _ => by
    cases o with
    | none => positivity
    | some i => dsimp [w]; split_ifs <;> positivity
  have hg_nn : ∀ o ∈ (Finset.univ : Finset (Option (Fin ℓ))), 0 ≤ g o := fun o _ => by
    cases o with
    | none => positivity
    | some i => exact pow_nonneg (hz i) _
  have hw_sum : ∑ o : Option (Fin ℓ), w o = 1 := by
    rw [Fintype.sum_option]
    have hsplit : ∑ i : Fin ℓ, w (some i) =
        w (some j) + ∑ i ∈ Finset.univ.erase j, w (some i) :=
      (Finset.add_sum_erase Finset.univ (fun i => w (some i)) (Finset.mem_univ j)).symm
    rw [hsplit]
    have herase : ∑ i ∈ Finset.univ.erase j, w (some i) =
        ∑ _i ∈ Finset.univ.erase j, (1 / (ℓ : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by
        dsimp [w]; rw [if_neg (Finset.ne_of_mem_erase hi)]
    rw [herase, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin]
    have hcast : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hℓ
    rw [hcast]
    dsimp [w]
    simp only [ite_true]
    field_simp
    ring
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w g hw_nn hw_sum hg_nn
  have hlhs : ∏ o : Option (Fin ℓ), g o ^ w o =
      (∏ i ∈ Finset.univ.erase j, z i ^ 2) * z j := by
    rw [Fintype.prod_option]
    have hnone : g none ^ w none = 1 := by simp [g]
    rw [hnone, one_mul]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => g (some i) ^ w (some i)) (Finset.mem_univ j)]
    rw [mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      dsimp [g, w]
      rw [if_neg (Finset.ne_of_mem_erase hi)]
      rw [← Real.rpow_natCast (z i) (2 * ℓ), ← Real.rpow_mul (hz i)]
      have hexp : ((2 * ℓ : ℕ) : ℝ) * (1 / (ℓ : ℝ)) = (2 : ℕ) := by
        push_cast; field_simp
      rw [hexp, Real.rpow_natCast]
    · dsimp [g, w]
      rw [if_pos rfl, ← Real.rpow_natCast (z j) (2 * ℓ), ← Real.rpow_mul (hz j)]
      have hexp : ((2 * ℓ : ℕ) : ℝ) * (1 / (2 * (ℓ : ℝ))) = 1 := by
        push_cast; field_simp
      rw [hexp, Real.rpow_one]
  have hrhs : ∑ o : Option (Fin ℓ), w o * g o =
      (∑ i ∈ Finset.univ.erase j, (1 / (ℓ : ℝ)) * z i ^ (2 * ℓ)) +
        (1 / (2 * (ℓ : ℝ))) * z j ^ (2 * ℓ) + 1 / (2 * (ℓ : ℝ)) := by
    rw [Fintype.sum_option]
    rw [← Finset.add_sum_erase Finset.univ (fun i => w (some i) * g (some i)) (Finset.mem_univ j)]
    have herase : ∑ i ∈ Finset.univ.erase j, w (some i) * g (some i) =
        ∑ i ∈ Finset.univ.erase j, (1 / (ℓ : ℝ)) * z i ^ (2 * ℓ) :=
      Finset.sum_congr rfl fun i hi => by
        dsimp [w, g]; rw [if_neg (Finset.ne_of_mem_erase hi)]
    rw [herase]
    dsimp [w, g]
    simp only [ite_true, mul_one]
    ring
  rw [hlhs, hrhs] at hamgm
  exact hamgm

/-- **Theorem 3.1 Step 2 (`P → Q` telescopic product difference via Cauchy–Schwarz + AM-GM):**
on any probability space `(Ω, μ)`, if `X, Y : Fin ℓ → Ω → ℝ` (`ℓ ≥ 1`) satisfy
`∀ i, ∫ |X i - Y i| ≤ δ` and `∀ i, ∫ |X i|^(2*ℓ) ≤ M^(2*ℓ)` and `∫ |Y i|^(2*ℓ) ≤ M^(2*ℓ)`
(for `M ≥ 1`, `0 ≤ δ`), then
  `|∫ (∏ i, X i) - ∫ (∏ i, Y i)| ≤ 2 * ℓ * M ^ ℓ * √δ`. -/
theorem sec3_step2_product_interp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (X Y : Fin ℓ → Ω → ℝ) {M δ : ℝ} (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ i, Measurable (Y i))
    (hX_bdd : ∀ i, ∃ B : ℝ, ∀ ω, |X i ω| ≤ B) (hY_bdd : ∀ i, ∃ B : ℝ, ∀ ω, |Y i ω| ≤ B)
    (hL1 : ∀ i, ∫ ω, |X i ω - Y i ω| ∂μ ≤ δ)
    (hX_mom : ∀ i, ∫ ω, |X i ω| ^ (2 * ℓ) ∂μ ≤ M ^ (2 * ℓ))
    (hY_mom : ∀ i, ∫ ω, |Y i ω| ^ (2 * ℓ) ∂μ ≤ M ^ (2 * ℓ)) :
    |(∫ ω, ∏ i : Fin ℓ, X i ω ∂μ) - (∫ ω, ∏ i : Fin ℓ, Y i ω ∂μ)| ≤
      2 * (ℓ : ℝ) * M ^ ℓ * √δ := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  -- Integrability of bounded measurable functions on a probability space.
  have hint_of_bdd : ∀ {f : Ω → ℝ}, Measurable f → (∃ B, ∀ ω, |f ω| ≤ B) → Integrable f μ :=
    fun hm ⟨B, hB⟩ => Integrable.of_bound hm.aestronglyMeasurable B (Eventually.of_forall hB)
  have hprod_bdd : ∀ (Z : Fin ℓ → Ω → ℝ) (S : Finset (Fin ℓ)),
      (∀ i, ∃ B, ∀ ω, |Z i ω| ≤ B) → ∃ B, ∀ ω, |∏ i ∈ S, Z i ω| ≤ B := fun Z S hZ => by
    choose B hB using hZ
    refine ⟨∏ i ∈ S, max (B i) 0, fun ω => ?_⟩
    rw [Finset.abs_prod]
    induction S using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul ((hB a ω).trans (le_max_left _ _)) ih
        (Finset.prod_nonneg fun _ _ => abs_nonneg _) (le_max_right _ _)
  have hX_prod_int : Integrable (fun ω => ∏ i : Fin ℓ, X i ω) μ :=
    hint_of_bdd (Finset.measurable_prod _ fun i _ => hX_meas i) (hprod_bdd X Finset.univ hX_bdd)
  have hY_prod_int : Integrable (fun ω => ∏ i : Fin ℓ, Y i ω) μ :=
    hint_of_bdd (Finset.measurable_prod _ fun i _ => hY_meas i) (hprod_bdd Y Finset.univ hY_bdd)
  rw [← integral_sub hX_prod_int hY_prod_int]
  have htele : (fun ω => (∏ i : Fin ℓ, X i ω) - (∏ i : Fin ℓ, Y i ω)) =
      fun ω => ∑ j : Fin ℓ,
        (∏ i ∈ Finset.univ.filter (· < j), X i ω) * (X j ω - Y j ω) *
        (∏ i ∈ Finset.univ.filter (j < ·), Y i ω) :=
    funext fun ω => fin_prod_sub_fin_prod (fun i => X i ω) (fun i => Y i ω)
  rw [htele, integral_finset_sum]
  swap
  · intro j _
    obtain ⟨B1, hB1⟩ := hprod_bdd X (Finset.univ.filter (· < j)) hX_bdd
    obtain ⟨B2, hB2⟩ := hprod_bdd Y (Finset.univ.filter (j < ·)) hY_bdd
    obtain ⟨BX, hBX⟩ := hX_bdd j
    obtain ⟨BY, hBY⟩ := hY_bdd j
    refine hint_of_bdd (((Finset.measurable_prod _ fun i _ => hX_meas i).mul
      ((hX_meas j).sub (hY_meas j))).mul (Finset.measurable_prod _ fun i _ => hY_meas i))
      ⟨max B1 0 * (max BX 0 + max BY 0) * max B2 0, fun ω => ?_⟩
    rw [abs_mul, abs_mul]
    have h1 : |∏ i ∈ Finset.univ.filter (· < j), X i ω| ≤ max B1 0 := (hB1 ω).trans (le_max_left _ _)
    have h2 : |X j ω - Y j ω| ≤ max BX 0 + max BY 0 :=
      (abs_sub _ _).trans (add_le_add ((hBX ω).trans (le_max_left _ _)) ((hBY ω).trans (le_max_left _ _)))
    have h3 : |∏ i ∈ Finset.univ.filter (j < ·), Y i ω| ≤ max B2 0 := (hB2 ω).trans (le_max_left _ _)
    exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)) h3 (abs_nonneg _) (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm_bd : ∀ j : Fin ℓ,
      |∫ ω, (∏ i ∈ Finset.univ.filter (· < j), X i ω) * (X j ω - Y j ω) *
        (∏ i ∈ Finset.univ.filter (j < ·), Y i ω) ∂μ| ≤ 2 * M ^ ℓ * √δ := by
    intro j
    let P : Ω → ℝ := fun ω =>
      |∏ i ∈ Finset.univ.filter (· < j), X i ω| * |∏ i ∈ Finset.univ.filter (j < ·), Y i ω|
    let D : Ω → ℝ := fun ω => |X j ω - Y j ω|
    have hP_meas : Measurable P :=
      (continuous_abs.measurable.comp (Finset.measurable_prod _ fun i _ => hX_meas i)).mul
        (continuous_abs.measurable.comp (Finset.measurable_prod _ fun i _ => hY_meas i))
    have hD_meas : Measurable D := continuous_abs.measurable.comp ((hX_meas j).sub (hY_meas j))
    obtain ⟨B1, hB1⟩ := hprod_bdd X (Finset.univ.filter (· < j)) hX_bdd
    obtain ⟨B2, hB2⟩ := hprod_bdd Y (Finset.univ.filter (j < ·)) hY_bdd
    obtain ⟨BX, hBX⟩ := hX_bdd j
    obtain ⟨BY, hBY⟩ := hY_bdd j
    have hP_bdd : ∃ B, ∀ ω, |P ω| ≤ B := ⟨max B1 0 * max B2 0, fun ω => by
      rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      exact mul_le_mul ((hB1 ω).trans (le_max_left _ _)) ((hB2 ω).trans (le_max_left _ _))
        (abs_nonneg _) (le_max_right _ _)⟩
    have hD_bdd : ∃ B, ∀ ω, |D ω| ≤ B := ⟨max BX 0 + max BY 0, fun ω => by
      rw [abs_of_nonneg (abs_nonneg _)]
      exact (abs_sub _ _).trans (add_le_add ((hBX ω).trans (le_max_left _ _)) ((hBY ω).trans (le_max_left _ _)))⟩
    have habs_int : |∫ ω, (∏ i ∈ Finset.univ.filter (· < j), X i ω) * (X j ω - Y j ω) *
        (∏ i ∈ Finset.univ.filter (j < ·), Y i ω) ∂μ| ≤
        ∫ ω, (P ω * √(D ω)) * √(D ω) ∂μ := by
      refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp only [P, D]
      rw [abs_mul, abs_mul, mul_assoc (|∏ i with i < j, X i ω| * |∏ i with j < i, Y i ω|),
        Real.mul_self_sqrt (abs_nonneg _)]
      ring
    -- Apply Cauchy–Schwarz in L²(μ) to `f₁ = P * √D` and `f₂ = √D`.
    have hf1_mem : MemLp (fun ω => P ω * √(D ω)) (ENNReal.ofReal 2) μ := by
      obtain ⟨BP, hBP⟩ := hP_bdd
      obtain ⟨BD, hBD⟩ := hD_bdd
      refine MemLp.of_bound (hP_meas.mul (Real.continuous_sqrt.measurable.comp hD_meas)).aestronglyMeasurable
        (max BP 0 * √(max BD 0)) (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul ((hBP ω).trans (le_max_left _ _))
        (Real.sqrt_le_sqrt ((le_abs_self (D ω)).trans ((hBD ω).trans (le_max_left _ _))))
        (Real.sqrt_nonneg _) (le_max_right _ _)
    have hf2_mem : MemLp (fun ω => √(D ω)) (ENNReal.ofReal 2) μ := by
      obtain ⟨BD, hBD⟩ := hD_bdd
      refine MemLp.of_bound (Real.continuous_sqrt.measurable.comp hD_meas).aestronglyMeasurable
        (√(max BD 0)) (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt ((le_abs_self (D ω)).trans ((hBD ω).trans (le_max_left _ _)))
    have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
      (p := 2) (q := 2) (by constructor <;> norm_num)
      (Eventually.of_forall fun ω => mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.sqrt_nonneg _))
      (Eventually.of_forall fun ω => Real.sqrt_nonneg (D ω))
      hf1_mem hf2_mem
    -- Simplify `((∫ (P * √D)^2)^(1/2)) * ((∫ (√D)^2)^(1/2))`.
    have h1_int : ∫ ω, (P ω * √(D ω)) ^ (2 : ℝ) ∂μ ≤ 2 * M ^ (2 * ℓ) := by
      have hpow2 : ∀ ω, (P ω * √(D ω)) ^ (2 : ℝ) = P ω ^ 2 * D ω := fun ω => by
        rw [Real.rpow_two, mul_pow, Real.sq_sqrt (abs_nonneg _)]
      simp_rw [hpow2]
      -- Bound `P ω ^ 2 * D ω ≤ P ω ^ 2 * |X j ω| + P ω ^ 2 * |Y j ω|` and apply AM-GM!
      let Z : Fin ℓ → Ω → ℝ := fun i ω => if i < j then |X i ω| else |Y i ω|
      have hP_eq : ∀ ω, P ω ^ 2 = ∏ i ∈ Finset.univ.erase j, Z i ω ^ 2 := fun ω => by
        dsimp [P]
        rw [mul_pow, sq_abs, sq_abs, ← Finset.prod_pow, ← Finset.prod_pow]
        have hunion : Finset.univ.erase j =
            Finset.univ.filter (· < j) ∪ Finset.univ.filter (j < ·) := by
          ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and,
            Finset.mem_union, Finset.mem_filter]; exact ne_iff_lt_or_gt
        have hdisj : Disjoint (Finset.univ.filter (· < j)) (Finset.univ.filter (j < ·)) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
        rw [hunion, Finset.prod_union hdisj]
        congr 1
        · refine Finset.prod_congr rfl fun i hi => ?_
          simp only [Finset.mem_filter] at hi
          simp [Z, hi.2]
        · refine Finset.prod_congr rfl fun i hi => ?_
          simp only [Finset.mem_filter] at hi
          have hnot : ¬ i < j := lt_asymm hi.2
          simp [Z, hnot]
      have hpt : ∀ ω, P ω ^ 2 * D ω ≤
          (∑ i ∈ Finset.univ.erase j, (2 / (ℓ : ℝ)) * Z i ω ^ (2 * ℓ)) +
          (1 / (2 * (ℓ : ℝ))) * |X j ω| ^ (2 * ℓ) +
          (1 / (2 * (ℓ : ℝ))) * |Y j ω| ^ (2 * ℓ) + 1 / (ℓ : ℝ) := fun ω => by
        have hD_tri : D ω ≤ |X j ω| + |Y j ω| := abs_sub _ _
        have h1 : P ω ^ 2 * D ω ≤ P ω ^ 2 * |X j ω| + P ω ^ 2 * |Y j ω| := by
          nlinarith [sq_nonneg (P ω)]
        let zX : Fin ℓ → ℝ := fun i => if i = j then |X j ω| else Z i ω
        let zY : Fin ℓ → ℝ := fun i => if i = j then |Y j ω| else Z i ω
        have hX_amgm := prod_sq_mul_le_amgm hℓ j zX (fun i => by dsimp [zX, Z]; split_ifs <;> exact abs_nonneg _)
        have hY_amgm := prod_sq_mul_le_amgm hℓ j zY (fun i => by dsimp [zY, Z]; split_ifs <;> exact abs_nonneg _)
        have hprodX : ∏ i ∈ Finset.univ.erase j, zX i ^ 2 = P ω ^ 2 := by
          rw [hP_eq ω]; exact Finset.prod_congr rfl fun i hi => by simp [zX, Finset.ne_of_mem_erase hi]
        have hprodY : ∏ i ∈ Finset.univ.erase j, zY i ^ 2 = P ω ^ 2 := by
          rw [hP_eq ω]; exact Finset.prod_congr rfl fun i hi => by simp [zY, Finset.ne_of_mem_erase hi]
        have hsumX : ∑ i ∈ Finset.univ.erase j, (1 / (ℓ : ℝ)) * zX i ^ (2 * ℓ) =
            ∑ i ∈ Finset.univ.erase j, (1 / (ℓ : ℝ)) * Z i ω ^ (2 * ℓ) :=
          Finset.sum_congr rfl fun i hi => by simp [zX, Finset.ne_of_mem_erase hi]
        have hsumY : ∑ i ∈ Finset.univ.erase j, (1 / (ℓ : ℝ)) * zY i ^ (2 * ℓ) =
            ∑ i ∈ Finset.univ.erase j, (1 / (ℓ : ℝ)) * Z i ω ^ (2 * ℓ) :=
          Finset.sum_congr rfl fun i hi => by simp [zY, Finset.ne_of_mem_erase hi]
        rw [hprodX, hsumX] at hX_amgm
        rw [hprodY, hsumY] at hY_amgm
        simp only [zX, zY, ite_true] at hX_amgm hY_amgm
        have hsum2 : (∑ i ∈ Finset.univ.erase j, (1 / (ℓ : ℝ)) * Z i ω ^ (2 * ℓ)) +
            (∑ i ∈ Finset.univ.erase j, (1 / (ℓ : ℝ)) * Z i ω ^ (2 * ℓ)) =
            ∑ i ∈ Finset.univ.erase j, (2 / (ℓ : ℝ)) * Z i ω ^ (2 * ℓ) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        have hhalf : 1 / (2 * (ℓ : ℝ)) + 1 / (2 * (ℓ : ℝ)) = 1 / (ℓ : ℝ) := by ring
        linarith
      have hZ_int : ∀ i : Fin ℓ, Integrable (fun ω => Z i ω ^ (2 * ℓ)) μ := fun i => by
        dsimp [Z]
        split_ifs
        · obtain ⟨B, hB⟩ := hX_bdd i
          exact hint_of_bdd ((continuous_abs.measurable.comp (hX_meas i)).pow_const _) ⟨(max B 0) ^ (2 * ℓ), fun ω => by
            rw [abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
            exact pow_le_pow_left₀ (abs_nonneg _) ((hB ω).trans (le_max_left _ _)) _⟩
        · obtain ⟨B, hB⟩ := hY_bdd i
          exact hint_of_bdd ((continuous_abs.measurable.comp (hY_meas i)).pow_const _) ⟨(max B 0) ^ (2 * ℓ), fun ω => by
            rw [abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
            exact pow_le_pow_left₀ (abs_nonneg _) ((hB ω).trans (le_max_left _ _)) _⟩
      have hZ_mom : ∀ i : Fin ℓ, ∫ ω, Z i ω ^ (2 * ℓ) ∂μ ≤ M ^ (2 * ℓ) := fun i => by
        dsimp [Z]; split_ifs
        · exact hX_mom i
        · exact hY_mom i
      have hXj_int : Integrable (fun ω => |X j ω| ^ (2 * ℓ)) μ :=
        hint_of_bdd ((continuous_abs.measurable.comp (hX_meas j)).pow_const _) ⟨(max BX 0) ^ (2 * ℓ), fun ω => by
          rw [abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
          exact pow_le_pow_left₀ (abs_nonneg _) ((hBX ω).trans (le_max_left _ _)) _⟩
      have hYj_int : Integrable (fun ω => |Y j ω| ^ (2 * ℓ)) μ :=
        hint_of_bdd ((continuous_abs.measurable.comp (hY_meas j)).pow_const _) ⟨(max BY 0) ^ (2 * ℓ), fun ω => by
          rw [abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
          exact pow_le_pow_left₀ (abs_nonneg _) ((hBY ω).trans (le_max_left _ _)) _⟩
      have hlhs_int : Integrable (fun ω => P ω ^ 2 * D ω) μ := by
        obtain ⟨BP, hBP⟩ := hP_bdd
        obtain ⟨BD, hBD⟩ := hD_bdd
        exact hint_of_bdd ((hP_meas.pow_const 2).mul hD_meas) ⟨(max BP 0) ^ 2 * max BD 0, fun ω => by
          rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (abs_nonneg _)]
          exact mul_le_mul (by
            have h1 : |P ω| ≤ max BP 0 := (hBP ω).trans (le_max_left _ _)
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2)
            ((le_abs_self (D ω)).trans ((hBD ω).trans (le_max_left _ _)))
            (abs_nonneg _) (by positivity)⟩
      have hint_sumZ : Integrable (fun ω => ∑ i ∈ Finset.univ.erase j, (2 / (ℓ : ℝ)) * Z i ω ^ (2 * ℓ)) μ :=
        integrable_finsetSum _ fun i _ => (hZ_int i).const_mul _
      have hint_1 : Integrable (fun ω =>
          (∑ i ∈ Finset.univ.erase j, (2 / (ℓ : ℝ)) * Z i ω ^ (2 * ℓ)) +
          (1 / (2 * (ℓ : ℝ))) * |X j ω| ^ (2 * ℓ)) μ :=
        hint_sumZ.add (hXj_int.const_mul _)
      have hint_2 : Integrable (fun ω =>
          ((∑ i ∈ Finset.univ.erase j, (2 / (ℓ : ℝ)) * Z i ω ^ (2 * ℓ)) +
          (1 / (2 * (ℓ : ℝ))) * |X j ω| ^ (2 * ℓ)) +
          (1 / (2 * (ℓ : ℝ))) * |Y j ω| ^ (2 * ℓ)) μ :=
        hint_1.add (hYj_int.const_mul _)
      have hrhs_int : Integrable (fun ω =>
          (∑ i ∈ Finset.univ.erase j, (2 / (ℓ : ℝ)) * Z i ω ^ (2 * ℓ)) +
          (1 / (2 * (ℓ : ℝ))) * |X j ω| ^ (2 * ℓ) +
          (1 / (2 * (ℓ : ℝ))) * |Y j ω| ^ (2 * ℓ) + 1 / (ℓ : ℝ)) μ :=
        hint_2.add (integrable_const _)
      refine (integral_mono hlhs_int hrhs_int hpt).trans ?_
      rw [integral_add hint_2 (integrable_const _),
          integral_add hint_1 (hYj_int.const_mul _),
          integral_add hint_sumZ (hXj_int.const_mul _),
          integral_finsetSum _ fun i _ => (hZ_int i).const_mul _]
      simp_rw [integral_const_mul]
      rw [integral_const, probReal_univ, one_smul]
      have hsum_Z : ∑ i ∈ Finset.univ.erase j, (2 / (ℓ : ℝ)) * ∫ ω, Z i ω ^ (2 * ℓ) ∂μ ≤
          ((ℓ : ℝ) - 1) * ((2 / (ℓ : ℝ)) * M ^ (2 * ℓ)) := by
        calc ∑ i ∈ Finset.univ.erase j, (2 / (ℓ : ℝ)) * ∫ ω, Z i ω ^ (2 * ℓ) ∂μ
            ≤ ∑ _i ∈ Finset.univ.erase j, (2 / (ℓ : ℝ)) * M ^ (2 * ℓ) :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hZ_mom i) (by positivity)
          _ = ((Finset.univ.erase j).card : ℝ) * ((2 / (ℓ : ℝ)) * M ^ (2 * ℓ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((ℓ : ℝ) - 1) * ((2 / (ℓ : ℝ)) * M ^ (2 * ℓ)) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
              congr 1; simpa using Nat.cast_sub (R := ℝ) hℓ
      have h1_le_M : (1 : ℝ) ≤ M ^ (2 * ℓ) := one_le_pow₀ hM
      have hXm : (1 / (2 * (ℓ : ℝ))) * ∫ ω, |X j ω| ^ (2 * ℓ) ∂μ ≤
          (1 / (2 * (ℓ : ℝ))) * M ^ (2 * ℓ) :=
        mul_le_mul_of_nonneg_left (hX_mom j) (by positivity)
      have hYm : (1 / (2 * (ℓ : ℝ))) * ∫ ω, |Y j ω| ^ (2 * ℓ) ∂μ ≤
          (1 / (2 * (ℓ : ℝ))) * M ^ (2 * ℓ) :=
        mul_le_mul_of_nonneg_left (hY_mom j) (by positivity)
      have hconst_le : 1 / (ℓ : ℝ) ≤ (1 / (ℓ : ℝ)) * M ^ (2 * ℓ) := by
        simpa using mul_le_mul_of_nonneg_left h1_le_M (by positivity : (0 : ℝ) ≤ 1 / (ℓ : ℝ))
      have halg : ((ℓ : ℝ) - 1) * ((2 / (ℓ : ℝ)) * M ^ (2 * ℓ)) +
          (1 / (2 * (ℓ : ℝ))) * M ^ (2 * ℓ) +
          (1 / (2 * (ℓ : ℝ))) * M ^ (2 * ℓ) +
          (1 / (ℓ : ℝ)) * M ^ (2 * ℓ) = 2 * M ^ (2 * ℓ) := by
        field_simp; ring
      linarith
    have h2_int : ∫ ω, (√(D ω)) ^ (2 : ℝ) ∂μ ≤ δ := by
      have hpow2 : ∀ ω, (√(D ω)) ^ (2 : ℝ) = D ω := fun ω => by
        rw [Real.rpow_two, Real.sq_sqrt (abs_nonneg _)]
      simp_rw [hpow2]
      exact hL1 j
    have hcs' : ∫ ω, (P ω * √(D ω)) * √(D ω) ∂μ ≤ √(2 * M ^ (2 * ℓ)) * √δ := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hcs
      exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt h1_int) (Real.sqrt_le_sqrt h2_int)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hsqrt_bd : √(2 * M ^ (2 * ℓ)) ≤ 2 * M ^ ℓ := by
      rw [Real.sqrt_mul (by norm_num), show M ^ (2 * ℓ) = (M ^ ℓ) ^ 2 by rw [← pow_mul, mul_comm],
        Real.sqrt_sq (pow_nonneg hM_pos.le ℓ)]
      have hsqrt2 : √2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact mul_le_mul_of_nonneg_right hsqrt2 (pow_nonneg hM_pos.le ℓ)
    exact (habs_int.trans hcs').trans (mul_le_mul_of_nonneg_right hsqrt_bd (Real.sqrt_nonneg _))
  calc ∑ j : Fin ℓ, |∫ ω, (∏ i ∈ Finset.univ.filter (· < j), X i ω) * (X j ω - Y j ω) *
          (∏ i ∈ Finset.univ.filter (j < ·), Y i ω) ∂μ|
      ≤ ∑ _j : Fin ℓ, (2 * M ^ ℓ * √δ) := Finset.sum_le_sum fun j _ => hterm_bd j
    _ = 2 * (ℓ : ℝ) * M ^ ℓ * √δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Theorem 3.1 Step 3 (Dominated exponential series convergence from Wick bounds):**
if a sequence/family of expectations `a : ι → ℕ → ℝ` satisfies `Tendsto (fun i => a i m) l (𝓝 (L m))`
for every `m : ℕ`, with uniform dominating bound `|a i m| ≤ B m` where `Summable (fun m => B m / m!)`,
then `Tendsto (fun i => ∑' m : ℕ, a i m / (m.factorial : ℝ)) l (𝓝 (∑' m : ℕ, L m / (m.factorial : ℝ)))`! -/
theorem sec3_step3_exp_series_tendsto {ι : Type*} {l : Filter ι}
    (a : ι → ℕ → ℝ) (L B : ℕ → ℝ)
    (hlim : ∀ m : ℕ, Tendsto (fun i => a i m) l (𝓝 (L m)))
    (hdom : ∀ᶠ i in l, ∀ m : ℕ, |a i m| ≤ B m)
    (hsum : Summable fun m : ℕ => B m / (m.factorial : ℝ)) :
    Tendsto (fun i => ∑' m : ℕ, a i m / (m.factorial : ℝ)) l
      (𝓝 (∑' m : ℕ, L m / (m.factorial : ℝ))) := by
  refine tendsto_tsum_of_dominated_convergence hsum
    (fun m => (hlim m).div_const (m.factorial : ℝ)) ?_
  filter_upwards [hdom] with i hi m
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hfac_pos]
  exact div_le_div_of_nonneg_right (hi m) hfac_pos.le

/-- **Theorem 3.1 Step 5 (Non-vacuum lower bound):**
for any `pMinus > 0`, `c > 0`, `C ≥ 0`, if `cov : ℝ → ℝ` satisfies
`c * r ^ (-pMinus) - C ≤ cov r` for all `r ∈ (0, 1]`, then there exists `r ∈ (0, 1]`
with `0 < cov r`! -/
theorem sec3_step5_nonvacuum_pos {pMinus c C : ℝ} (hp : 0 < pMinus) (hc : 0 < c) (hC : 0 ≤ C)
    (cov : ℝ → ℝ) (hcov : ∀ r : ℝ, 0 < r → r ≤ 1 → c * r ^ (-pMinus) - C ≤ cov r) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < cov r := by
  let r : ℝ := min 1 ((c / (2 * (C + 1))) ^ (1 / pMinus))
  have hr_pos : 0 < r := by
    dsimp [r]
    exact lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  have hr_le1 : r ≤ 1 := min_le_left _ _
  refine ⟨r, hr_pos, hr_le1, ?_⟩
  have hr_le : r ≤ (c / (2 * (C + 1))) ^ (1 / pMinus) := min_le_right _ _
  have hpow : r ^ pMinus ≤ c / (2 * (C + 1)) := by
    have h1 := Real.rpow_le_rpow hr_pos.le hr_le hp.le
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ c / (2 * (C + 1)))] at h1
    have hmul : (1 / pMinus) * pMinus = 1 := one_div_mul_cancel hp.ne'
    rwa [hmul, Real.rpow_one] at h1
  have hrp_pos : 0 < r ^ pMinus := Real.rpow_pos_of_pos hr_pos pMinus
  have hinv : 2 * (C + 1) / c ≤ (r ^ pMinus)⁻¹ := by
    have h2 : r ^ pMinus * (2 * (C + 1)) ≤ c := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (C + 1))).mp hpow
    rw [div_le_iff₀ hc]
    have h3 : 2 * (C + 1) ≤ (r ^ pMinus)⁻¹ * c := by
      calc 2 * (C + 1)
          = (r ^ pMinus)⁻¹ * (r ^ pMinus * (2 * (C + 1))) := by
            rw [← mul_assoc, inv_mul_cancel₀ hrp_pos.ne', one_mul]
        _ ≤ (r ^ pMinus)⁻¹ * c := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hrp_pos.le)
    linarith
  have hneg : r ^ (-pMinus) = (r ^ pMinus)⁻¹ := Real.rpow_neg hr_pos.le pMinus
  have hmul_c : 2 * (C + 1) ≤ c * r ^ (-pMinus) := by
    rw [hneg]
    have := mul_le_mul_of_nonneg_left hinv hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  linarith [hcov r hr_pos hr_le1]

end IsingOrderedGap.Sec3ThreeLawsCore
