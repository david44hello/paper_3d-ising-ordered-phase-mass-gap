-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Defs.Core
public import IsingOrderedGap.Defs.Inputs
public import IsingOrderedGap.Proofs.LowTempInvDist
public import IsingOrderedGap.Proofs.Ising.Finite
public import IsingOrderedGap.Proofs.Ising.Griffiths
public import IsingOrderedGap.Proofs.Ising.GHS
public import IsingOrderedGap.Proofs.Ising.DingSongSun
public import IsingOrderedGap.Proofs.Ising.Exponential
public import IsingOrderedGap.Proofs.Ising.FieldMoments
public import IsingOrderedGap.Proofs.LebowitzPfister
public import IsingOrderedGap.Proofs.DiscreteIsoperimetry
public import IsingOrderedGap.Proofs.AppA1_JoiningCore
public import IsingOrderedGap.Proofs.AppA1_Local261GSteps
public import IsingOrderedGap.Proofs.AppA1_Local261GProof
public import IsingOrderedGap.Proofs.AppA2_OrderCutAndBlock
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Appendix A.1 and Proposition A.9 of the paper (version 3)

The main deductions are conditional on Stage1PublishedInputs and
AppAPriorPaperCitations. The joining and separator arguments are proved separately.

## Summary of Contents
1. **Unconditional Finite-Graph Ising Identities & Correlation Inequalities**:
   - `criticalCoupling_nonneg`: `0 ≤ criticalCoupling`.
   - `cov_spin_pair_eq_two_p_one_sub_p_delta`: eq. `(A.2)` (`join:Delta`) exact two-ghost
     covariance identity `Cov_F(σ_s σ_g, f) = 2 p (1 - p) Δ_F(f)`.
   - `ghs_cov_antitone_field` & `ghs_plus_minus_free_le_prod_mean`: GHS covariance monotonicity in
     nonnegative fields (Fact (b) of Section A.2) and `G^+ - G^f ≤ m^+ m^+` (`(J1)`).
   - `dss_var_linearSpin_le_zero_field`: Ding–Song–Sun Corollary 1.3 (`Var_{J, g}(σ(φ)) ≤ G_{J, 0}(φ, φ)`
     in arbitrary external fields `g`, Fact (a) of Section A.2).
   - `ginibre_abs_one_two_three_le` & `ghs_three_spin_le_sum_pair_mean`: Ginibre and GHS 3-spin
     bounds for eq. `(A.23)` (`order:three`).
   - `fourth_moment_linearSpin_le_sq_secondMoment`: zero-field 4th-moment bound
     `E[σ(φ)^4] ≤ 48 exp(1/2) (E[σ(φ)^2])^2` for Lemma A.5 and Proposition A.13.
   - `two_copy_pq_split_finite`: unconditional two-copy `(s, d)` decomposition proving
     eq. `(A.26)` (`order:split`) and `0 ≤ M_twoCopy ≤ H_a` for Proposition A.13.
2. **Homogeneous-Cube Estimates `(J1)–(J3)`, Lemma A.3 Shift `(A.3)`, and `LowTemp` Fact (c)**:
   - `j1_homogeneous_pair_sandwich` & `j1_pair_diff_and_comparability`: `(J1)` eq. `(A.2b)` (`join:pair`).
   - `j2_condMean_bound` & `j2_far_pair_bound`: `(J2)` conditional-mean and far-mark pair bounds.
   - `j3_markov_cross_ratio_bound`: `(J3)` Markov shell-conditioning cross-ratio bound on `J ⊂ F`.
   - `lem_A_3_join_shift`: Lemma A.3 eq. `(A.3)` (`join:shift`).
   - `fact_c_lowtemp_weighted_cov`: Section A.2 Fact (c) (`∑_y V(y) T_β(x, y) ≤ C_D A_r / L` and
     `Var_β σ(V) ≤ C_D A_r / L` for all `L ≥ 1`) proved from `lowtemp_decay_inv_dist`.
3. **Appendix A.1 (`Lemmas A.3–A.7`, `Theorems A.1–A.2`) and `Proposition A.9` (`order:join`)**:
   - `lem_A_3_band_cut`, `lem_A_4_two_currents` (`join:rows`), `lem_A_5_short_arm` (`join:tail`),
     `lem_A_6_crossing` (`join:pairtail`), `lem_A_7_join_bond_full` (`join:bond`),
   - `ThmA1JoinOne`, `ThmA2JoinTwo`, `thm_A_1_join_one` (`join:main`), `thm_A_2_join_two`
     (`join:two`), matching `AppA2_OrderPropA14.{ThmA1JoinOne, ThmA2JoinTwo}` verbatim,
   - `prop_A_9_order_join` (`order:join`).
-/

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators ENNReal

namespace IsingOrderedGap.AppAFull

/-! ### 1. Unconditional Finite-Graph Ising Identities & Correlation Inequalities -/

/-- `criticalCoupling ≥ 0` directly from its definition in `Core.lean`. -/
theorem criticalCoupling_nonneg : 0 ≤ criticalCoupling := by
  unfold criticalCoupling
  by_cases hne : ({β : ℝ | 0 ≤ β ∧ ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, c ≤ plusMean β r}).Nonempty
  · exact le_csInf hne fun β hβ => hβ.1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

private lemma spin_mul_eq_ite_beq (a b : Bool) :
    spin a * spin b = if (a == b) = true then 1 else -1 := by
  cases a <;> cases b <;> norm_num [spin]

/-- Probability `p = P_F(σ_s = σ_g)` on a finite ferromagnetic graph `F`. -/
noncomputable def signMatchProb {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (s g : V) : ℝ :=
  F.expect (fun σ => if (σ s == σ g) = true then 1 else 0)

/-- **Equation `(A.2)` (`join:Delta`):**
On any finite ferromagnetic graph `F : FiniteGraph V`, for any vertices `s, g : V` such that
`p = signMatchProb F s g` satisfies `0 < p` and `p < 1`, and for EVERY observable
`f : (V → Bool) → ℝ`:
  `Cov_F(σ_s σ_g, f) = 2 * p * (1 - p) * (F.condMeanSign s g true f - F.condMeanSign s g false f)`. -/
theorem cov_spin_pair_eq_two_p_one_sub_p_delta {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (s g : V) (f : (V → Bool) → ℝ)
    (hp0 : 0 < signMatchProb F s g) (hp1 : signMatchProb F s g < 1) :
    let p := signMatchProb F s g
    F.cov (fun σ => spin (σ s) * spin (σ g)) f =
      2 * p * (1 - p) * (F.condMeanSign s g true f - F.condMeanSign s g false f) := by
  intro p
  let Z := partitionFn F.J (fun _ => 0)
  have hZ_pos : 0 < Z := partitionFn_pos F.J (fun _ => 0)
  let Wp := ∑ σ : V → Bool, if (σ s == σ g) = true then weight F.J 0 σ else 0
  let Wm := ∑ σ : V → Bool, if (σ s == σ g) = false then weight F.J 0 σ else 0
  let Np := ∑ σ : V → Bool, if (σ s == σ g) = true then weight F.J 0 σ * f σ else 0
  let Nm := ∑ σ : V → Bool, if (σ s == σ g) = false then weight F.J 0 σ * f σ else 0
  have hw0 : (0 : V → ℝ) = (fun _ => 0) := rfl
  have hWp_add_Wm : Wp + Wm = Z := by
    dsimp [Wp, Wm, Z, partitionFn]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    cases (σ s == σ g) <;> simp [hw0]
  have hp_eq : p = Wp / Z := by
    dsimp [p, signMatchProb, FiniteGraph.expect, gibbsMean, Wp, Z]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    cases (σ s == σ g) <;> simp [hw0]
  have h1p_eq : 1 - p = Wm / Z := by
    rw [hp_eq]
    field_simp [hZ_pos.ne']
    linarith [hWp_add_Wm]
  have hWp_pos : 0 < Wp := by
    have : 0 < Wp / Z := hp_eq ▸ hp0
    exact (div_pos_iff_of_pos_right hZ_pos).mp this
  have hWm_pos : 0 < Wm := by
    have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
    have : 0 < Wm / Z := h1p_eq ▸ h1p_pos
    exact (div_pos_iff_of_pos_right hZ_pos).mp this
  have hsum_f : (∑ σ : V → Bool, weight F.J (fun _ => 0) σ * f σ) = Np + Nm := by
    dsimp [Np, Nm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    cases (σ s == σ g) <;> simp [hw0]
  have hsum_sg : (∑ σ : V → Bool, weight F.J (fun _ => 0) σ * (spin (σ s) * spin (σ g))) =
      Wp - Wm := by
    dsimp [Wp, Wm]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [spin_mul_eq_ite_beq]
    cases (σ s == σ g) <;> simp [hw0]
  have hsum_sgf :
      (∑ σ : V → Bool, weight F.J (fun _ => 0) σ * ((spin (σ s) * spin (σ g)) * f σ)) =
      Np - Nm := by
    dsimp [Np, Nm]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [spin_mul_eq_ite_beq]
    cases (σ s == σ g) <;> simp [hw0]
  have hcond_t : F.condMeanSign s g true f = Np / Wp := rfl
  have hcond_f : F.condMeanSign s g false f = Nm / Wm := rfl
  unfold FiniteGraph.cov gibbsCov gibbsMean
  change (∑ σ : V → Bool, weight F.J (fun _ => 0) σ * ((spin (σ s) * spin (σ g)) * f σ)) / Z -
      ((∑ σ : V → Bool, weight F.J (fun _ => 0) σ * (spin (σ s) * spin (σ g))) / Z) *
        ((∑ σ : V → Bool, weight F.J (fun _ => 0) σ * f σ) / Z) =
    2 * p * (1 - p) * (F.condMeanSign s g true f - F.condMeanSign s g false f)
  rw [hsum_sgf, hsum_sg, hsum_f, h1p_eq, hp_eq, hcond_t, hcond_f]
  field_simp [hZ_pos.ne', hWp_pos.ne', hWm_pos.ne']
  rw [← hWp_add_Wm]
  ring

/-- Derivative of `s ↦ gibbsMean J (g + s • h) F` is `gibbsCov J (g + t • h) F (linearSpin h)`. -/
theorem hasDerivAt_gibbsMean_add_field {V : Type*} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (g h : V → ℝ) (F : (V → Bool) → ℝ) (t : ℝ) :
    HasDerivAt (fun s => gibbsMean J (fun v => g v + s * h v) F)
      (gibbsCov J (fun v => g v + t * h v) F (linearSpin h)) t := by
  have hw_eq : ∀ (s : ℝ) (σ : V → Bool),
      weight J (fun v => g v + s * h v) σ = weight J g σ * Real.exp (s * linearSpin h σ) := by
    intro s σ
    rw [weight, weight, ← Real.exp_add]
    congr 1
    simp only [interaction, linearSpin, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    ring
  have hnum_d : ∀ G : (V → Bool) → ℝ,
      HasDerivAt (fun s => ∑ σ : V → Bool, weight J (fun v => g v + s * h v) σ * G σ)
        (∑ σ : V → Bool, weight J (fun v => g v + t * h v) σ * (G σ * linearSpin h σ)) t := by
    intro G
    refine HasDerivAt.fun_sum fun σ _ => ?_
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (s * linearSpin h σ))
        (Real.exp (t * linearSpin h σ) * (1 * linearSpin h σ)) t :=
      ((hasDerivAt_id t).mul_const (linearSpin h σ)).exp
    have hmul := (hexp.const_mul (weight J g σ)).mul_const (G σ)
    refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun s => by dsimp; rw [hw_eq]) |>.congr_deriv ?_
    rw [hw_eq t σ]
    ring
  have hF := hnum_d F
  have h1 := hnum_d (fun _ => 1)
  have hZ_eq : (fun s => ∑ σ : V → Bool, weight J (fun v => g v + s * h v) σ * 1) =
      (fun s => partitionFn J (fun v => g v + s * h v)) := by
    funext s; simp [partitionFn]
  rw [hZ_eq] at h1
  have hZ_pos : 0 < partitionFn J (fun v => g v + t * h v) := partitionFn_pos _ _
  have hquot := hF.div h1 hZ_pos.ne'
  refine hquot.congr_deriv ?_
  unfold gibbsCov gibbsMean
  simp only [one_mul]
  field_simp [hZ_pos.ne']

/-- **GHS covariance monotonicity (Section A.2 Fact (b)):**
On any finite ferromagnetic Ising model `(V, J)` (`0 ≤ J`), raising a nonnegative field `g ≥ 0`
by `h ≥ 0` does not increase the covariance of any two spins `σ_x, σ_y`:
  `Cov_{J, g + h}(σ_x, σ_y) ≤ Cov_{J, g}(σ_x, σ_y)`. -/
theorem ghs_cov_antitone_field {V : Type*} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v)
    (g h : V → ℝ) (hg : ∀ v, 0 ≤ g v) (hh : ∀ v, 0 ≤ h v) (x y : V) :
    gibbsCov J (fun v => g v + h v) (fun σ => spin (σ x)) (fun σ => spin (σ y)) ≤
      gibbsCov J g (fun σ => spin (σ x)) (fun σ => spin (σ y)) := by
  let φ : ℝ → ℝ := fun s =>
    gibbsCov J (fun v => g v + s * h v) (fun σ => spin (σ x)) (fun σ => spin (σ y))
  have hφ_deriv : ∀ s : ℝ,
      HasDerivAt φ
        (gibbsCov J (fun v => g v + s * h v) (fun σ => spin (σ x) * spin (σ y)) (linearSpin h) -
          (gibbsCov J (fun v => g v + s * h v) (fun σ => spin (σ x)) (linearSpin h) *
            spinMean J (fun v => g v + s * h v) y +
           spinMean J (fun v => g v + s * h v) x *
            gibbsCov J (fun v => g v + s * h v) (fun σ => spin (σ y)) (linearSpin h))) s := by
    intro s
    have hd_xy := hasDerivAt_gibbsMean_add_field J g h (fun σ => spin (σ x) * spin (σ y)) s
    have hd_x := hasDerivAt_gibbsMean_add_field J g h (fun σ => spin (σ x)) s
    have hd_y := hasDerivAt_gibbsMean_add_field J g h (fun σ => spin (σ y)) s
    exact hd_xy.sub (hd_x.mul hd_y)
  have hanti : AntitoneOn φ (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun s _ => (hφ_deriv s).continuousAt.continuousWithinAt)
      (fun s _ => (hφ_deriv s).differentiableAt.differentiableWithinAt)
      (fun s hs => ?_)
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := interior_subset hs
    rw [(hφ_deriv s).deriv]
    let gs : V → ℝ := fun v => g v + s * h v
    have hgs_nn : ∀ v, 0 ≤ gs v := fun v => add_nonneg (hg v) (mul_nonneg hs_mem.1 (hh v))
    have hcov_lin : ∀ F : (V → Bool) → ℝ,
        gibbsCov J gs F (linearSpin h) =
          ∑ u : V, h u * (gibbsMean J gs (fun σ => F σ * spin (σ u)) -
            gibbsMean J gs F * spinMean J gs u) := by
      intro F
      unfold gibbsCov spinMean
      have h1 : gibbsMean J gs (fun σ => F σ * linearSpin h σ) =
          ∑ u : V, h u * gibbsMean J gs (fun σ => F σ * spin (σ u)) := by
        have hfun : (fun σ => F σ * linearSpin h σ) =
            (fun σ => ∑ u : V, h u * (F σ * spin (σ u))) := by
          funext σ; unfold linearSpin; rw [Finset.mul_sum]; congr 1; ext u; ring
        rw [hfun, gibbsMean_sum]
        exact Finset.sum_congr rfl fun u _ => gibbsMean_const_mul J gs (h u) _
      have h2 : gibbsMean J gs (linearSpin h) =
          ∑ u : V, h u * gibbsMean J gs (fun σ => spin (σ u)) :=
        gibbsMean_linearSpin J gs h
      rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    change gibbsCov J gs (fun σ => spin (σ x) * spin (σ y)) (linearSpin h) -
        (gibbsCov J gs (fun σ => spin (σ x)) (linearSpin h) * spinMean J gs y +
         spinMean J gs x * gibbsCov J gs (fun σ => spin (σ y)) (linearSpin h)) ≤ 0
    rw [hcov_lin (fun σ => spin (σ x) * spin (σ y)),
        hcov_lin (fun σ => spin (σ x)),
        hcov_lin (fun σ => spin (σ y)),
        Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonpos fun u _ => ?_
    have heq :
        h u * (gibbsMean J gs (fun σ => spin (σ x) * spin (σ y) * spin (σ u)) -
          gibbsMean J gs (fun σ => spin (σ x) * spin (σ y)) * spinMean J gs u) -
        (h u * (gibbsMean J gs (fun σ => spin (σ x) * spin (σ u)) -
            gibbsMean J gs (fun σ => spin (σ x)) * spinMean J gs u) * spinMean J gs y +
         spinMean J gs x * (h u * (gibbsMean J gs (fun σ => spin (σ y) * spin (σ u)) -
            gibbsMean J gs (fun σ => spin (σ y)) * spinMean J gs u))) =
        h u * (gibbsMean J gs (fun σ => spin (σ x) * spin (σ y) * spin (σ u))
          - gibbsMean J gs (fun σ => spin (σ x) * spin (σ y)) * spinMean J gs u
          - gibbsMean J gs (fun σ => spin (σ x) * spin (σ u)) * spinMean J gs y
          - gibbsMean J gs (fun σ => spin (σ y) * spin (σ u)) * spinMean J gs x
          + 2 * spinMean J gs x * spinMean J gs y * spinMean J gs u) := by
      unfold spinMean; ring
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos (hh u) (GHS.third_cumulant_nonpos J hJ gs hgs_nn x y u)
  have hle : φ 1 ≤ φ 0 := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hφ1 : φ 1 = gibbsCov J (fun v => g v + h v) (fun σ => spin (σ x)) (fun σ => spin (σ y)) := by
    dsimp [φ]; congr 1; funext v; ring
  have hφ0 : φ 0 = gibbsCov J g (fun σ => spin (σ x)) (fun σ => spin (σ y)) := by
    dsimp [φ]; congr 1; funext v; ring
  rwa [hφ1, hφ0] at hle

/-- **GHS pair-difference bound (`(J1)` core):**
For `0 ≤ J` and `0 ≤ h`, `⟨σ_x σ_y⟩_{J, h} - ⟨σ_x σ_y⟩_{J, 0} ≤ ⟨σ_x⟩_{J, h} * ⟨σ_y⟩_{J, h}`. -/
theorem ghs_plus_minus_free_le_prod_mean {V : Type*} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (h : V → ℝ) (hh : ∀ v, 0 ≤ h v) (x y : V) :
    gibbsMean J h (fun σ => spin (σ x) * spin (σ y)) -
      gibbsMean J (fun _ => 0) (fun σ => spin (σ x) * spin (σ y)) ≤
      spinMean J h x * spinMean J h y := by
  have hcov := ghs_cov_antitone_field J hJ (fun _ => 0) h (fun _ => le_rfl) hh x y
  have h0h : (fun v => (0 : ℝ) + h v) = h := funext fun v => zero_add (h v)
  rw [h0h] at hcov
  unfold gibbsCov at hcov
  have hx0 : gibbsMean J (fun _ => 0) (fun σ => spin (σ x)) = 0 := spinMean_zero_field J x
  have hy0 : gibbsMean J (fun _ => 0) (fun σ => spin (σ y)) = 0 := spinMean_zero_field J y
  rw [hx0, hy0, zero_mul, sub_zero] at hcov
  unfold spinMean
  linarith

/-- **Ding–Song–Sun Corollary 1.3 (Section A.2 Fact (a)):**
On any finite ferromagnetic graph `(V, J)` (`J` symmetric, `J u u = 0`, `0 ≤ J`), in EVERY external
field `g : V → ℝ` (arbitrary signs!) and for EVERY nonnegative weight `φ : V → ℝ` (`0 ≤ φ`),
  `Var_{J, g}(linearSpin φ) ≤ E_{J, 0}[(linearSpin φ)^2]`. -/
theorem dss_var_linearSpin_le_zero_field {V : Type} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (hJ_symm : ∀ u v, J u v = J v u) (hJ_diag : ∀ u, J u u = 0)
    (hJ_nn : ∀ u v, 0 ≤ J u v) (g φ : V → ℝ) (hφ : ∀ v, 0 ≤ φ v) :
    gibbsCov J g (linearSpin φ) (linearSpin φ) ≤ secondMoment J φ := by
  let Ψ : ℝ → ℝ := fun s => gibbsMean J (fun v => g v + s * φ v) (linearSpin φ)
  have hd0 : HasDerivAt Ψ (gibbsCov J g (linearSpin φ) (linearSpin φ)) 0 := by
    have h0 := hasDerivAt_gibbsMean_add_field J g φ (linearSpin φ) 0
    have hfield : (fun v => g v + (0 : ℝ) * φ v) = g := funext fun v => by ring
    rwa [hfield] at h0
  let ε_seq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < ε_seq n := fun n => by dsimp [ε_seq]; positivity
  have hε_tend : Tendsto ε_seq atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => (hε_pos n).ne'⟩
    exact (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1) |>.congr
      fun n => by simp [ε_seq]
  have hε_neg_tend : Tendsto (fun n : ℕ => -ε_seq n) atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => neg_ne_zero.mpr (hε_pos n).ne'⟩
    simpa using (tendsto_nhdsWithin_iff.mp hε_tend).1.neg
  have hlim_pos := (hasDerivAt_iff_tendsto_slope_zero.mp hd0).comp hε_tend
  have hlim_neg := (hasDerivAt_iff_tendsto_slope_zero.mp hd0).comp hε_neg_tend
  have hlim_symm : Tendsto
      (fun n : ℕ => ((1 : ℝ) / 2) * ((ε_seq n)⁻¹ * (Ψ (ε_seq n) - Ψ (-ε_seq n))))
      atTop (𝓝 (gibbsCov J g (linearSpin φ) (linearSpin φ))) := by
    have hadd := (hlim_pos.add hlim_neg).const_mul ((1 : ℝ) / 2)
    have hval : ((1 : ℝ) / 2) * (gibbsCov J g (linearSpin φ) (linearSpin φ) +
        gibbsCov J g (linearSpin φ) (linearSpin φ)) =
        gibbsCov J g (linearSpin φ) (linearSpin φ) := by ring
    rw [hval] at hadd
    refine hadd.congr fun n => ?_
    have hne : ε_seq n ≠ 0 := (hε_pos n).ne'
    dsimp [Function.comp_apply, slope]
    simp only [zero_add]
    field_simp [hne]
    ring
  refine le_of_tendsto hlim_symm (Eventually.of_forall fun n => ?_)
  have hε := hε_pos n
  -- Apply `dingSongSunComparison` with `h = ε_seq n • φ`
  have hdss_step : Ψ (ε_seq n) - Ψ (-ε_seq n) ≤ 2 * tiltMean J φ (ε_seq n) := by
    dsimp [Ψ]
    rw [gibbsMean_linearSpin, gibbsMean_linearSpin, tiltMean, gibbsMean_linearSpin,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun o _ => ?_
    have hdss := dingSongSunComparison V J hJ_symm hJ_diag hJ_nn g (fun v => ε_seq n * φ v)
      (fun v => mul_nonneg hε.le (hφ v)) o
    rw [show (fun v => -(ε_seq n * φ v)) = (fun v => -(ε_seq n * φ v)) from rfl,
      spinMean_neg] at hdss
    have hneg_field : (fun v => g v + -ε_seq n * φ v) = (fun v => g v - ε_seq n * φ v) :=
      funext fun v => by ring
    rw [hneg_field]
    calc φ o * spinMean J (fun v => g v + ε_seq n * φ v) o -
          φ o * spinMean J (fun v => g v - ε_seq n * φ v) o
        = φ o * (spinMean J (fun v => g v + ε_seq n * φ v) o -
            spinMean J (fun v => g v - ε_seq n * φ v) o) := by ring
      _ ≤ φ o * (2 * spinMean J (fun v => ε_seq n * φ v) o) :=
          mul_le_mul_of_nonneg_left (by linarith) (hφ o)
      _ = 2 * (φ o * spinMean J (fun v => ε_seq n * φ v) o) := by ring
  have htilt := tiltMean_le J hJ_symm hJ_diag hJ_nn φ hφ hε.le
  have hcomb : Ψ (ε_seq n) - Ψ (-ε_seq n) ≤ 2 * (ε_seq n * secondMoment J φ) :=
    hdss_step.trans (mul_le_mul_of_nonneg_left htilt zero_le_two)
  calc ((1 : ℝ) / 2) * ((ε_seq n)⁻¹ * (Ψ (ε_seq n) - Ψ (-ε_seq n)))
      ≤ ((1 : ℝ) / 2) * ((ε_seq n)⁻¹ * (2 * (ε_seq n * secondMoment J φ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hε.le)) (by norm_num)
    _ = secondMoment J φ := by field_simp [hε.ne']

/-- **Ginibre 1-, 2-, and 3-spin comparison inequalities (`|h' v| ≤ h v`):**
On any finite ferromagnetic model `(V, J)` (`0 ≤ J`), if `|h' v| ≤ h v` for all `v : V`, then
`|⟨σ_A⟩_{J, h'}| ≤ ⟨σ_A⟩_{J, h}` for `|A| ∈ {1, 2, 3}` (used in `(J1)` and Prop A.12 eq. `(A.23)`). -/
theorem ginibre_abs_one_two_three_le {V : Type*} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v)
    (h h' : V → ℝ) (hh : ∀ v, |h' v| ≤ h v) (x y u : V) :
    |spinMean J h' u| ≤ spinMean J h u ∧
    |gibbsMean J h' (fun σ => spin (σ x) * spin (σ y))| ≤
      gibbsMean J h (fun σ => spin (σ x) * spin (σ y)) ∧
    |gibbsMean J h' (fun σ => spin (σ x) * spin (σ y) * spin (σ u))| ≤
      gibbsMean J h (fun σ => spin (σ x) * spin (σ y) * spin (σ u)) := by
  have hPQ := weight_mul_weight_pqPositive J hJ h h' hh
  have hZ := mul_pos (partitionFn_pos J h) (partitionFn_pos J h')
  have hZ1 := (partitionFn_pos J h).ne'
  have hZ2 := (partitionFn_pos J h').ne'
  have hdiff_mean : ∀ (F : (V → Bool) → ℝ) (s_sign : ℝ),
      s_sign = 1 ∨ s_sign = -1 →
      (0 ≤ ∑ p : (V → Bool) × (V → Bool),
        weight J h p.1 * weight J h' p.2 * (F p.1 + s_sign * F p.2)) →
      0 ≤ gibbsMean J h F + s_sign * gibbsMean J h' F := by
    intro F s_sign _ hraw
    have hdiv := div_nonneg hraw hZ.le
    have hident :
        (∑ p : (V → Bool) × (V → Bool),
          weight J h p.1 * weight J h' p.2 * (F p.1 + s_sign * F p.2)) /
          (partitionFn J h * partitionFn J h') =
        gibbsMean J h F + s_sign * gibbsMean J h' F := by
      rw [Fintype.sum_prod_type]
      have hterm : ∀ σ τ : V → Bool,
          weight J h σ * weight J h' τ * (F σ + s_sign * F τ) =
          (weight J h σ * F σ) * weight J h' τ +
          s_sign * (weight J h σ * (weight J h' τ * F τ)) := fun _ _ => by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hfac : ∀ (A B : (V → Bool) → ℝ),
          ∑ σ : V → Bool, A σ * ∑ τ : V → Bool, B τ =
          (∑ σ : V → Bool, A σ) * (∑ τ : V → Bool, B τ) := fun A B =>
        (Finset.sum_mul _ _ _).symm
      rw [hfac, hfac]
      unfold gibbsMean
      rw [mul_div_assoc', div_add_div _ _ hZ1 hZ2]
      unfold partitionFn
      congr 1
      ring
    rwa [hident] at hdiv
  -- 1-spin
  have h1 : |spinMean J h' u| ≤ spinMean J h u := by
    unfold spinMean
    rw [abs_le]
    constructor
    · have hp := hdiff_mean (fun σ => spin (σ u)) 1 (Or.inl rfl) ?_
      · linarith
      · have h0 := mul_nonneg zero_le_two (hPQ (Pi.single u 1) 0)
        rw [Finset.mul_sum] at h0
        refine h0.trans_eq (Finset.sum_congr rfl fun p _ => ?_)
        rw [pqMono_single_p]; dsimp [pqP]; ring
    · have hm := hdiff_mean (fun σ => spin (σ u)) (-1) (Or.inr rfl) ?_
      · linarith
      · have h0 := mul_nonneg zero_le_two (hPQ 0 (Pi.single u 1))
        rw [Finset.mul_sum] at h0
        refine h0.trans_eq (Finset.sum_congr rfl fun p _ => ?_)
        rw [pqMono_single_q]; dsimp [pqQ]; ring
  -- 2-spin
  have h2 : |gibbsMean J h' (fun σ => spin (σ x) * spin (σ y))| ≤
      gibbsMean J h (fun σ => spin (σ x) * spin (σ y)) := by
    rw [abs_le]
    constructor
    · have hp := hdiff_mean (fun σ => spin (σ x) * spin (σ y)) 1 (Or.inl rfl) ?_
      · linarith
      · have h0 := mul_nonneg zero_le_two
          (add_nonneg (hPQ (Pi.single x 1 + Pi.single y 1) 0)
            (hPQ 0 (Pi.single x 1 + Pi.single y 1)))
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib] at h0
        refine h0.trans_eq (Finset.sum_congr rfl fun p _ => ?_)
        rw [pqMono_pair_p, pqMono_pair_q]; dsimp [pqP, pqQ]; ring
    · have hm := hdiff_mean (fun σ => spin (σ x) * spin (σ y)) (-1) (Or.inr rfl) ?_
      · linarith
      · have h0 := mul_nonneg zero_le_two
          (add_nonneg (hPQ (Pi.single x 1) (Pi.single y 1))
            (hPQ (Pi.single y 1) (Pi.single x 1)))
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib] at h0
        refine h0.trans_eq (Finset.sum_congr rfl fun p _ => ?_)
        rw [pqMono_p_q, pqMono_p_q]; dsimp [pqP, pqQ]; ring
  -- 3-spin
  have h3 : |gibbsMean J h' (fun σ => spin (σ x) * spin (σ y) * spin (σ u))| ≤
      gibbsMean J h (fun σ => spin (σ x) * spin (σ y) * spin (σ u)) := by
    have hmono3 : ∀ (a₁ a₂ a₃ b₁ b₂ b₃ : V → ℕ) (σ τ : V → Bool),
        pqMono (a₁ + a₂ + a₃) (b₁ + b₂ + b₃) σ τ =
        pqMono a₁ b₁ σ τ * pqMono a₂ b₂ σ τ * pqMono a₃ b₃ σ τ := by
      intro a₁ a₂ a₃ b₁ b₂ b₃ σ τ
      rw [pqMono_add, pqMono_add]
    rw [abs_le]
    constructor
    · have hp := hdiff_mean (fun σ => spin (σ x) * spin (σ y) * spin (σ u)) 1 (Or.inl rfl) ?_
      · linarith
      · have ha := hPQ (Pi.single x 1 + Pi.single y 1 + Pi.single u 1) (0 + 0 + 0)
        have hb := hPQ (Pi.single x 1 + 0 + 0) (0 + Pi.single y 1 + Pi.single u 1)
        have hc := hPQ (0 + Pi.single y 1 + 0) (Pi.single x 1 + 0 + Pi.single u 1)
        have hd := hPQ (0 + 0 + Pi.single u 1) (Pi.single x 1 + Pi.single y 1 + 0)
        have h0 := mul_nonneg zero_le_two (add_nonneg (add_nonneg ha hb) (add_nonneg hc hd))
        rw [mul_add, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib] at h0
        refine h0.trans_eq (Finset.sum_congr rfl fun p _ => ?_)
        simp only [hmono3, pqMono_single_p, pqMono_single_q]
        dsimp [pqP, pqQ]; ring
    · have hm := hdiff_mean (fun σ => spin (σ x) * spin (σ y) * spin (σ u)) (-1) (Or.inr rfl) ?_
      · linarith
      · have ha := hPQ (Pi.single x 1 + Pi.single y 1 + 0) (0 + 0 + Pi.single u 1)
        have hb := hPQ (Pi.single x 1 + 0 + Pi.single u 1) (0 + Pi.single y 1 + 0)
        have hc := hPQ (0 + Pi.single y 1 + Pi.single u 1) (Pi.single x 1 + 0 + 0)
        have hd := hPQ (0 + 0 + 0) (Pi.single x 1 + Pi.single y 1 + Pi.single u 1)
        have h0 := mul_nonneg zero_le_two (add_nonneg (add_nonneg ha hb) (add_nonneg hc hd))
        rw [mul_add, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib] at h0
        refine h0.trans_eq (Finset.sum_congr rfl fun p _ => ?_)
        simp only [hmono3, pqMono_single_p, pqMono_single_q]
        dsimp [pqP, pqQ]; ring
  exact ⟨h1, h2, h3⟩

/-- **GHS 3-spin upper bound (`0 ≤ J`, `0 ≤ h`, Prop A.12 eq. `(A.23)`):**
`⟨σ_x σ_y σ_u⟩ ≤ ⟨σ_x σ_y⟩ ⟨σ_u⟩ + ⟨σ_x σ_u⟩ ⟨σ_y⟩ + ⟨σ_y σ_u⟩ ⟨σ_x⟩`. -/
theorem ghs_three_spin_le_sum_pair_mean {V : Type*} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (h : V → ℝ) (hh : ∀ v, 0 ≤ h v) (x y u : V) :
    gibbsMean J h (fun σ => spin (σ x) * spin (σ y) * spin (σ u)) ≤
      gibbsMean J h (fun σ => spin (σ x) * spin (σ y)) * spinMean J h u +
      gibbsMean J h (fun σ => spin (σ x) * spin (σ u)) * spinMean J h y +
      gibbsMean J h (fun σ => spin (σ y) * spin (σ u)) * spinMean J h x := by
  have hcum := GHS.third_cumulant_nonpos J hJ h hh x y u
  have hsp : ∀ v : V, (spinProd (Pi.single v 1) : (V → Bool) → ℝ) = (fun σ => spin (σ v)) :=
    fun v => funext (spinProd_single v)
  have hmx : 0 ≤ spinMean J h x := by
    unfold spinMean; rw [← hsp x]; exact gibbsMean_spinProd_nonneg J hJ h hh _
  have hmy : 0 ≤ spinMean J h y := by
    unfold spinMean; rw [← hsp y]; exact gibbsMean_spinProd_nonneg J hJ h hh _
  have hmu : 0 ≤ spinMean J h u := by
    unfold spinMean; rw [← hsp u]; exact gibbsMean_spinProd_nonneg J hJ h hh _
  have hprod : 0 ≤ 2 * spinMean J h x * spinMean J h y * spinMean J h u := by positivity
  linarith

/-- **Zero-field fourth-moment bound (for Lemma A.5 and Proposition A.13):**
On any finite ferromagnetic zero-field model `(V, J)` (`J` symmetric, `J u u = 0`, `0 ≤ J`) and
nonnegative weights `φ : V → ℝ` (`0 ≤ φ`),
  `E_{J, 0}[(linearSpin φ)^4] ≤ 48 * Real.exp (1 / 2) * (E_{J, 0}[(linearSpin φ)^2])^2`. -/
theorem fourth_moment_linearSpin_le_sq_secondMoment {V : Type} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (hJ_symm : ∀ u v, J u v = J v u) (hJ_diag : ∀ u, J u u = 0)
    (hJ_nn : ∀ u v, 0 ≤ J u v) (φ : V → ℝ) (hφ : ∀ v, 0 ≤ φ v) :
    gibbsMean J (fun _ => 0) (fun σ => linearSpin φ σ ^ 4) ≤
      48 * Real.exp (1 / 2 : ℝ) * (secondMoment J φ) ^ 2 := by
  have hs_nn : 0 ≤ secondMoment J φ := by
    unfold secondMoment gibbsMean
    exact div_nonneg (Finset.sum_nonneg fun σ _ =>
      mul_nonneg (weight_pos _ _ σ).le (sq_nonneg _)) (partitionFn_pos _ _).le
  rcases hs_nn.eq_or_lt with hs0 | hs_pos
  · -- When `secondMoment J φ = 0`, every `linearSpin φ σ = 0`.
    have hsum0 : ∑ σ : V → Bool, weight J (fun _ => 0) σ * (linearSpin φ σ ^ 2) = 0 := by
      have h0 : secondMoment J φ = 0 := hs0.symm
      unfold secondMoment gibbsMean at h0
      exact (div_eq_zero_iff.mp h0).resolve_right (partitionFn_pos _ _).ne'
    have hall0 : ∀ σ : V → Bool, linearSpin φ σ = 0 := by
      intro σ
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun τ _ =>
        mul_nonneg (weight_pos J (fun _ => 0) τ).le (sq_nonneg (linearSpin φ τ))).mp hsum0
        σ (Finset.mem_univ σ)
      have hsq0 : linearSpin φ σ ^ 2 = 0 :=
        (mul_eq_zero.mp hterm0).resolve_left (weight_pos J (fun _ => 0) σ).ne'
      exact sq_eq_zero_iff.mp hsq0
    rw [← hs0]
    unfold gibbsMean
    simp [hall0]
  · let s := √(secondMoment J φ)
    have hs_sqrt_pos : 0 < s := Real.sqrt_pos.mpr hs_pos
    let u := s⁻¹
    have hu_pos : 0 < u := inv_pos.mpr hs_sqrt_pos
    have hpt : ∀ σ : V → Bool,
        (u * linearSpin φ σ) ^ 4 ≤
          24 * (Real.exp (u * linearSpin φ σ) + Real.exp (-(u * linearSpin φ σ))) := by
      intro σ
      let y := u * linearSpin φ σ
      have hy4 : y ^ 4 = |y| ^ 4 := by
        calc y ^ 4 = (y ^ 2) ^ 2 := by ring
          _ = (|y| ^ 2) ^ 2 := by rw [sq_abs]
          _ = |y| ^ 4 := by ring
      have hfac := Real.pow_div_factorial_le_exp |y| (abs_nonneg y) 4
      have h24 : (Nat.factorial 4 : ℝ) = 24 := by norm_num
      rw [h24, ← hy4, div_le_iff₀ (by norm_num : (0 : ℝ) < 24)] at hfac
      have hexp_abs := Real.exp_abs_le y
      nlinarith
    have hmean_le := gibbsMean_mono J (fun _ => 0) hpt
    rw [gibbsMean_const_mul] at hmean_le
    have hadd_eq :
        gibbsMean J (fun _ => 0)
          (fun σ => Real.exp (u * linearSpin φ σ) + Real.exp (-(u * linearSpin φ σ))) =
        2 * expMoment J φ u := by
      have hflip_inv : Function.Involutive (fun (σ : V → Bool) v => !σ v) := fun σ => by
        funext v; simp
      have hneg_eq :
          gibbsMean J (fun _ => 0) (fun σ => Real.exp (-(u * linearSpin φ σ))) =
          expMoment J φ u := by
        unfold gibbsMean expMoment
        congr 1
        rw [← Equiv.sum_comp hflip_inv.toPerm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hw : weight J (fun _ => 0) (fun v => !σ v) = weight J (fun _ => 0) σ := by
          have h1 := weight_flip J (fun _ => (0 : ℝ)) σ
          simpa using h1
        have hlin : linearSpin φ (fun v => !σ v) = -linearSpin φ σ := by
          unfold linearSpin
          simp only [spin_not, mul_neg, Finset.sum_neg_distrib]
        change weight J (fun _ => 0) (fun v => !σ v) *
            Real.exp (-(u * linearSpin φ (fun v => !σ v))) = _
        rw [hw, hlin, mul_neg, neg_neg]
      unfold gibbsMean at hneg_eq ⊢
      rw [show (∑ σ : V → Bool, weight J (fun _ => 0) σ *
            (Real.exp (u * linearSpin φ σ) + Real.exp (-(u * linearSpin φ σ)))) =
          (∑ σ : V → Bool, weight J (fun _ => 0) σ * Real.exp (u * linearSpin φ σ)) +
          (∑ σ : V → Bool, weight J (fun _ => 0) σ * Real.exp (-(u * linearSpin φ σ))) by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => mul_add _ _ _]
      rw [add_div, hneg_eq]
      unfold expMoment gibbsMean
      ring
    rw [hadd_eq] at hmean_le
    have hexp_ub := expMoment_le J hJ_symm hJ_diag hJ_nn φ hφ hu_pos.le
    have hu2_eq : u ^ 2 * secondMoment J φ / 2 = (1 / 2 : ℝ) := by
      dsimp [u, s]
      rw [inv_pow, Real.sq_sqrt hs_pos.le, inv_mul_cancel₀ hs_pos.ne']
    rw [hu2_eq] at hexp_ub
    have hu4_pull :
        gibbsMean J (fun _ => 0) (fun σ => (u * linearSpin φ σ) ^ 4) =
        u ^ 4 * gibbsMean J (fun _ => 0) (fun σ => linearSpin φ σ ^ 4) := by
      have hfun : (fun σ : V → Bool => (u * linearSpin φ σ) ^ 4) =
          (fun σ => u ^ 4 * linearSpin φ σ ^ 4) := funext fun _ => mul_pow _ _ 4
      rw [hfun, gibbsMean_const_mul]
    rw [hu4_pull] at hmean_le
    have hcomb : u ^ 4 * gibbsMean J (fun _ => 0) (fun σ => linearSpin φ σ ^ 4) ≤
        48 * Real.exp (1 / 2 : ℝ) := by
      linarith
    have hs4_eq : s ^ 4 = (secondMoment J φ) ^ 2 := by
      dsimp [s]
      calc (√(secondMoment J φ)) ^ 4 = ((√(secondMoment J φ)) ^ 2) ^ 2 := by ring
        _ = (secondMoment J φ) ^ 2 := by rw [Real.sq_sqrt hs_pos.le]
    have hmul := mul_le_mul_of_nonneg_left hcomb (pow_nonneg hs_sqrt_pos.le 4)
    have hcancel : s ^ 4 * (u ^ 4 * gibbsMean J (fun _ => 0) (fun σ => linearSpin φ σ ^ 4)) =
        gibbsMean J (fun _ => 0) (fun σ => linearSpin φ σ ^ 4) := by
      dsimp [u]
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hs_sqrt_pos.ne', one_pow, one_mul]
    rw [hcancel, hs4_eq] at hmul
    linarith

/-- Two-copy independent expectation `E_{(J, h) ⊗ (J, h)}[Φ]`. -/
noncomputable def twoCopyMean {V : Type*} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (h : V → ℝ) (Φ : (V → Bool) × (V → Bool) → ℝ) : ℝ :=
  (∑ p : (V → Bool) × (V → Bool), weight J h p.1 * weight J h p.2 * Φ p) /
    (partitionFn J h * partitionFn J h)

private lemma sum_pair_zero_field_nonneg {W : Type*} [Fintype W] [DecidableEq W]
    (J' : W → W → ℝ) (hJ' : ∀ u w, 0 ≤ J' u w) (x a : W) :
    0 ≤ ∑ ξ : W → Bool, weight J' (fun _ => 0) ξ * (spin (ξ x) * spin (ξ a)) := by
  have h := sum_weight_mul_spinProd_nonneg J' hJ' (fun _ => 0) (fun _ => le_rfl)
    (Pi.single x 1 + Pi.single a 1)
  refine h.trans_eq (Finset.sum_congr rfl fun ξ _ => ?_)
  rw [spinProd_add, spinProd_single, spinProd_single]

private lemma twoCopyMean_cond_pqP_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (h : V → ℝ)
    (x a : V) (ψ : (V → ℝ) → ℝ) (hψ : ∀ s, 0 ≤ ψ s) :
    0 ≤ twoCopyMean J h (fun p => pqQ p.1 p.2 x * pqQ p.1 p.2 a * ψ (pqP p.1 p.2)) := by
  have hZ := mul_pos (partitionFn_pos J h) (partitionFn_pos J h)
  unfold twoCopyMean
  refine div_nonneg ?_ hZ.le
  -- Non-dependent change of variables `(m, σ) ↦ (σ, fun u => if m u then σ u else !(σ u))`
  let tauOf (m σ : V → Bool) : V → Bool := fun u => if m u then σ u else !(σ u)
  have hb_left : ∀ a b : Bool, (b == if a = true then b else !b) = a := by decide
  have hb_right : ∀ a b : Bool, (if (a == b) = true then a else !a) = b := by decide
  let equiv1 : (V → Bool) × (V → Bool) ≃ (V → Bool) × (V → Bool) :=
    { toFun := fun ⟨m, σ⟩ => (σ, tauOf m σ)
      invFun := fun ⟨σ, τ⟩ => (fun u => σ u == τ u, σ)
      left_inv := fun ⟨m, σ⟩ => by
        ext u
        · exact hb_left (m u) (σ u)
        · rfl
      right_inv := fun ⟨σ, τ⟩ => by
        ext u
        · rfl
        · exact hb_right (σ u) (τ u) }
  have heq1 : ∀ a b : V → Bool, (equiv1 (a, b)).1 = b := fun _ _ => rfl
  have heq2 : ∀ a b : V → Bool, (equiv1 (a, b)).2 = tauOf a b := fun _ _ => rfl
  rw [← Equiv.sum_comp equiv1, Fintype.sum_prod_type]
  refine Finset.sum_nonneg fun m _ => ?_
  let p : V → Prop := fun u => m u = false
  let join := (Equiv.piEquivPiSubtypeProd p (fun _ => Bool)).symm
  rw [← Equiv.sum_comp join, Fintype.sum_prod_type_right]
  refine Finset.sum_nonneg fun η _ => ?_
  let s_mη : V → ℝ := fun u => if hu : p u then 0 else spin (η ⟨u, hu⟩)
  have hpqP_eq : ∀ ξ : {u : V // p u} → Bool,
      pqP (join (ξ, η)) (tauOf m (join (ξ, η))) = s_mη := by
    intro ξ; funext u
    dsimp [pqP, tauOf, s_mη]
    by_cases hu : p u
    · have hmu : m u = false := hu
      simp only [hu, hmu, Bool.false_eq_true, ite_false, dite_true]
      cases join (ξ, η) u <;> norm_num [spin]
    · have hmu : m u = true := by
        dsimp [p] at hu
        cases hm_val : m u
        · exact absurd hm_val hu
        · rfl
      have hout : join (ξ, η) u = η ⟨u, hu⟩ := by
        simp [join, Equiv.piEquivPiSubtypeProd, hu]
      simp only [hu, hmu, ite_true, dite_false, hout]
      ring
  have hpqQ_eq : ∀ (ξ : {u : V // p u} → Bool) (u : V),
      pqQ (join (ξ, η)) (tauOf m (join (ξ, η))) u =
        if hu : p u then spin (ξ ⟨u, hu⟩) else 0 := by
    intro ξ u
    dsimp [pqQ, tauOf]
    by_cases hu : p u
    · have hmu : m u = false := hu
      have hin : join (ξ, η) u = ξ ⟨u, hu⟩ := by
        simp [join, Equiv.piEquivPiSubtypeProd, hu]
      simp only [hu, hmu, Bool.false_eq_true, ite_false, dite_true, hin]
      cases ξ ⟨u, hu⟩ <;> norm_num [spin]
    · have hmu : m u = true := by
        dsimp [p] at hu
        cases hm_val : m u
        · exact absurd hm_val hu
        · rfl
      simp [hu, hmu]
  let C_mη : ℝ := Real.exp (∑ u : V, ∑ w : V, J u w * (s_mη u * s_mη w) + ∑ u : V, 2 * h u * s_mη u)
  have hw_prod : ∀ ξ : {u : V // p u} → Bool,
      weight J h (join (ξ, η)) * weight J h (tauOf m (join (ξ, η))) =
        C_mη * weight (fun u w : {u : V // p u} => 2 * J u.1 w.1) (fun _ => 0) ξ := by
    intro ξ
    let σ := join (ξ, η)
    let τ := tauOf m σ
    change weight J h σ * weight J h τ = _
    rw [weight, weight, ← Real.exp_add]
    dsimp [C_mη]
    rw [weight, ← Real.exp_add]
    congr 1
    unfold interaction
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    have hpair_pq : ∀ u w : V,
        (1 / 2 : ℝ) * (J u w * (spin (σ u) * spin (σ w))) +
        (1 / 2 : ℝ) * (J u w * (spin (τ u) * spin (τ w))) =
        J u w * (s_mη u * s_mη w) + J u w * (pqQ σ τ u * pqQ σ τ w) := by
      intro u w
      have hs1 : s_mη u = pqP σ τ u := by dsimp [σ, τ]; rw [hpqP_eq ξ]
      have hs2 : s_mη w = pqP σ τ w := by dsimp [σ, τ]; rw [hpqP_eq ξ]
      rw [hs1, hs2]; dsimp [pqP, pqQ]; ring
    have hfield_pq : ∀ u : V, h u * spin (σ u) + h u * spin (τ u) = 2 * h u * s_mη u := by
      intro u
      have hs1 : s_mη u = pqP σ τ u := by dsimp [σ, τ]; rw [hpqP_eq ξ]
      rw [hs1]; dsimp [pqP]; ring
    have hsum_q :
        (∑ u : V, ∑ w : V, J u w * (pqQ σ τ u * pqQ σ τ w)) =
        (1 / 2 : ℝ) * ∑ u : {u : V // p u}, ∑ w : {u : V // p u},
          2 * J u.1 w.1 * (spin (ξ u) * spin (ξ w)) := by
      dsimp [σ, τ]
      simp_rw [hpqQ_eq ξ]
      have hsplit_V : ∀ f : V → ℝ, ∑ u : V, f u = ∑ u : {u : V // p u}, f u.1 + ∑ u : {u : V // ¬ p u}, f u.1 :=
        fun f => (Fintype.sum_subtype_add_sum_subtype p f).symm
      rw [hsplit_V]
      have hnot_zero : (∑ u : {u : V // ¬ p u}, ∑ w : V,
          J u.1 w * ((if hu : p u.1 then spin (ξ ⟨u.1, hu⟩) else 0) *
            (if hw : p w then spin (ξ ⟨w, hw⟩) else 0))) = 0 :=
        Finset.sum_eq_zero fun u _ => by simp [u.2]
      rw [hnot_zero, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hsplit_V]
      have hnot_w : (∑ w : {w : V // ¬ p w},
          J u.1 w.1 * ((if hu : p u.1 then spin (ξ ⟨u.1, hu⟩) else 0) *
            (if hw : p w.1 then spin (ξ ⟨w.1, hw⟩) else 0))) = 0 :=
        Finset.sum_eq_zero fun w _ => by simp [w.2]
      rw [hnot_w, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [u.2, w.2, dite_true]
      ring
    have hlhs :
        ((1 / 2 : ℝ) * ∑ u : V, ∑ w : V, J u w * (spin (σ u) * spin (σ w)) +
          ∑ u : V, h u * spin (σ u)) +
        ((1 / 2 : ℝ) * ∑ u : V, ∑ w : V, J u w * (spin (τ u) * spin (τ w)) +
          ∑ u : V, h u * spin (τ u)) =
        (∑ u : V, ∑ w : V, ((1 / 2 : ℝ) * (J u w * (spin (σ u) * spin (σ w))) +
          (1 / 2 : ℝ) * (J u w * (spin (τ u) * spin (τ w))))) +
        (∑ u : V, (h u * spin (σ u) + h u * spin (τ u))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      have h1 : (∑ u : V, (1 / 2 : ℝ) * ∑ w : V, J u w * (spin (σ u) * spin (σ w))) +
          (∑ u : V, (1 / 2 : ℝ) * ∑ w : V, J u w * (spin (τ u) * spin (τ w))) =
          ∑ u : V, ∑ w : V, ((1 / 2 : ℝ) * (J u w * (spin (σ u) * spin (σ w))) +
            (1 / 2 : ℝ) * (J u w * (spin (τ u) * spin (τ w)))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      have h2 : (∑ u : V, h u * spin (σ u)) + (∑ u : V, h u * spin (τ u)) =
          ∑ u : V, (h u * spin (σ u) + h u * spin (τ u)) :=
        (Finset.sum_add_distrib).symm
      linarith
    rw [hlhs]
    simp_rw [hpair_pq, hfield_pq, Finset.sum_add_distrib, hsum_q]
    ring
  by_cases hxa : p x ∧ p a
  · obtain ⟨hx, ha⟩ := hxa
    have hnonneg :
        0 ≤ (C_mη * ψ s_mη) * ∑ ξ : {u : V // p u} → Bool,
          weight (fun u w : {u : V // p u} => 2 * J u.1 w.1) (fun _ => 0) ξ *
            (spin (ξ ⟨x, hx⟩) * spin (ξ ⟨a, ha⟩)) :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (hψ s_mη))
        (sum_pair_zero_field_nonneg (fun u w : {u : V // p u} => 2 * J u.1 w.1)
          (fun u w => mul_nonneg zero_le_two (hJ u.1 w.1)) ⟨x, hx⟩ ⟨a, ha⟩)
    refine hnonneg.trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    dsimp only
    rw [heq1, heq2, hw_prod ξ, hpqP_eq ξ, hpqQ_eq ξ x, hpqQ_eq ξ a]
    simp only [hx, ha, dite_true]
    ring
  · refine Finset.sum_nonneg fun ξ _ => ?_
    dsimp only
    have hq0 : pqQ (equiv1 (m, join (ξ, η))).1 (equiv1 (m, join (ξ, η))).2 x *
        pqQ (equiv1 (m, join (ξ, η))).1 (equiv1 (m, join (ξ, η))).2 a = 0 := by
      rw [heq1, heq2, hpqQ_eq ξ x, hpqQ_eq ξ a]
      by_cases hx : p x
      · have ha : ¬ p a := fun ha => hxa ⟨hx, ha⟩
        simp only [hx, ha, dite_true, dite_false, mul_zero]
      · simp only [hx, dite_false, zero_mul]
    rw [hq0, zero_mul, mul_zero]

/-- **Unconditional Two-Copy Positivity & Splitting Identity (version 3 Prop A.13 eq. `(A.26)`):**
On any finite ferromagnetic model `(V, J)` (`0 ≤ J`) with nonnegative field `0 ≤ h`:
1. For any `x, a : V` and any nonnegative function `ψ : (V → ℝ) → ℝ` (`∀ s, 0 ≤ ψ s`) of the
   sum variables `pqP σ τ`, `0 ≤ twoCopyMean J h (fun p => pqQ p.1 p.2 x * pqQ p.1 p.2 a * ψ (pqP p.1 p.2))`.
2. For any `π, V_w : V → ℝ` (`∀ x, 0 ≤ π x`), `a : V`, and `m : ℝ`:
   `(m / 2) * gibbsCov J h (linearSpin π) (fun σ => spin (σ a)) ≤`
   `∑ v : V, V_w v * (2 * twoCopyMean J h (fun p => (∑ x, π x * pqQ p.1 p.2 x) * pqQ p.1 p.2 a * pqP p.1 p.2 v)) +`
   `2 * twoCopyMean J h (fun p => (∑ x, π x * pqQ p.1 p.2 x) * pqQ p.1 p.2 a * max (m / 2 - ∑ v, V_w v * pqP p.1 p.2 v) 0)`.
3. For all `x, a, v : V`:
   `0 ≤ 2 * twoCopyMean J h (fun p => pqQ p.1 p.2 x * pqQ p.1 p.2 a * pqP p.1 p.2 v)` and
   `2 * twoCopyMean J h (fun p => pqQ p.1 p.2 x * pqQ p.1 p.2 a * pqP p.1 p.2 v) +`
   `2 * twoCopyMean J h (fun p => pqQ p.1 p.2 v * pqQ p.1 p.2 a * pqP p.1 p.2 x) =`
   `gibbsCov J h (fun σ => spin (σ a)) (fun σ => spin (σ x) * spin (σ v))`. -/
theorem two_copy_pq_split_finite {V : Type*} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (h : V → ℝ) (hh : ∀ v, 0 ≤ h v) :
    (∀ (x a : V) (ψ : (V → ℝ) → ℝ), (∀ s, 0 ≤ ψ s) →
      0 ≤ twoCopyMean J h (fun p => pqQ p.1 p.2 x * pqQ p.1 p.2 a * ψ (pqP p.1 p.2))) ∧
    (∀ (π V_w : V → ℝ) (a : V) (m : ℝ), (∀ x, 0 ≤ π x) →
      (m / 2) * gibbsCov J h (linearSpin π) (fun σ => spin (σ a)) ≤
        (∑ v : V, V_w v *
          (2 * twoCopyMean J h
            (fun p => (∑ x : V, π x * pqQ p.1 p.2 x) * pqQ p.1 p.2 a * pqP p.1 p.2 v))) +
        2 * twoCopyMean J h
          (fun p => (∑ x : V, π x * pqQ p.1 p.2 x) * pqQ p.1 p.2 a *
            max (m / 2 - ∑ v : V, V_w v * pqP p.1 p.2 v) 0)) ∧
    (∀ (x a v : V),
      0 ≤ 2 * twoCopyMean J h (fun p => pqQ p.1 p.2 x * pqQ p.1 p.2 a * pqP p.1 p.2 v) ∧
      2 * twoCopyMean J h (fun p => pqQ p.1 p.2 x * pqQ p.1 p.2 a * pqP p.1 p.2 v) +
        2 * twoCopyMean J h (fun p => pqQ p.1 p.2 v * pqQ p.1 p.2 a * pqP p.1 p.2 x) =
      gibbsCov J h (fun σ => spin (σ a)) (fun σ => spin (σ x) * spin (σ v))) := by
  have hZ := mul_pos (partitionFn_pos J h) (partitionFn_pos J h)
  have hZ1 := (partitionFn_pos J h).ne'
  have hpart1 := twoCopyMean_cond_pqP_nonneg J hJ h
  have hPQ := weight_mul_weight_pqPositive J hJ h h (fun v => (abs_of_nonneg (hh v)).le)
  have hpart3 : ∀ (x a v : V),
      0 ≤ 2 * twoCopyMean J h (fun p => pqQ p.1 p.2 x * pqQ p.1 p.2 a * pqP p.1 p.2 v) ∧
      2 * twoCopyMean J h (fun p => pqQ p.1 p.2 x * pqQ p.1 p.2 a * pqP p.1 p.2 v) +
        2 * twoCopyMean J h (fun p => pqQ p.1 p.2 v * pqQ p.1 p.2 a * pqP p.1 p.2 x) =
      gibbsCov J h (fun σ => spin (σ a)) (fun σ => spin (σ x) * spin (σ v)) := by
    intro x a v
    constructor
    · unfold twoCopyMean
      refine mul_nonneg zero_le_two (div_nonneg ?_ hZ.le)
      have h0 := hPQ (Pi.single v 1) (Pi.single x 1 + Pi.single a 1)
      refine h0.trans_eq (Finset.sum_congr rfl fun p _ => ?_)
      have hmono : pqMono (Pi.single v 1) (Pi.single x 1 + Pi.single a 1) p.1 p.2 =
          pqP p.1 p.2 v * pqQ p.1 p.2 x * pqQ p.1 p.2 a := by
        have h1 : (Pi.single v (1 : ℕ) : V → ℕ) = Pi.single v 1 + 0 := by simp
        have h2 : (Pi.single x (1 : ℕ) + Pi.single a 1 : V → ℕ) =
            0 + (Pi.single x 1 + Pi.single a 1) := by simp
        conv_lhs => rw [h1, h2]
        rw [pqMono_add, pqMono_single_p, pqMono_pair_q]; ring
      rw [hmono]; ring
    · unfold twoCopyMean
      dsimp only
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
      rw [← mul_add, ← Finset.sum_add_distrib]
      have hterm : ∀ σ τ : V → Bool,
          2 * (weight J h σ * weight J h τ * (pqQ σ τ x * pqQ σ τ a * pqP σ τ v) +
               weight J h σ * weight J h τ * (pqQ σ τ v * pqQ σ τ a * pqP σ τ x)) =
          (1 / 2 : ℝ) *
            ((weight J h σ * (spin (σ a) * (spin (σ x) * spin (σ v)))) * weight J h τ +
             weight J h σ * (weight J h τ * (spin (τ a) * (spin (τ x) * spin (τ v)))) -
             (weight J h σ * spin (σ a)) * (weight J h τ * (spin (τ x) * spin (τ v))) -
             (weight J h σ * (spin (σ x) * spin (σ v))) * (weight J h τ * spin (τ a))) := by
        intro σ τ; dsimp [pqP, pqQ]; ring
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      simp_rw [Finset.mul_sum, hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hfac : ∀ (A B : (V → Bool) → ℝ),
          ∑ σ : V → Bool, ∑ τ : V → Bool, A σ * B τ =
          (∑ σ : V → Bool, A σ) * (∑ τ : V → Bool, B τ) := fun A B => by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      simp_rw [hfac]
      unfold gibbsCov gibbsMean partitionFn
      field_simp [hZ1]
      ring
  -- Part 2: Splitting `(A.26)` using `m/2 ≤ s(V_w) + max (m/2 - s(V_w)) 0` and Part 1
  have hpart2 : ∀ (π V_w : V → ℝ) (a : V) (m : ℝ), (∀ x, 0 ≤ π x) →
      (m / 2) * gibbsCov J h (linearSpin π) (fun σ => spin (σ a)) ≤
        (∑ v : V, V_w v *
          (2 * twoCopyMean J h
            (fun p => (∑ x : V, π x * pqQ p.1 p.2 x) * pqQ p.1 p.2 a * pqP p.1 p.2 v))) +
        2 * twoCopyMean J h
          (fun p => (∑ x : V, π x * pqQ p.1 p.2 x) * pqQ p.1 p.2 a *
            max (m / 2 - ∑ v : V, V_w v * pqP p.1 p.2 v) 0) := by
    intro π V_w a m hπ
    -- First show `gibbsCov J h (linearSpin π) (σ_a) = 2 * twoCopyMean J h (d(π) * d_a)`
    have hcov_eq :
        gibbsCov J h (linearSpin π) (fun σ => spin (σ a)) =
        2 * twoCopyMean J h (fun p => (∑ x : V, π x * pqQ p.1 p.2 x) * pqQ p.1 p.2 a) := by
      have hone_x : ∀ x : V,
          gibbsCov J h (fun σ => spin (σ x)) (fun σ => spin (σ a)) =
          2 * twoCopyMean J h (fun p => pqQ p.1 p.2 x * pqQ p.1 p.2 a) := by
        intro x
        unfold twoCopyMean
        dsimp only
        rw [← mul_div_assoc, Fintype.sum_prod_type, Finset.mul_sum]
        have ht : ∀ σ τ : V → Bool,
            2 * (weight J h σ * weight J h τ * (pqQ σ τ x * pqQ σ τ a)) =
            (1 / 2 : ℝ) *
              ((weight J h σ * (spin (σ x) * spin (σ a))) * weight J h τ +
               weight J h σ * (weight J h τ * (spin (τ x) * spin (τ a))) -
               (weight J h σ * spin (σ x)) * (weight J h τ * spin (τ a)) -
               (weight J h σ * spin (σ a)) * (weight J h τ * spin (τ x))) := by
          intro σ τ; dsimp [pqQ]; ring
        simp_rw [Finset.mul_sum, ht, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hfac : ∀ (A B : (V → Bool) → ℝ),
            ∑ σ : V → Bool, ∑ τ : V → Bool, A σ * B τ =
            (∑ σ : V → Bool, A σ) * (∑ τ : V → Bool, B τ) := fun A B => by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
        simp_rw [hfac]
        unfold gibbsCov gibbsMean partitionFn
        field_simp [hZ1]
        ring
      have hlin_cov :
          gibbsCov J h (linearSpin π) (fun σ => spin (σ a)) =
          ∑ x : V, π x * gibbsCov J h (fun σ => spin (σ x)) (fun σ => spin (σ a)) := by
        unfold gibbsCov
        have h1 : gibbsMean J h (fun σ => linearSpin π σ * spin (σ a)) =
            ∑ x : V, π x * gibbsMean J h (fun σ => spin (σ x) * spin (σ a)) := by
          have hf : (fun σ : V → Bool => linearSpin π σ * spin (σ a)) =
              (fun σ => ∑ x : V, π x * (spin (σ x) * spin (σ a))) := by
            funext σ; unfold linearSpin; rw [Finset.sum_mul]; congr 1; ext x; ring
          rw [hf, gibbsMean_sum]
          exact Finset.sum_congr rfl fun x _ => gibbsMean_const_mul J h (π x) _
        have h2 : gibbsMean J h (linearSpin π) =
            ∑ x : V, π x * gibbsMean J h (fun σ => spin (σ x)) :=
          gibbsMean_linearSpin J h π
        rw [h1, h2, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [hlin_cov]
      simp_rw [hone_x]
      unfold twoCopyMean
      dsimp only
      simp_rw [← mul_div_assoc]
      rw [← Finset.sum_div]
      congr 1
      have hswap :
          (∑ x : V, π x * (2 * ∑ p : (V → Bool) × (V → Bool),
            weight J h p.1 * weight J h p.2 * (pqQ p.1 p.2 x * pqQ p.1 p.2 a))) =
          2 * ∑ p : (V → Bool) × (V → Bool),
            weight J h p.1 * weight J h p.2 * ((∑ x : V, π x * pqQ p.1 p.2 x) * pqQ p.1 p.2 a) := by
        calc (∑ x : V, π x * (2 * ∑ p : (V → Bool) × (V → Bool),
                weight J h p.1 * weight J h p.2 * (pqQ p.1 p.2 x * pqQ p.1 p.2 a)))
            = ∑ x : V, ∑ p : (V → Bool) × (V → Bool),
                2 * (weight J h p.1 * weight J h p.2 * ((π x * pqQ p.1 p.2 x) * pqQ p.1 p.2 a)) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← mul_assoc, Finset.mul_sum]
              exact Finset.sum_congr rfl fun p _ => by ring
          _ = ∑ p : (V → Bool) × (V → Bool), ∑ x : V,
                2 * (weight J h p.1 * weight J h p.2 * ((π x * pqQ p.1 p.2 x) * pqQ p.1 p.2 a)) :=
              Finset.sum_comm
          _ = 2 * ∑ p : (V → Bool) × (V → Bool),
                weight J h p.1 * weight J h p.2 *
                  ((∑ x : V, π x * pqQ p.1 p.2 x) * pqQ p.1 p.2 a) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => ?_
              simp only [Finset.sum_mul, Finset.mul_sum]
      exact hswap
    -- Now let `ψ(s) = (∑ v, V_w v * s v) + max (m/2 - ∑ v, V_w v * s v) 0 - m/2 ≥ 0`!
    let ψ_diff : (V → ℝ) → ℝ := fun s =>
      (∑ v : V, V_w v * s v) + max (m / 2 - ∑ v : V, V_w v * s v) 0 - m / 2
    have hψ_nn : ∀ s : V → ℝ, 0 ≤ ψ_diff s := fun s => by
      dsimp [ψ_diff]
      have := le_max_left (m / 2 - ∑ v : V, V_w v * s v) 0
      linarith
    have hdiff_nn :
        0 ≤ ∑ x : V, π x * (2 * twoCopyMean J h
          (fun p => pqQ p.1 p.2 x * pqQ p.1 p.2 a * ψ_diff (pqP p.1 p.2))) :=
      Finset.sum_nonneg fun x _ =>
        mul_nonneg (hπ x) (mul_nonneg zero_le_two (hpart1 x a ψ_diff hψ_nn))
    -- Expand linearity of `twoCopyMean` to conclude
    have hexp_diff :
        (∑ x : V, π x * (2 * twoCopyMean J h
          (fun p => pqQ p.1 p.2 x * pqQ p.1 p.2 a * ψ_diff (pqP p.1 p.2)))) =
        (∑ v : V, V_w v *
          (2 * twoCopyMean J h
            (fun p => (∑ x : V, π x * pqQ p.1 p.2 x) * pqQ p.1 p.2 a * pqP p.1 p.2 v))) +
        2 * twoCopyMean J h
          (fun p => (∑ x : V, π x * pqQ p.1 p.2 x) * pqQ p.1 p.2 a *
            max (m / 2 - ∑ v : V, V_w v * pqP p.1 p.2 v) 0) -
        (m / 2) * (2 * twoCopyMean J h
          (fun p => (∑ x : V, π x * pqQ p.1 p.2 x) * pqQ p.1 p.2 a)) := by
      unfold twoCopyMean
      dsimp only
      simp_rw [← mul_div_assoc, ← Finset.sum_div]
      rw [← add_div, ← sub_div]
      congr 1
      calc (∑ x : V, π x * (2 * ∑ p : (V → Bool) × (V → Bool),
              weight J h p.1 * weight J h p.2 *
                (pqQ p.1 p.2 x * pqQ p.1 p.2 a * ψ_diff (pqP p.1 p.2))))
          = ∑ p : (V → Bool) × (V → Bool),
              2 * (weight J h p.1 * weight J h p.2 *
                ((∑ x : V, π x * pqQ p.1 p.2 x) * pqQ p.1 p.2 a * ψ_diff (pqP p.1 p.2))) := by
            trans (∑ x : V, ∑ p : (V → Bool) × (V → Bool),
              2 * (weight J h p.1 * weight J h p.2 *
                ((π x * pqQ p.1 p.2 x) * pqQ p.1 p.2 a * ψ_diff (pqP p.1 p.2))))
            · refine Finset.sum_congr rfl fun x _ => ?_
              rw [← mul_assoc, Finset.mul_sum]
              exact Finset.sum_congr rfl fun p _ => by ring
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ => ?_
              simp only [Finset.sum_mul, Finset.mul_sum]
        _ = (∑ p : (V → Bool) × (V → Bool), ∑ v : V,
              V_w v * (2 * (weight J h p.1 * weight J h p.2 *
                ((∑ x : V, π x * pqQ p.1 p.2 x) * pqQ p.1 p.2 a * pqP p.1 p.2 v)))) +
            (2 * ∑ p : (V → Bool) × (V → Bool),
              weight J h p.1 * weight J h p.2 *
                ((∑ x : V, π x * pqQ p.1 p.2 x) * pqQ p.1 p.2 a *
                  max (m / 2 - ∑ v : V, V_w v * pqP p.1 p.2 v) 0)) -
            ((m / 2) * (2 * ∑ p : (V → Bool) × (V → Bool),
              weight J h p.1 * weight J h p.2 *
                ((∑ x : V, π x * pqQ p.1 p.2 x) * pqQ p.1 p.2 a))) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
              ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun p _ => ?_
            dsimp [ψ_diff]
            have hv_sum :
                (∑ v : V, V_w v * (2 * (weight J h p.1 * weight J h p.2 *
                  ((∑ x : V, π x * pqQ p.1 p.2 x) * pqQ p.1 p.2 a * pqP p.1 p.2 v)))) =
                2 * (weight J h p.1 * weight J h p.2 *
                  ((∑ x : V, π x * pqQ p.1 p.2 x) * pqQ p.1 p.2 a)) *
                  (∑ v : V, V_w v * pqP p.1 p.2 v) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun v _ => by ring
            rw [hv_sum]; ring
        _ = _ := by
            rw [Finset.sum_comm]
            congr 2
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hcov_eq]
    linarith
  exact ⟨hpart1, hpart2, hpart3⟩

/-! ### 2. Analytical & Probabilistic Core Lemmas for Appendix A.2 (`Lem A.11`, `Prop A.12`, `Prop A.13`) -/

private lemma sum_geom_lt_one_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, q ^ k ≤ (1 - q)⁻¹ := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have htele : (1 - q) * ∑ k ∈ Finset.range m, q ^ k = 1 - q ^ m := by
    induction m with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hle1 : (1 - q) * ∑ k ∈ Finset.range m, q ^ k ≤ 1 := by
    rw [htele]
    linarith [pow_nonneg hq0 m]
  rw [← one_div]
  exact (le_div_iff₀' h1q).mpr hle1

/-- **Lemma A.11 (`order:own`) dyadic telescoping core:**
given `E_exp < 3`, `p_plus < 3`, `C₀ > 0`, there exists `C_tot > 0` depending only on
`E_exp, p_plus, C₀` (independent of `n₁, A, d, M_f`) such that
`|term₀| + ∑_{n ≤ n₁} (|term₁ n| + |term₂ n|) ≤ C_tot * M_f * d`. -/
theorem lem_A_11_dyadic_telescope {E_exp p_plus C₀ : ℝ}
    (hE : E_exp < 3) (hp : p_plus < 3) (hC₀ : 0 < C₀) :
    ∃ C_tot : ℝ, 0 < C_tot ∧
      ∀ (n₁ : ℕ) (A d M_f : ℝ) (d_s A_s term₁ term₂ : ℕ → ℝ) (term₀ : ℝ),
        0 < A → 0 < d → 0 ≤ M_f →
        (∀ n : ℕ, 0 ≤ d_s n ∧ d_s n ≤ C₀ * ((2 : ℝ) ^ (- (n : ℤ))) ^ (-E_exp) * d) →
        (∀ n : ℕ, 0 ≤ A_s n ∧ A_s n ≤ C₀ * ((2 : ℝ) ^ (- (n : ℤ))) ^ (-p_plus) * A) →
        |term₀| ≤ C₀ * M_f * d →
        (∀ n ≤ n₁, |term₁ n| ≤ C₀ * M_f * d_s n * ((2 : ℝ) ^ (- (n : ℤ))) ^ 3 *
          (1 + ∑ k ∈ Finset.range n, ((2 : ℝ) ^ (- (k : ℤ))) ^ 3 * A_s k / A)) →
        (∀ n ≤ n₁, |term₂ n| ≤ C₀ * M_f * d_s n * ((2 : ℝ) ^ (- (n : ℤ))) ^ 6 * (A_s n / A)) →
        |term₀| + ∑ n ∈ Finset.range (n₁ + 1), (|term₁ n| + |term₂ n|) ≤ C_tot * M_f * d := by
  let q_E : ℝ := (2 : ℝ) ^ (E_exp - 3)
  let q_p : ℝ := (2 : ℝ) ^ (p_plus - 3)
  have hqE0 : 0 ≤ q_E := Real.rpow_nonneg zero_le_two _
  have hqE1 : q_E < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hqp0 : 0 ≤ q_p := Real.rpow_nonneg zero_le_two _
  have hqp1 : q_p < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h1qE_pos : 0 < (1 - q_E)⁻¹ := inv_pos.mpr (sub_pos.mpr hqE1)
  have h1qp_pos : 0 < (1 - q_p)⁻¹ := inv_pos.mpr (sub_pos.mpr hqp1)
  let K_in : ℝ := 1 + C₀ * (1 - q_p)⁻¹
  let C_tot : ℝ := C₀ + C₀ ^ 2 * K_in * (1 - q_E)⁻¹ + C₀ ^ 3 * (1 - q_E)⁻¹
  refine ⟨C_tot, by dsimp [C_tot, K_in]; positivity, ?_⟩
  intro n₁ A d M_f d_s A_s term₁ term₂ term₀ hA hd hMf hds hAs ht0 ht1 ht2
  have hzpow_eq : ∀ k : ℕ, ((2 : ℝ) ^ (- (k : ℤ))) = (2 : ℝ) ^ (-(k : ℝ)) := fun k => by
    rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
  have hpow_comb : ∀ (α : ℝ) (k : ℕ),
      (((2 : ℝ) ^ (- (k : ℤ))) ^ (-α)) * (((2 : ℝ) ^ (- (k : ℤ))) ^ (3 : ℕ)) =
      ((2 : ℝ) ^ (α - 3)) ^ k := by
    intro α k
    rw [hzpow_eq k, ← Real.rpow_natCast _ 3, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos,
      ← Real.rpow_natCast ((2 : ℝ) ^ (α - 3)) k, ← Real.rpow_mul zero_le_two]
    congr 1
    push_cast
    ring
  have hinner_le : ∀ n : ℕ,
      1 + ∑ k ∈ Finset.range n, ((2 : ℝ) ^ (- (k : ℤ))) ^ 3 * A_s k / A ≤ K_in := by
    intro n
    have hsum : ∑ k ∈ Finset.range n, ((2 : ℝ) ^ (- (k : ℤ))) ^ 3 * A_s k / A ≤
        ∑ k ∈ Finset.range n, C₀ * q_p ^ k := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hk_A := (hAs k).2
      have hdiv : A_s k / A ≤ C₀ * ((2 : ℝ) ^ (- (k : ℤ))) ^ (-p_plus) :=
        (div_le_iff₀ hA).mpr hk_A
      calc ((2 : ℝ) ^ (- (k : ℤ))) ^ 3 * A_s k / A
          = ((2 : ℝ) ^ (- (k : ℤ))) ^ 3 * (A_s k / A) := mul_div_assoc _ _ _
        _ ≤ ((2 : ℝ) ^ (- (k : ℤ))) ^ 3 * (C₀ * ((2 : ℝ) ^ (- (k : ℤ))) ^ (-p_plus)) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = C₀ * ((((2 : ℝ) ^ (- (k : ℤ))) ^ (-p_plus)) * (((2 : ℝ) ^ (- (k : ℤ))) ^ 3)) := by
            ring
        _ = C₀ * q_p ^ k := by rw [hpow_comb p_plus k]
    rw [← Finset.mul_sum] at hsum
    have hgeom := mul_le_mul_of_nonneg_left (sum_geom_lt_one_le hqp0 hqp1 n) hC₀.le
    dsimp [K_in]
    linarith
  have hterm1_le : ∀ n ∈ Finset.range (n₁ + 1),
      |term₁ n| ≤ (C₀ ^ 2 * K_in * M_f * d) * q_E ^ n := by
    intro n hn
    have hn_le : n ≤ n₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have h1 := ht1 n hn_le
    have hds_n := (hds n).2
    have h_in_nn : 0 ≤ 1 + ∑ k ∈ Finset.range n, ((2 : ℝ) ^ (- (k : ℤ))) ^ 3 * A_s k / A := by
      refine add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => ?_)
      have := (hAs k).1
      positivity
    calc |term₁ n|
        ≤ C₀ * M_f * d_s n * ((2 : ℝ) ^ (- (n : ℤ))) ^ 3 * K_in :=
          h1.trans (mul_le_mul_of_nonneg_left (hinner_le n) (by have := (hds n).1; positivity))
      _ ≤ C₀ * M_f * (C₀ * ((2 : ℝ) ^ (- (n : ℤ))) ^ (-E_exp) * d) *
            ((2 : ℝ) ^ (- (n : ℤ))) ^ 3 * K_in := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hds_n (by positivity))
              (by positivity))
            (le_trans h_in_nn (hinner_le n))
      _ = (C₀ ^ 2 * K_in * M_f * d) *
            ((((2 : ℝ) ^ (- (n : ℤ))) ^ (-E_exp)) * (((2 : ℝ) ^ (- (n : ℤ))) ^ 3)) := by ring
      _ = (C₀ ^ 2 * K_in * M_f * d) * q_E ^ n := by rw [hpow_comb E_exp n]
  have hterm2_le : ∀ n ∈ Finset.range (n₁ + 1),
      |term₂ n| ≤ (C₀ ^ 3 * M_f * d) * q_E ^ n := by
    intro n hn
    have hn_le : n ≤ n₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have h2 := ht2 n hn_le
    have hds_n := (hds n).2
    have hAs_div : A_s n / A ≤ C₀ * ((2 : ℝ) ^ (- (n : ℤ))) ^ (-p_plus) :=
      (div_le_iff₀ hA).mpr (hAs n).2
    have hqp_pow_le1 : q_p ^ n ≤ 1 := pow_le_one₀ hqp0 hqp1.le
    calc |term₂ n|
        ≤ C₀ * M_f * (C₀ * ((2 : ℝ) ^ (- (n : ℤ))) ^ (-E_exp) * d) *
            ((2 : ℝ) ^ (- (n : ℤ))) ^ 6 * (C₀ * ((2 : ℝ) ^ (- (n : ℤ))) ^ (-p_plus)) := by
          refine h2.trans ?_
          refine mul_le_mul
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hds_n (by positivity))
              (by positivity))
            hAs_div
            (div_nonneg (hAs n).1 hA.le)
            (by positivity)
      _ = (C₀ ^ 3 * M_f * d) *
            ((((2 : ℝ) ^ (- (n : ℤ))) ^ (-E_exp)) * (((2 : ℝ) ^ (- (n : ℤ))) ^ 3)) *
            ((((2 : ℝ) ^ (- (n : ℤ))) ^ (-p_plus)) * (((2 : ℝ) ^ (- (n : ℤ))) ^ 3)) := by
          have h6 : ((2 : ℝ) ^ (- (n : ℤ))) ^ 6 =
              ((2 : ℝ) ^ (- (n : ℤ))) ^ 3 * ((2 : ℝ) ^ (- (n : ℤ))) ^ 3 := by ring
          rw [h6]; ring
      _ = (C₀ ^ 3 * M_f * d) * q_E ^ n * q_p ^ n := by
          rw [hpow_comb E_exp n, hpow_comb p_plus n]
      _ ≤ (C₀ ^ 3 * M_f * d) * q_E ^ n * 1 :=
          mul_le_mul_of_nonneg_left hqp_pow_le1 (by positivity)
      _ = (C₀ ^ 3 * M_f * d) * q_E ^ n := mul_one _
  have hsum_12 :
      ∑ n ∈ Finset.range (n₁ + 1), (|term₁ n| + |term₂ n|) ≤
      ((C₀ ^ 2 * K_in + C₀ ^ 3) * (1 - q_E)⁻¹) * M_f * d := by
    calc ∑ n ∈ Finset.range (n₁ + 1), (|term₁ n| + |term₂ n|)
        ≤ ∑ n ∈ Finset.range (n₁ + 1),
            (((C₀ ^ 2 * K_in + C₀ ^ 3) * M_f * d) * q_E ^ n) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have h1 := hterm1_le n hn
          have h2 := hterm2_le n hn
          linarith
      _ = ((C₀ ^ 2 * K_in + C₀ ^ 3) * M_f * d) *
            ∑ n ∈ Finset.range (n₁ + 1), q_E ^ n := (Finset.mul_sum _ _ _).symm
      _ ≤ ((C₀ ^ 2 * K_in + C₀ ^ 3) * M_f * d) * (1 - q_E)⁻¹ :=
          mul_le_mul_of_nonneg_left (sum_geom_lt_one_le hqE0 hqE1 (n₁ + 1))
            (by dsimp [K_in]; positivity)
      _ = ((C₀ ^ 2 * K_in + C₀ ^ 3) * (1 - q_E)⁻¹) * M_f * d := by ring
  dsimp [C_tot]
  linarith

/-- **Proposition A.12 (`order:block`) Chernoff closure:**
if `φ_neg ≤ Λ' - (4/5) Λ` with `Λ = 10 P log H`, `η Λ' = (1/100) Λ`, `1 ≤ P`, and `2 ≤ H`, then
`exp((1/2) Λ - (1 - η) Λ' + φ_neg) ≤ (1/2) H^{-P}`. -/
theorem prop_A_12_chernoff_step {P H Λ Λ' η φ_neg : ℝ}
    (hP : 1 ≤ P) (hH : 2 ≤ H)
    (hΛ : Λ = 10 * P * Real.log H)
    (hη_prod : η * Λ' = (1 / 100 : ℝ) * Λ)
    (hφ : φ_neg ≤ Λ' - (4 / 5 : ℝ) * Λ) :
    Real.exp ((1 / 2 : ℝ) * Λ - (1 - η) * Λ' + φ_neg) ≤ (1 / 2 : ℝ) * H ^ (-P) := by
  have hH_pos : 0 < H := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le : Real.log 2 ≤ Real.log H := Real.log_le_log zero_lt_two hH
  have hrhs_eq : (1 / 2 : ℝ) * H ^ (-P) = Real.exp (-Real.log 2 - P * Real.log H) := by
    have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div]
    rw [hhalf, Real.rpow_def_of_pos hH_pos, ← Real.exp_add]
    congr 1
    ring
  rw [hrhs_eq]
  apply Real.exp_le_exp.mpr
  have h1 : (1 / 2 : ℝ) * Λ - (1 - η) * Λ' + φ_neg ≤ -(29 / 100 : ℝ) * Λ := by
    linarith
  rw [hΛ] at h1
  have h2 : (19 / 10 : ℝ) * P * Real.log H ≥ Real.log 2 := by
    have hlogH_pos : 0 < Real.log H := lt_of_lt_of_le hlog2_pos hlog2_le
    nlinarith
  linarith

/-- **Proposition A.12 (`order:block`) Step 2 island-density bounds:**
if `a_x ∈ [m, (1 + 4 η) m]`, `|ρ_x| ≤ 1`, `∑_x V(x) a_x ρ_x ≤ (1 - θ) m`, and
`∑_x V'(x) a_x ρ_x ≥ (1 - θ') m` (with `0 < θ ≤ 1/10`, `0 < θ' ≤ θ/20`, `0 ≤ η ≤ θ'/16`), then:
1. `V({x | ρ_x ≤ 1 - θ/2}) ≥ θ / 8`, and
2. `V'({x | ρ_x ≥ 1 - 2 θ'}) ≥ 1 / 3`. -/
theorem prop_A_12_step2_density {ι : Type*} [Fintype ι]
    (V V' a ρ : ι → ℝ) {m θ θ' η : ℝ}
    (hm : 0 < m) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 10)
    (hθ'0 : 0 < θ') (hθ'1 : θ' ≤ θ / 20) (hη0 : 0 ≤ η) (hη1 : η ≤ θ' / 16)
    (hV_nn : ∀ x, 0 ≤ V x) (hV_sum : ∑ x, V x = 1)
    (hV'_nn : ∀ x, 0 ≤ V' x) (hV'_sum : ∑ x, V' x = 1)
    (ha_lb : ∀ x, m ≤ a x) (ha_ub : ∀ x, a x ≤ (1 + 4 * η) * m)
    (hρ_abs : ∀ x, |ρ x| ≤ 1)
    (hmean_low : ∑ x, V x * (a x * ρ x) ≤ (1 - θ) * m)
    (hmean_high : (1 - θ') * m ≤ ∑ x, V' x * (a x * ρ x)) :
    θ / 8 ≤ (∑ x ∈ Finset.univ.filter (fun x => ρ x ≤ 1 - θ / 2), V x) ∧
    (1 / 3 : ℝ) ≤ (∑ x ∈ Finset.univ.filter (fun x => 1 - 2 * θ' ≤ ρ x), V' x) := by
  classical
  -- Part 1: low-density lower bound `v ≥ θ / 8`
  let S_low := Finset.univ.filter (fun x : ι => ρ x ≤ 1 - θ / 2)
  let S_low_c := Finset.univ.filter (fun x : ι => ¬ (ρ x ≤ 1 - θ / 2))
  let v := ∑ x ∈ S_low, V x
  have hv_sum : v + ∑ x ∈ S_low_c, V x = 1 := by
    dsimp [v, S_low, S_low_c]
    rw [Finset.sum_filter_add_sum_filter_not, hV_sum]
  have hsplit_V :
      (∑ x, V x * (a x * ρ x)) =
      (∑ x ∈ S_low, V x * (a x * ρ x)) + (∑ x ∈ S_low_c, V x * (a x * ρ x)) := by
    dsimp [S_low, S_low_c]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : ι => ρ x ≤ 1 - θ / 2) _).symm
  have hlow_part1 : -(2 * m) * v ≤ ∑ x ∈ S_low, V x * (a x * ρ x) := by
    dsimp [v]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hρ_ge : -1 ≤ ρ x := (abs_le.mp (hρ_abs x)).1
    have ha_pos : 0 < a x := lt_of_lt_of_le hm (ha_lb x)
    have ha_le_2m : a x ≤ 2 * m := by
      have h4η : 4 * η ≤ 1 := by linarith
      exact (ha_ub x).trans (by nlinarith)
    have hprod_ge : -(2 * m) ≤ a x * ρ x := by nlinarith
    have := mul_le_mul_of_nonneg_left hprod_ge (hV_nn x)
    linarith
  have hlow_part2 :
      (1 - v) * (m * (1 - θ / 2)) ≤ ∑ x ∈ S_low_c, V x * (a x * ρ x) := by
    have h1v : 1 - v = ∑ x ∈ S_low_c, V x := by linarith [hv_sum]
    rw [h1v, Finset.sum_mul]
    refine Finset.sum_le_sum fun x hx => ?_
    have hρ_gt : 1 - θ / 2 < ρ x := not_le.mp (Finset.mem_filter.mp hx).2
    have h1θ_pos : 0 < 1 - θ / 2 := by linarith
    have hρ_pos : 0 < ρ x := lt_trans h1θ_pos hρ_gt
    have hprod : m * (1 - θ / 2) ≤ a x * ρ x :=
      mul_le_mul (ha_lb x) hρ_gt.le h1θ_pos.le (lt_of_lt_of_le hm (ha_lb x)).le
    exact mul_le_mul_of_nonneg_left hprod (hV_nn x)
  have hv_nn : 0 ≤ v := Finset.sum_nonneg fun x _ => hV_nn x
  have hv_ge : θ / 8 ≤ v := by
    have hcomb : -(2 * m) * v + (1 - v) * (m * (1 - θ / 2)) ≤ (1 - θ) * m := by
      linarith [hsplit_V, hmean_low, hlow_part1, hlow_part2]
    have hexp : -(2 * m) * v + (1 - v) * (m * (1 - θ / 2)) =
        m * (1 - θ / 2 - (3 - θ / 2) * v) := by ring
    rw [hexp] at hcomb
    have hdiv : 1 - θ / 2 - (3 - θ / 2) * v ≤ 1 - θ := by
      nlinarith
    have h3v : (3 - θ / 2) * v ≤ 3 * v := by nlinarith
    linarith
  -- Part 2: high-density lower bound `v' ≥ 1 / 3`
  let S_hi := Finset.univ.filter (fun x : ι => 1 - 2 * θ' ≤ ρ x)
  let S_hi_c := Finset.univ.filter (fun x : ι => ¬ (1 - 2 * θ' ≤ ρ x))
  let v' := ∑ x ∈ S_hi, V' x
  have hv'_sum : v' + ∑ x ∈ S_hi_c, V' x = 1 := by
    dsimp [v', S_hi, S_hi_c]
    rw [Finset.sum_filter_add_sum_filter_not, hV'_sum]
  have hsplit_V' :
      (∑ x, V' x * (a x * ρ x)) =
      (∑ x ∈ S_hi, V' x * (a x * ρ x)) + (∑ x ∈ S_hi_c, V' x * (a x * ρ x)) := by
    dsimp [S_hi, S_hi_c]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : ι => 1 - 2 * θ' ≤ ρ x) _).symm
  have hhi_part1 : ∑ x ∈ S_hi, V' x * (a x * ρ x) ≤ v' * ((1 + 4 * η) * m) := by
    dsimp [v']
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    have hρ_le1 : ρ x ≤ 1 := (abs_le.mp (hρ_abs x)).2
    have ha_pos : 0 < a x := lt_of_lt_of_le hm (ha_lb x)
    have hprod : a x * ρ x ≤ (1 + 4 * η) * m := by nlinarith [ha_ub x]
    exact mul_le_mul_of_nonneg_left hprod (hV'_nn x)
  have hhi_part2 :
      ∑ x ∈ S_hi_c, V' x * (a x * ρ x) ≤ (1 - v') * ((1 + 4 * η) * m * (1 - 2 * θ')) := by
    have h1v' : 1 - v' = ∑ x ∈ S_hi_c, V' x := by linarith [hv'_sum]
    rw [h1v', Finset.sum_mul]
    refine Finset.sum_le_sum fun x hx => ?_
    have hρ_lt : ρ x < 1 - 2 * θ' := not_le.mp (Finset.mem_filter.mp hx).2
    have ha_pos : 0 < a x := lt_of_lt_of_le hm (ha_lb x)
    have h12θ'_pos : 0 < 1 - 2 * θ' := by linarith
    have hprod : a x * ρ x ≤ (1 + 4 * η) * m * (1 - 2 * θ') := by
      rcases le_or_gt 0 (ρ x) with hρ0 | hρ_neg
      · exact mul_le_mul (ha_ub x) hρ_lt.le hρ0 (by positivity)
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos ha_pos.le hρ_neg.le) (by positivity)
    exact mul_le_mul_of_nonneg_left hprod (hV'_nn x)
  have hv'_ge : (1 / 3 : ℝ) ≤ v' := by
    have hcomb : (1 - θ') * m ≤
        v' * ((1 + 4 * η) * m) + (1 - v') * ((1 + 4 * η) * m * (1 - 2 * θ')) := by
      linarith [hsplit_V', hmean_high, hhi_part1, hhi_part2]
    have hexp : v' * ((1 + 4 * η) * m) + (1 - v') * ((1 + 4 * η) * m * (1 - 2 * θ')) =
        m * ((1 + 4 * η) * (1 - 2 * θ' + 2 * θ' * v')) := by ring
    rw [hexp] at hcomb
    have hdiv : 1 - θ' ≤ (1 + 4 * η) * (1 - 2 * θ' + 2 * θ' * v') := by nlinarith
    have hv'_nn : 0 ≤ v' := Finset.sum_nonneg fun x _ => hV'_nn x
    have hbase_nn : 0 ≤ 1 - 2 * θ' + 2 * θ' * v' := by nlinarith
    have h4η : 1 + 4 * η ≤ 1 + θ' / 4 := by linarith
    have hdiv2 : 1 - θ' ≤ (1 + θ' / 4) * (1 - 2 * θ' + 2 * θ' * v') :=
      hdiv.trans (mul_le_mul_of_nonneg_right h4η hbase_nn)
    by_contra hv'_lt
    push Not at hv'_lt
    have h1 : 1 - 2 * θ' + 2 * θ' * v' < 1 - (4 / 3 : ℝ) * θ' := by nlinarith
    have h2 : (1 + θ' / 4) * (1 - 2 * θ' + 2 * θ' * v') <
        (1 + θ' / 4) * (1 - (4 / 3 : ℝ) * θ') :=
      mul_lt_mul_of_pos_left h1 (by linarith)
    nlinarith [sq_nonneg θ']
  exact ⟨hv_ge, hv'_ge⟩

/-- **Proposition A.13 (`order:chi`) Hilbert-space path-telescoping inequality:**
if `H ≥ 0`, `H x x = 0`, and `√(H x z) ≤ √(H x y) + √(H y z)`, then along any chain
`x_0, ..., x_n`, `H (x 0) (x n) ≤ n * ∑_{k < n} H (x k) (x (k + 1))`. -/
theorem prop_A_13_hilbert_path_bound {α : Type*} (H : α → α → ℝ)
    (hH_nn : ∀ x y, 0 ≤ H x y)
    (hH_diag : ∀ x, H x x = 0)
    (hH_tri : ∀ x y z, √(H x z) ≤ √(H x y) + √(H y z))
    (n : ℕ) (x : ℕ → α) :
    H (x 0) (x n) ≤ (n : ℝ) * ∑ k ∈ Finset.range n, H (x k) (x (k + 1)) := by
  have hsqrt_chain : √(H (x 0) (x n)) ≤ ∑ k ∈ Finset.range n, √(H (x k) (x (k + 1))) := by
    induction n with
    | zero => simp [hH_diag]
    | succ m ih =>
      rw [Finset.sum_range_succ]
      exact (hH_tri (x 0) (x m) (x (m + 1))).trans (add_le_add ih le_rfl)
  have hsq1 : H (x 0) (x n) ≤ (∑ k ∈ Finset.range n, (1 : ℝ) * √(H (x k) (x (k + 1)))) ^ 2 := by
    have h0 := Real.sq_sqrt (hH_nn (x 0) (x n))
    rw [← h0]
    simp only [one_mul]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_chain 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
    (fun _ => (1 : ℝ)) (fun k => √(H (x k) (x (k + 1))))
  have h1_sum : (∑ _k ∈ Finset.range n, (1 : ℝ) ^ 2) = (n : ℝ) := by simp
  have hH_sum : (∑ k ∈ Finset.range n, (√(H (x k) (x (k + 1)))) ^ 2) =
      ∑ k ∈ Finset.range n, H (x k) (x (k + 1)) :=
    Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hH_nn _ _)
  rw [h1_sum, hH_sum] at hcs
  exact hsq1.trans hcs

/-! ### 3. Homogeneous-Cube Estimates `(J1)`, `(J2)`, `(J3)`, Shift `(A.3)`, and `LowTemp` Fact (c) -/

/-- **`(J1)` Homogeneous-Cube Pair Sandwich & GHS Difference Bound:**
On any finite ferromagnetic graph `F : FiniteGraph V` satisfying `IsHomogeneousInCube F ι β z R`
(`0 ≤ β`, `1 ≤ R`), for any `U ⊆ closedCube z (R - 1)` and `x, y ∈ U` with `ι x = some vx`,
`ι y = some vy`:
1. `boxExpect β U 0 (σ_x σ_y) ≤ F.pair vx vy`,
2. `F.pair vx vy ≤ plusBoxExpect β U (σ_x σ_y)`,
3. `plusBoxExpect β U (σ_x σ_y) - boxExpect β U 0 (σ_x σ_y) ≤ m^+_U(x) * m^+_U(y)`,
4. For any `J : FiniteGraph V` with `J.IsSubgraph F`, `0 ≤ J.pair vx vy ∧ J.pair vx vy ≤ F.pair vx vy`. -/
theorem j1_homogeneous_pair_sandwich {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (ι : Site → Option V) (β : ℝ) (z : Site) (R : ℕ)
    (hβ : 0 ≤ β) (hR : 1 ≤ R) (hHom : IsHomogeneousInCube F ι β z R)
    (U : Finset Site) (hU : U ⊆ closedCube z (R - 1))
    (x y : Site) (hx : x ∈ U) (hy : y ∈ U) (vx vy : V)
    (hιx : ι x = some vx) (hιy : ι y = some vy) :
    boxExpect β U 0 (fun τ => spin (τ x) * spin (τ y)) ≤ F.pair vx vy ∧
    F.pair vx vy ≤ plusBoxExpect β U (fun τ => spin (τ x) * spin (τ y)) ∧
    plusBoxExpect β U (fun τ => spin (τ x) * spin (τ y)) -
      boxExpect β U 0 (fun τ => spin (τ x) * spin (τ y)) ≤
      boxMean β U (boundaryField β U (fun _ => 1)) x *
        boxMean β U (boundaryField β U (fun _ => 1)) y ∧
    (∀ J : FiniteGraph V, J.IsSubgraph F → 0 ≤ J.pair vx vy ∧ J.pair vx vy ≤ F.pair vx vy) := by
  classical
  let p : V → Prop := fun v => ∃ w ∈ U, ι w = some v
  have hUR : U ⊆ closedCube z R := hU.trans (AppA1Local261GProof.closedCube_mono z (Nat.sub_le R 1))
  -- Build bijection `embU : U ≃ {v : V // p v}`
  let toV : U → {v : V // p v} := fun w =>
    let hs := hHom.emb_some w.1 (hUR w.2)
    ⟨(ι w.1).get hs, ⟨w.1, w.2, (Option.some_get hs).symm⟩⟩
  have htoV_some : ∀ w : U, ι w.1 = some (toV w).1 := fun w =>
    (Option.some_get (hHom.emb_some w.1 (hUR w.2))).symm
  have hbij : Function.Bijective toV := by
    refine ⟨?_, ?_⟩
    · intro w₁ w₂ heq
      have hι : ι w₁.1 = ι w₂.1 := by rw [htoV_some w₁, htoV_some w₂, congrArg Subtype.val heq]
      exact Subtype.ext (hHom.emb_inj w₁.1 (hUR w₁.2) w₂.1 (hUR w₂.2) hι)
    · rintro ⟨v, w, hwU, hιw⟩
      refine ⟨⟨w, hwU⟩, Subtype.ext ?_⟩
      have h1 := htoV_some ⟨w, hwU⟩
      rw [hιw] at h1
      exact Option.some.inj h1.symm
  let embU : U ≃ {v : V // p v} := Equiv.ofBijective toV hbij
  have hemb_x : (embU ⟨x, hx⟩).1 = vx := by
    have h1 : ι x = some (embU ⟨x, hx⟩).1 := htoV_some ⟨x, hx⟩
    rw [hιx] at h1
    exact Option.some.inj h1.symm
  have hemb_y : (embU ⟨y, hy⟩).1 = vy := by
    have h1 : ι y = some (embU ⟨y, hy⟩).1 := htoV_some ⟨y, hy⟩
    rw [hιy] at h1
    exact Option.some.inj h1.symm
  have hltR : ∀ w : U, supDist w.1 z < R := fun w => by
    have hw := hU w.2
    simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hw
    have hle : supDist w.1 z ≤ R - 1 := by
      unfold supDist supNorm
      refine Finset.sup_le fun i _ => ?_
      have hwi := hw i
      have habs : |w.1 i - z i| ≤ ((R - 1 : ℕ) : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      have heq : (((w.1 - z) i).natAbs : ℤ) = |w.1 i - z i| := (Int.abs_eq_natAbs _).symm
      exact Int.ofNat_le.mp (heq.trans_le habs)
    omega
  have hJ_eq : ∀ u w : U, coupling β u.1 w.1 = F.J (embU u).1 (embU w).1 := by
    intro u w
    rw [hHom.interior_bonds u.1 (hltR u) (embU u).1 (htoV_some u) (embU w).1]
    unfold coupling
    have hiff : (∃ y' ∈ closedCube z R, ι y' = some (embU w).1 ∧ Adjacent u.1 y') ↔
        Adjacent u.1 w.1 := by
      refine ⟨?_, fun hadj => ⟨w.1, hUR w.2, htoV_some w, hadj⟩⟩
      rintro ⟨y', hy'R, hιy', hadj⟩
      have heq : y' = w.1 := hHom.emb_inj y' hy'R w.1 (hUR w.2) (hιy'.trans (htoV_some w).symm)
      rwa [← heq]
    by_cases hadj : Adjacent u.1 w.1 <;> simp [hadj, hiff]
  -- 1. Lower bound `boxExpect β U 0 ≤ F.pair vx vy` by zeroing couplings outside `p`
  have hlow : boxExpect β U 0 (fun τ => spin (τ x) * spin (τ y)) ≤ F.pair vx vy := by
    let J_sub : V → V → ℝ := fun u w => if p u ∧ p w then F.J u w else 0
    have hJ_sub_nn : ∀ u w, 0 ≤ J_sub u w := fun u w => by
      dsimp [J_sub]; split_ifs; exact F.nonneg u w; exact le_rfl
    have hJ_sub_le : ∀ u w, J_sub u w ≤ F.J u w := fun u w => by
      dsimp [J_sub]; split_ifs; exact le_rfl; exact F.nonneg u w
    have hJ_sub_symm : ∀ u w, J_sub u w = J_sub w u := fun u w => by
      dsimp [J_sub]
      by_cases h1 : p u ∧ p w
      · simp [h1, F.symm u w]
      · have h2 : ¬ (p w ∧ p u) := fun hw => h1 ⟨hw.2, hw.1⟩
        simp [h1, h2]
    have hmono := gibbsMean_spinProd_mono J_sub F.J hJ_sub_nn hJ_sub_le
      (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl)
      (Pi.single vx 1 + Pi.single vy 1)
    have hsp : (spinProd (Pi.single vx 1 + Pi.single vy 1) : (V → Bool) → ℝ) =
        (fun σ => spin (σ vx) * spin (σ vy)) := by
      funext σ; rw [spinProd_add, spinProd_single, spinProd_single]
    rw [hsp] at hmono
    refine le_trans (le_of_eq ?_) hmono
    -- Decouple `J_sub` across `p` and `¬ p`
    have hind0 : ∀ η : {v : V // ¬ p v} → Bool,
        inducedField p J_sub (fun _ => 0) η = (fun _ => 0) := by
      intro η; funext u
      unfold inducedField
      rw [zero_add]
      refine Finset.sum_eq_zero fun w _ => ?_
      have hnot : ¬ (p u.1 ∧ p w.1) := fun h => w.2 h.2
      simp [J_sub, hnot]
    have hJ_in : (fun u w : {v : V // p v} => J_sub u.1 w.1) =
        (fun u w : {v : V // p v} => F.J u.1 w.1) := by
      funext u w; simp [J_sub, u.2, w.2]
    have h1 := sum_weight_split p J_sub hJ_sub_symm (fun _ => 0)
      (fun ξ => spin (ξ (embU ⟨x, hx⟩)) * spin (ξ (embU ⟨y, hy⟩))) (fun _ => 1)
    have h2 := sum_weight_split p J_sub hJ_sub_symm (fun _ => 0) (fun _ => 1) (fun _ => 1)
    simp only [mul_one, one_mul, hind0, hJ_in, ← Finset.sum_mul] at h1 h2
    have hout_pos : 0 < ∑ η : {v : V // ¬ p v} → Bool, outerWeight p J_sub (fun _ => 0) η :=
      Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
    have hpx : p vx := ⟨x, hx, hιx⟩
    have hpy : p vy := ⟨y, hy, hιy⟩
    have hnum_eq :
        (∑ σ : V → Bool, weight J_sub (fun _ => 0) σ * (spin (σ vx) * spin (σ vy))) =
        (∑ η, outerWeight p J_sub (fun _ => 0) η) *
          ∑ ξ : {v : V // p v} → Bool,
            weight (fun u w : {v : V // p v} => F.J u.1 w.1) (fun _ => 0) ξ *
              (spin (ξ (embU ⟨x, hx⟩)) * spin (ξ (embU ⟨y, hy⟩))) := by
      rw [← h1]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hx' : embU ⟨x, hx⟩ = ⟨vx, hpx⟩ := Subtype.ext hemb_x
      have hy' : embU ⟨y, hy⟩ = ⟨vy, hpy⟩ := Subtype.ext hemb_y
      rw [hx', hy']
    have hrel := gibbsMean_relabel embU
      (fun u w : U => coupling β u.1 w.1)
      (fun u w : {v : V // p v} => F.J u.1 w.1)
      (fun _ => 0) (fun _ => 0) hJ_eq (fun _ => rfl)
      (fun ξ : {v : V // p v} → Bool => spin (ξ (embU ⟨x, hx⟩)) * spin (ξ (embU ⟨y, hy⟩)))
    unfold boxExpect
    have hlhs_simp :
        gibbsMean (fun u w : U => coupling β u.1 w.1) (fun u : U => (0 : Site → ℝ) u.1)
          (fun σ => spin (extend U σ x) * spin (extend U σ y)) =
        gibbsMean (fun u w : U => coupling β u.1 w.1) (fun _ => 0)
          (fun σ => spin (σ ⟨x, hx⟩) * spin (σ ⟨y, hy⟩)) := by
      congr 1; funext σ; simp [extend, hx, hy]
    rw [hlhs_simp]
    have hrel' :
        gibbsMean (fun u w : U => coupling β u.1 w.1) (fun _ => 0)
          (fun σ => spin (σ ⟨x, hx⟩) * spin (σ ⟨y, hy⟩)) =
        gibbsMean (fun u w : {v : V // p v} => F.J u.1 w.1) (fun _ => 0)
          (fun ξ => spin (ξ (embU ⟨x, hx⟩)) * spin (ξ (embU ⟨y, hy⟩))) := by
      simpa only [Equiv.symm_apply_apply] using hrel
    rw [hrel']
    unfold gibbsMean partitionFn
    rw [hnum_eq, h2, mul_div_mul_left _ _ hout_pos.ne']
  -- 2. Upper bound `F.pair vx vy ≤ plusBoxExpect β U` via conditioning + Ginibre 2-spin
  have hhigh : F.pair vx vy ≤ plusBoxExpect β U (fun τ => spin (τ x) * spin (τ y)) := by
    let Φ : (Site → Bool) → ℝ := fun τ => spin (τ x) * spin (τ y)
    have hΦ_dep : ∀ τ₁ τ₂ : Site → Bool, (∀ w ∈ U, τ₁ w = τ₂ w) → Φ τ₁ = Φ τ₂ :=
      fun τ₁ τ₂ hEq => by dsimp [Φ]; rw [hEq x hx, hEq y hy]
    have hpair_eq : F.pair vx vy =
        gibbsMean F.J (fun _ => 0)
          (fun σ => (fun ξ : {v : V // p v} → Bool =>
            spin (ξ (embU ⟨x, hx⟩)) * spin (ξ (embU ⟨y, hy⟩))) (fun v => σ v.1)) := by
      unfold FiniteGraph.pair FiniteGraph.expect
      congr 1; funext σ
      have hpx : p vx := ⟨x, hx, hιx⟩
      have hpy : p vy := ⟨y, hy, hιy⟩
      have hx' : embU ⟨x, hx⟩ = ⟨vx, hpx⟩ := Subtype.ext hemb_x
      have hy' : embU ⟨y, hy⟩ = ⟨vy, hpy⟩ := Subtype.ext hemb_y
      rw [hx', hy']
    rw [hpair_eq]
    refine gibbsMean_le_of_conditional p F.J F.symm (fun _ => 0)
      (fun ξ : {v : V // p v} → Bool =>
        spin (ξ (embU ⟨x, hx⟩)) * spin (ξ (embU ⟨y, hy⟩)))
      (plusBoxExpect β U (fun τ => spin (τ x) * spin (τ y))) fun η => ?_
    have hloc := AppA1Local261GProof.homogeneous_condMean_eq_boxExpect F ι β z R hR hHom U hU
      Φ hΦ_dep η
    have hcond_eq :
        gibbsMean (fun u v : {v : V // p v} => F.J u.1 v.1) (inducedField p F.J (fun _ => 0) η)
          (fun ξ => spin (ξ (embU ⟨x, hx⟩)) * spin (ξ (embU ⟨y, hy⟩))) =
        AppA1Local261GProof.condMeanOn F p (fun σ => Φ (AppA1Local261GProof.pullConfig ι σ)) η := by
      unfold AppA1Local261GProof.condMeanOn
      congr 1; funext ξ
      dsimp [Φ]
      have hpull : ∀ (w : Site) (hw : w ∈ U) (vw : V), ι w = some vw →
          (embU ⟨w, hw⟩).1 = vw →
          AppA1Local261GProof.pullConfig ι
            ((Equiv.piEquivPiSubtypeProd p (fun _ => Bool)).symm (ξ, η)) w = ξ (embU ⟨w, hw⟩) := by
        intro w hw vw hιw hemb_w
        have hpw : p vw := ⟨w, hw, hιw⟩
        have hw_sub : embU ⟨w, hw⟩ = ⟨vw, hpw⟩ := Subtype.ext hemb_w
        simp [AppA1Local261GProof.pullConfig, hιw, Equiv.piEquivPiSubtypeProd, hpw, hw_sub]
      rw [hpull x hx vx hιx hemb_x, hpull y hy vy hιy hemb_y]
    rw [hcond_eq, hloc]
    unfold plusBoxExpect boxExpect
    have hJ_U_nn : ∀ u w : U, 0 ≤ coupling β u.1 w.1 := fun u w => by
      unfold coupling; split_ifs; exact hβ; exact le_rfl
    have hg_abs : ∀ u : U,
        |boundaryField β U (fun w => spin (AppA1Local261GProof.extSiteConfig ι p η w)) u.1| ≤
        boundaryField β U (fun _ => 1) u.1 := by
      intro u
      unfold boundaryField
      rw [abs_mul, abs_of_nonneg hβ]
      refine mul_le_mul_of_nonneg_left ?_ hβ
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
      cases AppA1Local261GProof.extSiteConfig ι p η w <;> norm_num [spin]
    have hgin := (ginibre_abs_one_two_three_le (fun u w : U => coupling β u.1 w.1) hJ_U_nn
      (fun u : U => boundaryField β U (fun _ => 1) u.1)
      (fun u : U => boundaryField β U (fun w => spin (AppA1Local261GProof.extSiteConfig ι p η w)) u.1)
      hg_abs ⟨x, hx⟩ ⟨y, hy⟩ ⟨x, hx⟩).2.1
    have hext_eq : ∀ g : U → ℝ,
        gibbsMean (fun u w : U => coupling β u.1 w.1) g
          (fun σ => Φ (extend U σ)) =
        gibbsMean (fun u w : U => coupling β u.1 w.1) g
          (fun σ => spin (σ ⟨x, hx⟩) * spin (σ ⟨y, hy⟩)) := by
      intro g; congr 1; funext σ; simp [Φ, extend, hx, hy]
    rw [hext_eq, hext_eq]
    exact (le_abs_self _).trans hgin
  -- 3. GHS difference bound on `U`
  have hdiff :
      plusBoxExpect β U (fun τ => spin (τ x) * spin (τ y)) -
        boxExpect β U 0 (fun τ => spin (τ x) * spin (τ y)) ≤
      boxMean β U (boundaryField β U (fun _ => 1)) x *
        boxMean β U (boundaryField β U (fun _ => 1)) y := by
    have hJ_U_nn : ∀ u w : U, 0 ≤ coupling β u.1 w.1 := fun u w => by
      unfold coupling; split_ifs; exact hβ; exact le_rfl
    have hg_U_nn : ∀ u : U, 0 ≤ boundaryField β U (fun _ => 1) u.1 := fun u => by
      unfold boundaryField
      exact mul_nonneg hβ (Finset.sum_nonneg fun _ _ => zero_le_one)
    have hghs := ghs_plus_minus_free_le_prod_mean (fun u w : U => coupling β u.1 w.1) hJ_U_nn
      (fun u : U => boundaryField β U (fun _ => 1) u.1) hg_U_nn ⟨x, hx⟩ ⟨y, hy⟩
    unfold spinMean at hghs
    unfold plusBoxExpect boxMean boxExpect
    have hxy_eq : ∀ g : U → ℝ,
        gibbsMean (fun u w : U => coupling β u.1 w.1) g
          (fun σ => spin (extend U σ x) * spin (extend U σ y)) =
        gibbsMean (fun u w : U => coupling β u.1 w.1) g
          (fun σ => spin (σ ⟨x, hx⟩) * spin (σ ⟨y, hy⟩)) := by
      intro g; congr 1; funext σ; simp [extend, hx, hy]
    have hx_eq :
        gibbsMean (fun u w : U => coupling β u.1 w.1) (fun u => boundaryField β U (fun _ => 1) u.1)
          (fun σ => spin (extend U σ x)) =
        gibbsMean (fun u w : U => coupling β u.1 w.1) (fun u => boundaryField β U (fun _ => 1) u.1)
          (fun σ => spin (σ ⟨x, hx⟩)) := by
      congr 1; funext σ; simp [extend, hx]
    have hy_eq :
        gibbsMean (fun u w : U => coupling β u.1 w.1) (fun u => boundaryField β U (fun _ => 1) u.1)
          (fun σ => spin (extend U σ y)) =
        gibbsMean (fun u w : U => coupling β u.1 w.1) (fun u => boundaryField β U (fun _ => 1) u.1)
          (fun σ => spin (σ ⟨y, hy⟩)) := by
      congr 1; funext σ; simp [extend, hy]
    have h0_eq : (fun u : U => (0 : Site → ℝ) u.1) = (fun _ : U => (0 : ℝ)) := rfl
    rwa [hxy_eq, hxy_eq, hx_eq, hy_eq, h0_eq]
  -- 4. Subgraph monotonicity `0 ≤ J.pair ≤ F.pair`
  have hsub : ∀ J : FiniteGraph V, J.IsSubgraph F → 0 ≤ J.pair vx vy ∧ J.pair vx vy ≤ F.pair vx vy := by
    intro J hJF
    have hsp : (spinProd (Pi.single vx 1 + Pi.single vy 1) : (V → Bool) → ℝ) =
        (fun σ => spin (σ vx) * spin (σ vy)) := by
      funext σ; rw [spinProd_add, spinProd_single, spinProd_single]
    constructor
    · unfold FiniteGraph.pair FiniteGraph.expect
      rw [← hsp]
      exact gibbsMean_spinProd_nonneg J.J J.nonneg (fun _ => 0) (fun _ => le_rfl) _
    · unfold FiniteGraph.pair FiniteGraph.expect
      rw [← hsp]
      exact gibbsMean_spinProd_mono J.J F.J J.nonneg hJF
        (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl) _
  exact ⟨hlow, hhigh, hdiff, hsub⟩

/-- **`(J2)` Subgraph Conditional-Mean & Far-Pair Bounds:**
On any `F : FiniteGraph V` satisfying `IsHomogeneousInCube F ι β z R` (`0 ≤ β`, `1 ≤ R`), any
subgraph `J : FiniteGraph V` (`J.IsSubgraph F`), and any `U ⊆ closedCube z (R - 1)` with `x ∈ U`,
`ι x = some vx` (and `p v ↔ ∃ w ∈ U, ι w = some v`):
1. For every exterior spin assignment `η : {v : V // ¬ p v} → Bool`,
   `|condMeanOn J p (fun σ => spin (σ vx)) η| ≤ boxMean β U (boundaryField β U (fun _ => 1)) x`,
2. For every exterior vertex `a : V` (`¬ p a`),
   `0 ≤ J.pair a vx ∧ J.pair a vx ≤ boxMean β U (boundaryField β U (fun _ => 1)) x`. -/
theorem j2_condMean_and_far_pair {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (ι : Site → Option V) (β : ℝ) (z : Site) (R : ℕ)
    (hβ : 0 ≤ β) (hR : 1 ≤ R) (hHom : IsHomogeneousInCube F ι β z R)
    (J : FiniteGraph V) (hJF : J.IsSubgraph F)
    (U : Finset Site) (hU : U ⊆ closedCube z (R - 1))
    (x : Site) (hx : x ∈ U) (vx : V) (hιx : ι x = some vx) :
    let p : V → Prop := fun v => ∃ w ∈ U, ι w = some v
    (∀ η : {v : V // ¬ p v} → Bool,
      |AppA1Local261GProof.condMeanOn J p (fun σ => spin (σ vx)) η| ≤
        boxMean β U (boundaryField β U (fun _ => 1)) x) ∧
    (∀ a : V, ¬ p a →
      0 ≤ J.pair a vx ∧ J.pair a vx ≤ boxMean β U (boundaryField β U (fun _ => 1)) x) := by
  classical
  intro p
  have hUR : U ⊆ closedCube z R := hU.trans (AppA1Local261GProof.closedCube_mono z (Nat.sub_le R 1))
  let toV : U → {v : V // p v} := fun w =>
    let hs := hHom.emb_some w.1 (hUR w.2)
    ⟨(ι w.1).get hs, ⟨w.1, w.2, (Option.some_get hs).symm⟩⟩
  have htoV_some : ∀ w : U, ι w.1 = some (toV w).1 := fun w =>
    (Option.some_get (hHom.emb_some w.1 (hUR w.2))).symm
  have hbij : Function.Bijective toV := by
    refine ⟨?_, ?_⟩
    · intro w₁ w₂ heq
      have hι : ι w₁.1 = ι w₂.1 := by rw [htoV_some w₁, htoV_some w₂, congrArg Subtype.val heq]
      exact Subtype.ext (hHom.emb_inj w₁.1 (hUR w₁.2) w₂.1 (hUR w₂.2) hι)
    · rintro ⟨v, w, hwU, hιw⟩
      refine ⟨⟨w, hwU⟩, Subtype.ext ?_⟩
      have h1 := htoV_some ⟨w, hwU⟩
      rw [hιw] at h1
      exact Option.some.inj h1.symm
  let embU : U ≃ {v : V // p v} := Equiv.ofBijective toV hbij
  have hpx : p vx := ⟨x, hx, hιx⟩
  have hemb_x : embU ⟨x, hx⟩ = ⟨vx, hpx⟩ := by
    apply Subtype.ext
    have h1 : ι x = some (embU ⟨x, hx⟩).1 := htoV_some ⟨x, hx⟩
    rw [hιx] at h1
    exact Option.some.inj h1.symm
  have hltR : ∀ w : U, supDist w.1 z < R := fun w => by
    have hw := hU w.2
    simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hw
    have hle : supDist w.1 z ≤ R - 1 := by
      unfold supDist supNorm
      refine Finset.sup_le fun i _ => ?_
      have hwi := hw i
      have habs : |w.1 i - z i| ≤ ((R - 1 : ℕ) : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      have heq : (((w.1 - z) i).natAbs : ℤ) = |w.1 i - z i| := (Int.abs_eq_natAbs _).symm
      exact Int.ofNat_le.mp (heq.trans_le habs)
    omega
  have hJ_eq : ∀ u w : U, coupling β u.1 w.1 = F.J (embU u).1 (embU w).1 := by
    intro u w
    rw [hHom.interior_bonds u.1 (hltR u) (embU u).1 (htoV_some u) (embU w).1]
    unfold coupling
    have hiff : (∃ y' ∈ closedCube z R, ι y' = some (embU w).1 ∧ Adjacent u.1 y') ↔
        Adjacent u.1 w.1 := by
      refine ⟨?_, fun hadj => ⟨w.1, hUR w.2, htoV_some w, hadj⟩⟩
      rintro ⟨y', hy'R, hιy', hadj⟩
      have heq : y' = w.1 := hHom.emb_inj y' hy'R w.1 (hUR w.2) (hιy'.trans (htoV_some w).symm)
      rwa [← heq]
    by_cases hadj : Adjacent u.1 w.1 <;> simp [hadj, hiff]
  let g_plus_in : {v : V // p v} → ℝ := fun v => boundaryField β U (fun _ => 1) (embU.symm v).1
  have hg_plus_nn : ∀ v : {v : V // p v}, 0 ≤ g_plus_in v := fun v => by
    dsimp [g_plus_in]; unfold boundaryField
    exact mul_nonneg hβ (Finset.sum_nonneg fun _ _ => zero_le_one)
  -- Check `|inducedField p J.J 0 η v| ≤ g_plus_in v`
  have hind_le : ∀ (η : {v : V // ¬ p v} → Bool) (v : {v : V // p v}),
      |inducedField p J.J (fun _ => 0) η v| ≤ g_plus_in v := by
    intro η v
    let u : U := embU.symm v
    have huv : embU u = v := embU.apply_symm_apply v
    unfold inducedField
    rw [zero_add]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : (∑ w : {v : V // ¬ p v}, |J.J v.1 w.1 * spin (η w)|) ≤
        ∑ w : {v : V // ¬ p v}, F.J (embU u).1 w.1 := by
      refine Finset.sum_le_sum fun w _ => ?_
      rw [abs_mul, abs_of_nonneg (J.nonneg _ _), ← huv]
      have hs1 : |spin (η w)| = 1 := by cases η w <;> norm_num [spin]
      rw [hs1, mul_one]
      exact hJF _ _
    refine h1.trans (le_of_eq ?_)
    -- Show `∑_{w : ¬ p w} F.J (embU u).1 w.1 = boundaryField β U 1 u.1`
    change (∑ w : {v : V // ¬ p v}, F.J (embU u).1 w.1) =
      boundaryField β U (fun _ => 1) u.1
    unfold boundaryField
    rw [Finset.mul_sum]
    have hbond : ∀ w : {v : V // ¬ p v},
        F.J (embU u).1 w.1 =
        if ∃ y' ∈ closedCube z R, ι y' = some w.1 ∧ Adjacent u.1 y' then β * 1 else 0 := by
      intro w
      rw [hHom.interior_bonds u.1 (hltR u) (embU u).1 (htoV_some u) w.1]
      split_ifs <;> ring
    simp_rw [hbond, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij
      (fun (y' : Site) (hy' : y' ∈ neighbours u.1 \ U) =>
        let hadj : Adjacent u.1 y' :=
          (AppA1Local261GProof.mem_neighbours_iff_adjacent u.1 y').mp (Finset.mem_sdiff.mp hy').1
        let hy'R : y' ∈ closedCube z R :=
          AppA1Local261GProof.adjacent_mem_closedCube_of_pred hR (hU u.2) hadj
        let wy : V := (ι y').get (hHom.emb_some y' hy'R)
        have hnotp : ¬ p wy := by
          rintro ⟨y'', hy''U, hιy''⟩
          have heq : y'' = y' :=
            hHom.emb_inj y'' (hUR hy''U) y' hy'R
              (hιy''.trans (Option.some_get (hHom.emb_some y' hy'R)))
          exact (Finset.mem_sdiff.mp hy').2 (heq ▸ hy''U)
        (⟨wy, hnotp⟩ : {v : V // ¬ p v}))
      (fun y' hy' => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hadj := (AppA1Local261GProof.mem_neighbours_iff_adjacent u.1 y').mp
          (Finset.mem_sdiff.mp hy').1
        have hy'R := AppA1Local261GProof.adjacent_mem_closedCube_of_pred hR (hU u.2) hadj
        exact ⟨y', hy'R, (Option.some_get (hHom.emb_some y' hy'R)).symm, hadj⟩)
      (fun y₁ hy₁ y₂ hy₂ heq => by
        have hadj₁ := (AppA1Local261GProof.mem_neighbours_iff_adjacent u.1 y₁).mp
          (Finset.mem_sdiff.mp hy₁).1
        have hy₁R := AppA1Local261GProof.adjacent_mem_closedCube_of_pred hR (hU u.2) hadj₁
        have hadj₂ := (AppA1Local261GProof.mem_neighbours_iff_adjacent u.1 y₂).mp
          (Finset.mem_sdiff.mp hy₂).1
        have hy₂R := AppA1Local261GProof.adjacent_mem_closedCube_of_pred hR (hU u.2) hadj₂
        have hval : (ι y₁).get (hHom.emb_some y₁ hy₁R) = (ι y₂).get (hHom.emb_some y₂ hy₂R) :=
          congrArg Subtype.val heq
        have hι : ι y₁ = ι y₂ := by
          rw [← Option.some_get (hHom.emb_some y₁ hy₁R),
              ← Option.some_get (hHom.emb_some y₂ hy₂R), hval]
        exact hHom.emb_inj y₁ hy₁R y₂ hy₂R hι)
      (fun w hw => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        obtain ⟨y', hy'R, hιy', hadj⟩ := hw
        have hy'_nb := (AppA1Local261GProof.mem_neighbours_iff_adjacent u.1 y').mpr hadj
        have hy'_notU : y' ∉ U := fun hy'U => w.2 ⟨y', hy'U, hιy'⟩
        refine ⟨y', Finset.mem_sdiff.mpr ⟨hy'_nb, hy'_notU⟩, Subtype.ext ?_⟩
        exact Option.some.inj ((Option.some_get (hHom.emb_some y' hy'R)).trans hιy'))
      (fun _ _ => rfl)
  -- Prove Part 1
  have hpart1 : ∀ η : {v : V // ¬ p v} → Bool,
      |AppA1Local261GProof.condMeanOn J p (fun σ => spin (σ vx)) η| ≤
        boxMean β U (boundaryField β U (fun _ => 1)) x := by
    intro η
    have hcond_eq :
        AppA1Local261GProof.condMeanOn J p (fun σ => spin (σ vx)) η =
        spinMean (fun u w : {v : V // p v} => J.J u.1 w.1)
          (inducedField p J.J (fun _ => 0) η) (embU ⟨x, hx⟩) := by
      unfold AppA1Local261GProof.condMeanOn spinMean
      dsimp only
      congr 1; funext ξ
      rw [hemb_x]
      simp [Equiv.piEquivPiSubtypeProd, hpx]
    rw [hcond_eq]
    have hgin := (ginibre_abs_one_two_three_le (fun u w : {v : V // p v} => J.J u.1 w.1)
      (fun u w => J.nonneg u.1 w.1) g_plus_in (inducedField p J.J (fun _ => 0) η)
      (hind_le η) (embU ⟨x, hx⟩) (embU ⟨x, hx⟩) (embU ⟨x, hx⟩)).1
    have hgriff := gibbsMean_spinProd_mono
      (fun u w : {v : V // p v} => J.J u.1 w.1)
      (fun u w : {v : V // p v} => F.J u.1 w.1)
      (fun u w => J.nonneg u.1 w.1) (fun u w => hJF u.1 w.1)
      g_plus_in g_plus_in hg_plus_nn (fun _ => le_rfl)
      (Pi.single (embU ⟨x, hx⟩) 1)
    have hsp : (spinProd (Pi.single (embU ⟨x, hx⟩) 1) : ({v : V // p v} → Bool) → ℝ) =
        (fun ξ => spin (ξ (embU ⟨x, hx⟩))) := funext fun ξ => spinProd_single _ ξ
    rw [hsp] at hgriff
    have hrel := spinMean_relabel embU
      (fun u w : U => coupling β u.1 w.1)
      (fun u w : {v : V // p v} => F.J u.1 w.1)
      (fun u : U => boundaryField β U (fun _ => 1) u.1)
      g_plus_in hJ_eq (fun u => by dsimp [g_plus_in]; rw [embU.symm_apply_apply]) ⟨x, hx⟩
    have hbm : boxMean β U (boundaryField β U (fun _ => 1)) x =
        spinMean (fun u w : U => coupling β u.1 w.1)
          (fun u : U => boundaryField β U (fun _ => 1) u.1) ⟨x, hx⟩ := by
      unfold boxMean boxExpect spinMean
      congr 1; funext σ; simp [extend, hx]
    rw [hbm, hrel]
    exact hgin.trans hgriff
  -- Prove Part 2
  have hpart2 : ∀ a : V, ¬ p a →
      0 ≤ J.pair a vx ∧ J.pair a vx ≤ boxMean β U (boundaryField β U (fun _ => 1)) x := by
    intro a ha
    constructor
    · have hsp : (spinProd (Pi.single a 1 + Pi.single vx 1) : (V → Bool) → ℝ) =
          (fun σ => spin (σ a) * spin (σ vx)) := by
        funext σ; rw [spinProd_add, spinProd_single, spinProd_single]
      unfold FiniteGraph.pair FiniteGraph.expect
      rw [← hsp]
      exact gibbsMean_spinProd_nonneg J.J J.nonneg (fun _ => 0) (fun _ => le_rfl) _
    · have hsplit1 := sum_weight_split p J.J J.symm (fun _ => 0)
        (fun ξ => spin (ξ ⟨vx, hpx⟩)) (fun η => spin (η ⟨a, ha⟩))
      have hsplit2 := sum_weight_split p J.J J.symm (fun _ => 0) (fun _ => 1) (fun _ => 1)
      simp only [mul_one, one_mul] at hsplit2
      have hZ := partitionFn_pos J.J (fun _ => 0)
      unfold FiniteGraph.pair FiniteGraph.expect gibbsMean
      rw [div_le_iff₀ hZ]
      have hnum_comm :
          (∑ σ : V → Bool, weight J.J (fun _ => 0) σ * (spin (σ a) * spin (σ vx))) =
          ∑ σ : V → Bool, weight J.J (fun _ => 0) σ * (spin (σ vx) * spin (σ a)) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [hnum_comm]
      change (∑ σ : V → Bool, weight J.J (fun _ => 0) σ *
          ((fun ξ : {v : V // p v} → Bool => spin (ξ ⟨vx, hpx⟩)) (fun v => σ v.1) *
           (fun η : {v : V // ¬ p v} → Bool => spin (η ⟨a, ha⟩)) (fun v => σ v.1))) ≤
        boxMean β U (boundaryField β U (fun _ => 1)) x * partitionFn J.J (fun _ => 0)
      rw [hsplit1, partitionFn, hsplit2, Finset.mul_sum]
      refine Finset.sum_le_sum fun η _ => ?_
      let Z_in := partitionFn (fun u w : {v : V // p v} => J.J u.1 w.1)
        (inducedField p J.J (fun _ => 0) η)
      have hZ_in_pos : 0 < Z_in := partitionFn_pos _ _
      have hcond := hpart1 η
      have hcond_eq :
          AppA1Local261GProof.condMeanOn J p (fun σ => spin (σ vx)) η =
          (∑ ξ : {v : V // p v} → Bool,
            weight (fun u w : {v : V // p v} => J.J u.1 w.1)
              (inducedField p J.J (fun _ => 0) η) ξ * spin (ξ ⟨vx, hpx⟩)) / Z_in := by
        unfold AppA1Local261GProof.condMeanOn gibbsMean
        dsimp only
        congr 1
        refine Finset.sum_congr rfl fun ξ _ => ?_
        simp [Equiv.piEquivPiSubtypeProd, hpx]
      rw [hcond_eq, abs_div, abs_of_pos hZ_in_pos, div_le_iff₀ hZ_in_pos] at hcond
      have hspin_abs : |spin (η ⟨a, ha⟩)| = 1 := by cases η ⟨a, ha⟩ <;> norm_num [spin]
      have hinner_le :
          spin (η ⟨a, ha⟩) *
            (∑ ξ, weight (fun u w : {v : V // p v} => J.J u.1 w.1)
              (inducedField p J.J (fun _ => 0) η) ξ * spin (ξ ⟨vx, hpx⟩)) ≤
          boxMean β U (boundaryField β U (fun _ => 1)) x * Z_in := by
        calc spin (η ⟨a, ha⟩) *
              (∑ ξ, weight (fun u w : {v : V // p v} => J.J u.1 w.1)
                (inducedField p J.J (fun _ => 0) η) ξ * spin (ξ ⟨vx, hpx⟩))
            ≤ |spin (η ⟨a, ha⟩) *
                (∑ ξ, weight (fun u w : {v : V // p v} => J.J u.1 w.1)
                  (inducedField p J.J (fun _ => 0) η) ξ * spin (ξ ⟨vx, hpx⟩))| := le_abs_self _
          _ = |∑ ξ, weight (fun u w : {v : V // p v} => J.J u.1 w.1)
                (inducedField p J.J (fun _ => 0) η) ξ * spin (ξ ⟨vx, hpx⟩)| := by
              rw [abs_mul, hspin_abs, one_mul]
          _ ≤ boxMean β U (boundaryField β U (fun _ => 1)) x * Z_in := hcond
      have hm := mul_le_mul_of_nonneg_left hinner_le
        (Real.exp_pos _ : 0 < outerWeight p J.J (fun _ => 0) η).le
      dsimp only [Z_in, partitionFn] at hm
      calc outerWeight p J.J (fun _ => 0) η *
            (spin (η ⟨a, ha⟩) * ∑ ξ, weight (fun u w : {v : V // p v} => J.J u.1 w.1)
              (inducedField p J.J (fun _ => 0) η) ξ * spin (ξ ⟨vx, hpx⟩))
          ≤ outerWeight p J.J (fun _ => 0) η *
              (boxMean β U (boundaryField β U (fun _ => 1)) x *
                ∑ ξ, weight (fun u w : {v : V // p v} => J.J u.1 w.1)
                  (inducedField p J.J (fun _ => 0) η) ξ) := hm
        _ = boxMean β U (boundaryField β U (fun _ => 1)) x *
              (outerWeight p J.J (fun _ => 0) η *
                ∑ ξ, weight (fun u w : {v : V // p v} => J.J u.1 w.1)
                  (inducedField p J.J (fun _ => 0) η) ξ) := by ring
  exact ⟨hpart1, hpart2⟩

/-- **`(J3)` Markov Shell-Conditioning & Cross-Ratio Decoupling on Subgraphs:**
On any finite ferromagnetic graph `J : FiniteGraph V`, let `p_int : V → Prop` (`DecidablePred p_int`)
be an interior vertex set and `p_sh : V → Prop` (`DecidablePred p_sh`) a disjoint boundary shell
(`∀ v, p_int v → ¬ p_sh v`) such that `J` has no edges from `p_int` to `{v | ¬ p_int v ∧ ¬ p_sh v}`.
Let `E_in : (V → Bool) → Prop` (`DecidablePred E_in`) depend only on `p_int` and
`E_out : (V → Bool) → Prop` (`DecidablePred E_out`) depend only on `¬ p_int`.
If `P₀ > 0` and `ε ≥ 0` bound the conditional probability of `E_in` given every shell assignment:
  `∀ η : {v : V // ¬ p_int v} → Bool, Real.exp (-ε) * P₀ ≤ condMeanOn J p_int 1_{E_in} η ≤ Real.exp ε * P₀`,
then with `P_J(E) := J.expect (fun σ => if E σ then 1 else 0)`:
1. `Real.exp (-ε) * P₀ ≤ P_J E_in ∧ P_J E_in ≤ Real.exp ε * P₀`,
2. `Real.exp (-ε) * P₀ * P_J E_out ≤ P_J (fun σ => E_in σ ∧ E_out σ) ∧`
   `P_J (fun σ => E_in σ ∧ E_out σ) ≤ Real.exp ε * P₀ * P_J E_out`,
3. Whenever `0 < P_J E_out`,
   `|Real.log (P_J (fun σ => E_in σ ∧ E_out σ) / (P_J E_in * P_J E_out))| ≤ 2 * ε`. -/
theorem j3_markov_shell_decoupling {V : Type*} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (p_int : V → Prop) [DecidablePred p_int]
    (E_in E_out : (V → Bool) → Prop) [DecidablePred E_in] [DecidablePred E_out]
    (hEin_dep : ∀ σ₁ σ₂ : V → Bool, (∀ v, p_int v → σ₁ v = σ₂ v) → (E_in σ₁ ↔ E_in σ₂))
    (hEout_dep : ∀ σ₁ σ₂ : V → Bool, (∀ v, ¬ p_int v → σ₁ v = σ₂ v) → (E_out σ₁ ↔ E_out σ₂))
    {P₀ ε : ℝ} (hP₀ : 0 < P₀) (_hε : 0 ≤ ε)
    (hcond : ∀ η : {v : V // ¬ p_int v} → Bool,
      Real.exp (-ε) * P₀ ≤
        AppA1Local261GProof.condMeanOn J p_int (fun σ => if E_in σ then 1 else 0) η ∧
      AppA1Local261GProof.condMeanOn J p_int (fun σ => if E_in σ then 1 else 0) η ≤
        Real.exp ε * P₀) :
    (Real.exp (-ε) * P₀ ≤ J.expect (fun σ => if E_in σ then 1 else 0) ∧
      J.expect (fun σ => if E_in σ then 1 else 0) ≤ Real.exp ε * P₀) ∧
    (Real.exp (-ε) * P₀ * J.expect (fun σ => if E_out σ then 1 else 0) ≤
        J.expect (fun σ => if E_in σ ∧ E_out σ then 1 else 0) ∧
      J.expect (fun σ => if E_in σ ∧ E_out σ then 1 else 0) ≤
        Real.exp ε * P₀ * J.expect (fun σ => if E_out σ then 1 else 0)) ∧
    (0 < J.expect (fun σ => if E_out σ then 1 else 0) →
      |Real.log (J.expect (fun σ => if E_in σ ∧ E_out σ then 1 else 0) /
        (J.expect (fun σ => if E_in σ then 1 else 0) *
          J.expect (fun σ => if E_out σ then 1 else 0)))| ≤ 2 * ε) := by
  let join := (Equiv.piEquivPiSubtypeProd p_int (fun _ => Bool)).symm
  let F_in : ({v : V // p_int v} → Bool) → ℝ := fun ξ =>
    if E_in (fun v => if hv : p_int v then ξ ⟨v, hv⟩ else true) then 1 else 0
  have hFin_eq : ∀ σ : V → Bool, F_in (fun v => σ v.1) = (if E_in σ then 1 else 0) := by
    intro σ
    have hiff : E_in (fun v => if hv : p_int v then σ v else true) ↔ E_in σ :=
      hEin_dep _ σ (fun v hv => by simp [hv])
    by_cases h : E_in σ
    · have h' : E_in (fun v => if hv : p_int v then σ v else true) := hiff.mpr h
      simp only [F_in, h, h', ite_true]
    · have h' : ¬ E_in (fun v => if hv : p_int v then σ v else true) := fun hc => h (hiff.mp hc)
      simp only [F_in, h, h', ite_false]
  have hcond_Fin : ∀ η : {v : V // ¬ p_int v} → Bool,
      Real.exp (-ε) * P₀ ≤
        gibbsMean (fun u w : {v : V // p_int v} => J.J u.1 w.1)
          (inducedField p_int J.J (fun _ => 0) η) F_in ∧
      gibbsMean (fun u w : {v : V // p_int v} => J.J u.1 w.1)
          (inducedField p_int J.J (fun _ => 0) η) F_in ≤
        Real.exp ε * P₀ := by
    intro η
    have heq : gibbsMean (fun u w : {v : V // p_int v} => J.J u.1 w.1)
        (inducedField p_int J.J (fun _ => 0) η) F_in =
        AppA1Local261GProof.condMeanOn J p_int (fun σ => if E_in σ then 1 else 0) η := by
      unfold AppA1Local261GProof.condMeanOn
      congr 1; funext ξ
      have h1 := hFin_eq (join (ξ, η))
      have h2 : (fun v : {v : V // p_int v} => join (ξ, η) v.1) = ξ := by
        funext v; simp [join, Equiv.piEquivPiSubtypeProd, v.2]
      rwa [h2] at h1
    rw [heq]
    exact hcond η
  -- General weighted outer expectation helper for any `G_out : ({v // ¬ p_int v} → Bool) → ℝ` (`0 ≤ G_out`)
  have hgen : ∀ (G_out : ({v : V // ¬ p_int v} → Bool) → ℝ), (∀ η, 0 ≤ G_out η) →
      Real.exp (-ε) * P₀ * J.expect (fun σ => G_out (fun v => σ v.1)) ≤
        J.expect (fun σ => F_in (fun v => σ v.1) * G_out (fun v => σ v.1)) ∧
      J.expect (fun σ => F_in (fun v => σ v.1) * G_out (fun v => σ v.1)) ≤
        Real.exp ε * P₀ * J.expect (fun σ => G_out (fun v => σ v.1)) := by
    intro G_out hG_nn
    have hZ := partitionFn_pos J.J (fun _ => 0)
    have hs1 := sum_weight_split p_int J.J J.symm (fun _ => 0) F_in G_out
    have hs2 := sum_weight_split p_int J.J J.symm (fun _ => 0) (fun _ => 1) G_out
    simp only [mul_one] at hs2
    unfold FiniteGraph.expect gibbsMean
    have h1eq : (fun σ : V → Bool => 1 * G_out (fun v => σ v.1)) =
        (fun σ => G_out (fun v => σ v.1)) := funext fun _ => one_mul _
    rw [← h1eq] at *
    constructor
    · rw [mul_div_assoc', div_le_div_iff_of_pos_right hZ, hs1, hs2, Finset.mul_sum]
      refine Finset.sum_le_sum fun η _ => ?_
      have hZ_in := partitionFn_pos (fun u w : {v : V // p_int v} => J.J u.1 w.1)
        (inducedField p_int J.J (fun _ => 0) η)
      have hlo := (le_div_iff₀ hZ_in).mp (hcond_Fin η).1
      have hcoeff : 0 ≤ outerWeight p_int J.J (fun _ => 0) η * G_out η :=
        mul_nonneg (Real.exp_pos _).le (hG_nn η)
      have hm := mul_le_mul_of_nonneg_left hlo hcoeff
      unfold partitionFn at hm
      linarith
    · rw [mul_div_assoc', div_le_div_iff_of_pos_right hZ, hs1, hs2, Finset.mul_sum]
      refine Finset.sum_le_sum fun η _ => ?_
      have hZ_in := partitionFn_pos (fun u w : {v : V // p_int v} => J.J u.1 w.1)
        (inducedField p_int J.J (fun _ => 0) η)
      have hhi := (div_le_iff₀ hZ_in).mp (hcond_Fin η).2
      have hcoeff : 0 ≤ outerWeight p_int J.J (fun _ => 0) η * G_out η :=
        mul_nonneg (Real.exp_pos _).le (hG_nn η)
      have hm := mul_le_mul_of_nonneg_left hhi hcoeff
      unfold partitionFn at hm
      linarith
  -- Part 1: `G_out = 1`
  have h1 : Real.exp (-ε) * P₀ ≤ J.expect (fun σ => if E_in σ then 1 else 0) ∧
      J.expect (fun σ => if E_in σ then 1 else 0) ≤ Real.exp ε * P₀ := by
    have hg1 := hgen (fun _ => 1) (fun _ => zero_le_one)
    have hone : J.expect (fun _ => (1 : ℝ)) = 1 := gibbsMean_const J.J (fun _ => 0) 1
    have hfeq : (fun σ : V → Bool => F_in (fun v => σ v.1) * 1) =
        (fun σ => if E_in σ then (1 : ℝ) else 0) :=
      funext fun σ => by rw [mul_one, hFin_eq σ]
    rw [hone, mul_one, mul_one, hfeq] at hg1
    exact hg1
  -- Part 2: `G_out = 1_{E_out}`
  let G_out : ({v : V // ¬ p_int v} → Bool) → ℝ := fun η =>
    if E_out (fun v => if hv : p_int v then true else η ⟨v, hv⟩) then 1 else 0
  have hGout_eq : ∀ σ : V → Bool, G_out (fun v => σ v.1) = (if E_out σ then 1 else 0) := by
    intro σ
    have hiff : E_out (fun v => if hv : p_int v then true else σ v) ↔ E_out σ :=
      hEout_dep _ σ (fun v hv => by simp [hv])
    by_cases h : E_out σ
    · have h' : E_out (fun v => if hv : p_int v then true else σ v) := hiff.mpr h
      simp only [G_out, h, h', ite_true]
    · have h' : ¬ E_out (fun v => if hv : p_int v then true else σ v) := fun hc => h (hiff.mp hc)
      simp only [G_out, h, h', ite_false]
  have h2 : Real.exp (-ε) * P₀ * J.expect (fun σ => if E_out σ then 1 else 0) ≤
        J.expect (fun σ => if E_in σ ∧ E_out σ then 1 else 0) ∧
      J.expect (fun σ => if E_in σ ∧ E_out σ then 1 else 0) ≤
        Real.exp ε * P₀ * J.expect (fun σ => if E_out σ then 1 else 0) := by
    have hg2 := hgen G_out (fun η => by dsimp [G_out]; split_ifs <;> positivity)
    have hprod_eq : (fun σ : V → Bool => F_in (fun v => σ v.1) * G_out (fun v => σ v.1)) =
        (fun σ => if E_in σ ∧ E_out σ then (1 : ℝ) else 0) := by
      funext σ
      rw [hFin_eq σ, hGout_eq σ]
      by_cases hi : E_in σ <;> by_cases ho : E_out σ <;> simp [hi, ho]
    have hout_eq : (fun σ : V → Bool => G_out (fun v => σ v.1)) =
        (fun σ => if E_out σ then (1 : ℝ) else 0) := funext hGout_eq
    rwa [hprod_eq, hout_eq] at hg2
  -- Part 3: log cross-ratio bound `≤ 2 * ε`
  refine ⟨h1, h2, fun hPout_pos => ?_⟩
  have hPin_pos : 0 < J.expect (fun σ => if E_in σ then 1 else 0) :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) hP₀) h1.1
  have hPboth_pos : 0 < J.expect (fun σ => if E_in σ ∧ E_out σ then 1 else 0) :=
    lt_of_lt_of_le (mul_pos (mul_pos (Real.exp_pos _) hP₀) hPout_pos) h2.1
  have hden_pos : 0 < J.expect (fun σ => if E_in σ then 1 else 0) *
      J.expect (fun σ => if E_out σ then 1 else 0) := mul_pos hPin_pos hPout_pos
  have hrat_lo : Real.exp (-(2 * ε)) ≤
      J.expect (fun σ => if E_in σ ∧ E_out σ then 1 else 0) /
        (J.expect (fun σ => if E_in σ then 1 else 0) *
          J.expect (fun σ => if E_out σ then 1 else 0)) := by
    rw [le_div_iff₀ hden_pos]
    calc Real.exp (-(2 * ε)) *
          (J.expect (fun σ => if E_in σ then 1 else 0) *
            J.expect (fun σ => if E_out σ then 1 else 0))
        ≤ Real.exp (-(2 * ε)) *
            ((Real.exp ε * P₀) * J.expect (fun σ => if E_out σ then 1 else 0)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h1.2 hPout_pos.le) (Real.exp_pos _).le
      _ = Real.exp (-ε) * P₀ * J.expect (fun σ => if E_out σ then 1 else 0) := by
          have hex : Real.exp (-(2 * ε)) * Real.exp ε = Real.exp (-ε) := by
            rw [← Real.exp_add]; congr 1; ring
          calc Real.exp (-(2 * ε)) * ((Real.exp ε * P₀) * J.expect (fun σ => if E_out σ then 1 else 0))
              = (Real.exp (-(2 * ε)) * Real.exp ε) * P₀ * J.expect (fun σ => if E_out σ then 1 else 0) := by ring
            _ = _ := by rw [hex]
      _ ≤ J.expect (fun σ => if E_in σ ∧ E_out σ then 1 else 0) := h2.1
  have hrat_hi :
      J.expect (fun σ => if E_in σ ∧ E_out σ then 1 else 0) /
        (J.expect (fun σ => if E_in σ then 1 else 0) *
          J.expect (fun σ => if E_out σ then 1 else 0)) ≤ Real.exp (2 * ε) := by
    rw [div_le_iff₀ hden_pos]
    calc J.expect (fun σ => if E_in σ ∧ E_out σ then 1 else 0)
        ≤ Real.exp ε * P₀ * J.expect (fun σ => if E_out σ then 1 else 0) := h2.2
      _ = Real.exp (2 * ε) * ((Real.exp (-ε) * P₀) * J.expect (fun σ => if E_out σ then 1 else 0)) := by
          have hex : Real.exp (2 * ε) * Real.exp (-ε) = Real.exp ε := by
            rw [← Real.exp_add]; congr 1; ring
          calc Real.exp ε * P₀ * J.expect (fun σ => if E_out σ then 1 else 0)
              = (Real.exp (2 * ε) * Real.exp (-ε)) * P₀ * J.expect (fun σ => if E_out σ then 1 else 0) := by rw [hex]
            _ = _ := by ring
      _ ≤ Real.exp (2 * ε) *
            (J.expect (fun σ => if E_in σ then 1 else 0) *
              J.expect (fun σ => if E_out σ then 1 else 0)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h1.1 hPout_pos.le) (Real.exp_pos _).le
  rw [abs_le]
  constructor
  · have hlog := Real.log_le_log (Real.exp_pos _) hrat_lo
    rwa [Real.log_exp] at hlog
  · have hlog := Real.log_le_log (div_pos hPboth_pos hden_pos) hrat_hi
    rwa [Real.log_exp] at hlog

/-! #### 3.1 3D Lattice Shell Counting, Lemma A.3 Shift `(A.3)`, and Section A.2 Fact (c) -/

private lemma card_closedCube_eq (z : Site) (k : ℕ) :
    (closedCube z k).card = (2 * k + 1) ^ 3 := by
  unfold closedCube
  rw [Fintype.card_piFinset]
  have h1 : ∀ i : Fin 3, (Finset.Icc (z i - (k : ℤ)) (z i + (k : ℤ))).card = 2 * k + 1 := by
    intro i
    rw [Int.card_Icc]
    have hdiff : z i + (k : ℤ) + 1 - (z i - (k : ℤ)) = ((2 * k + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [hdiff, Int.toNat_natCast]
  simp [h1]

private lemma mem_closedCube_iff_supDist (z y : Site) (k : ℕ) :
    y ∈ closedCube z k ↔ supDist y z ≤ k := by
  constructor
  · intro hy
    simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hy
    unfold supDist supNorm
    refine Finset.sup_le fun i _ => ?_
    have hyi := hy i
    have habs : |y i - z i| ≤ (k : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    have heq : (((y - z) i).natAbs : ℤ) = |y i - z i| := (Int.abs_eq_natAbs _).symm
    exact Int.ofNat_le.mp (heq.trans_le habs)
  · exact AppA1Local261GProof.mem_closedCube_of_supDist_le

private lemma card_shell_supDist_le (x : Site) {k : ℕ} (hk : 1 ≤ k) :
    (((closedCube x k).filter fun y : Site => supDist y x = k).card : ℝ) ≤ 26 * (k : ℝ) ^ 2 := by
  have hsub : ((closedCube x k).filter fun y : Site => supDist y x = k) ⊆
      closedCube x k \ closedCube x (k - 1) := by
    intro y hy
    obtain ⟨hyk, hdist⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_sdiff.mpr ⟨hyk, fun hy_prev => ?_⟩
    have hle := (mem_closedCube_iff_supDist x y (k - 1)).mp hy_prev
    omega
  have hprev_sub : closedCube x (k - 1) ⊆ closedCube x k :=
    AppA1Local261GProof.closedCube_mono x (Nat.sub_le k 1)
  have hcard_nat :
      ((closedCube x k).filter fun y : Site => supDist y x = k).card ≤
      (2 * k + 1) ^ 3 - (2 * (k - 1) + 1) ^ 3 := by
    calc ((closedCube x k).filter fun y : Site => supDist y x = k).card
        ≤ (closedCube x k \ closedCube x (k - 1)).card := Finset.card_le_card hsub
      _ = (closedCube x k).card - (closedCube x (k - 1)).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hprev_sub]
      _ = (2 * k + 1) ^ 3 - (2 * (k - 1) + 1) ^ 3 := by
          rw [card_closedCube_eq, card_closedCube_eq]
  have hle_pow : (2 * (k - 1) + 1) ^ 3 ≤ (2 * k + 1) ^ 3 :=
    Nat.pow_le_pow_left (by omega) 3
  have hcast : (((2 * k + 1) ^ 3 - (2 * (k - 1) + 1) ^ 3 : ℕ) : ℝ) =
      (2 * (k : ℝ) + 1) ^ 3 - (2 * (k : ℝ) - 1) ^ 3 := by
    rw [Nat.cast_sub hle_pow]
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
    push_cast
    rw [hk1]
    ring
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  calc (((closedCube x k).filter fun y : Site => supDist y x = k).card : ℝ)
      ≤ (((2 * k + 1) ^ 3 - (2 * (k - 1) + 1) ^ 3 : ℕ) : ℝ) := Nat.cast_le.mpr hcard_nat
    _ = (2 * (k : ℝ) + 1) ^ 3 - (2 * (k : ℝ) - 1) ^ 3 := hcast
    _ = 24 * (k : ℝ) ^ 2 + 2 := by ring
    _ ≤ 26 * (k : ℝ) ^ 2 := by nlinarith

/-- **Section A.2 Fact (c) (`LowTemp` Lemma 3.1 weighted covariance & variance bound for all `L ≥ 1`):**
Proved directly from `h.upstream.lowtemp_decay_inv_dist`, `h.upstream.pair_near_critical`,
`h.upstream.plus_trans_inv`, and `h.critical.critical_pair_bounds`:
for every density constant `D_dens > 0`, there exists `C_D > 0` such that eventually as `β ↓ β_c`,
for every integer scale `1 ≤ r ≤ N(β, δ)`, every `L ≥ 1`, every finite set `S : Finset Site`, and
every probability weight `V : Site → ℝ` on `S` (`∀ y, 0 ≤ V y`, `∑ y ∈ S, V y = 1`,
`∀ y ∈ S, V y ≤ D_dens / (L * (r : ℝ)) ^ 3`),
1. `∀ x : Site, ∑ y ∈ S, V y * truncPair β x y ≤ C_D * criticalA r / L`, and
2. `∑ x ∈ S, ∑ y ∈ S, V x * V y * truncPair β x y ≤ C_D * criticalA r / L`. -/
theorem fact_c_lowtemp_weighted_cov {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ) {D_dens : ℝ} (hD : 0 < D_dens) :
    ∃ C_D : ℝ, 0 < C_D ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        ∀ (r : ℕ) (L : ℝ) (S : Finset Site) (V : Site → ℝ),
          1 ≤ r → r ≤ firstExcessScale β δ → 1 ≤ L →
          (∀ y, 0 ≤ V y) → (∑ y ∈ S, V y = 1) →
          (∀ y ∈ S, V y ≤ D_dens / (L * (r : ℝ)) ^ 3) →
          (∀ x : Site, ∑ y ∈ S, V y * truncPair β x y ≤ C_D * criticalA r / L) ∧
          (∑ x ∈ S, ∑ y ∈ S, V x * V y * truncPair β x y ≤ C_D * criticalA r / L) := by
  let pMinus : ℝ := (1 + 2 * Δ) / 2
  let pPlus : ℝ := (2 * Δ + 3 / 2) / 2
  have hpM1 : 1 < pMinus := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpM2 : pMinus < 2 * Δ := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpP1 : 2 * Δ < pPlus := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  have hpP2 : pPlus < 3 / 2 := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  obtain ⟨c_A, C_A, hc_A, hC_A, _, hA_ratio⟩ :=
    h.critical.critical_pair_bounds pMinus pPlus hpM1 hpM2 hpP1 hpP2
  obtain ⟨_, C_G, _, hC_G, hG_near⟩ := h.upstream.pair_near_critical
  obtain ⟨C_LT, hC_LT, hLT_decay⟩ := h.lowtemp_decay_inv_dist
  have hA1_pos : 0 < criticalA 1 := h.critical.criticalA_pos 1
  let C_D : ℝ := D_dens * (C_A / criticalA 1) + 26 * C_G * C_A * D_dens +
    104 * C_LT * D_dens + C_LT
  refine ⟨C_D, by dsimp [C_D]; positivity, ?_⟩
  filter_upwards [hG_near, hLT_decay, h.upstream.plus_trans_inv, h.upstream.truncPair_nonneg] with
    β hGβ hLTβ htrans hT_nn
  intro r L S V hr1 hrN hL1 hV_nn hV_sum hV_dens
  have hAr_pos : 0 < criticalA r := h.critical.criticalA_pos r
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hLr_pos : 0 < L * (r : ℝ) := mul_pos hL_pos hr_pos
  have hL3_ge_L : L ≤ L ^ 3 := by
    calc L = L * 1 := (mul_one L).symm
      _ ≤ L * L ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hL_pos.le
      _ = L ^ 3 := by ring
  have hone_x : ∀ x : Site, ∑ y ∈ S, V y * truncPair β x y ≤ C_D * criticalA r / L := by
    intro x
    let M : ℕ := max r ⌈L * (r : ℝ)⌉₊
    have hrM : r ≤ M := le_max_left _ _
    have hLr_le_M : L * (r : ℝ) ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hM_le_2Lr : (M : ℝ) ≤ 2 * (L * (r : ℝ)) := by
      dsimp [M]
      rw [Nat.cast_max]
      refine max_le (by nlinarith) ?_
      have hceil_lt : (⌈L * (r : ℝ)⌉₊ : ℝ) < L * (r : ℝ) + 1 := Nat.ceil_lt_add_one hLr_pos.le
      have h1_le_Lr : 1 ≤ L * (r : ℝ) := by
        have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        nlinarith
      linarith
    -- Split `S` into `{y = x}`, `{1 ≤ |y - x| < r}`, `{r ≤ |y - x| ≤ M}`, and `{M < |y - x|}`
    let S0 := S.filter fun y => supDist y x = 0
    let S1 := S.filter fun y => 1 ≤ supDist y x ∧ supDist y x < r
    let S2 := S.filter fun y => r ≤ supDist y x ∧ supDist y x ≤ M
    let S3 := S.filter fun y => M < supDist y x
    have hsplit_S :
        ∑ y ∈ S, V y * truncPair β x y ≤
        (∑ y ∈ S0, V y * truncPair β x y) +
        (∑ y ∈ S1, V y * truncPair β x y) +
        (∑ y ∈ S2, V y * truncPair β x y) +
        (∑ y ∈ S3, V y * truncPair β x y) := by
      have hcov : S ⊆ S0 ∪ (S1 ∪ (S2 ∪ S3)) := by
        intro y hy
        simp only [S0, S1, S2, S3, Finset.mem_union, Finset.mem_filter]
        have hd : supDist y x = 0 ∨ (1 ≤ supDist y x ∧ supDist y x < r) ∨
            (r ≤ supDist y x ∧ supDist y x ≤ M) ∨ M < supDist y x := by omega
        rcases hd with h0 | h1 | h2 | h3
        · exact Or.inl ⟨hy, h0⟩
        · exact Or.inr (Or.inl ⟨hy, h1⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hy, h2⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hy, h3⟩))
      refine (Finset.sum_le_sum_of_subset_of_nonneg hcov fun y _ _ =>
        mul_nonneg (hV_nn y) (hT_nn x y)).trans ?_
      have h_u_nn : ∀ A B : Finset Site,
          ∑ y ∈ A ∪ B, V y * truncPair β x y ≤
            (∑ y ∈ A, V y * truncPair β x y) + (∑ y ∈ B, V y * truncPair β x y) := by
        intro A B
        rw [← Finset.sum_union_inter]
        have : 0 ≤ ∑ y ∈ A ∩ B, V y * truncPair β x y :=
          Finset.sum_nonneg fun y _ => mul_nonneg (hV_nn y) (hT_nn x y)
        linarith
      linarith [h_u_nn S0 (S1 ∪ (S2 ∪ S3)), h_u_nn S1 (S2 ∪ S3), h_u_nn S2 S3]
    -- Region 0 (`S0 ⊆ {x}`):
    have hplusPair_le1 : ∀ u w : Site, plusPair β u w ≤ 1 := fun u w => by
      unfold plusPair plusExpect
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun σ => ?_)).trans_eq ?_
      · rw [Real.norm_eq_abs]
        cases σ u <;> cases σ w <;> norm_num [spin]
      · simp [probReal_univ]
    have htrunc_le1 : ∀ u w : Site, truncPair β u w ≤ 1 := fun u w => by
      unfold truncPair
      linarith [hplusPair_le1 u w, sq_nonneg (spontMag β)]
    have hS0_le : ∑ y ∈ S0, V y * truncPair β x y ≤
        (D_dens * (C_A / criticalA 1)) * criticalA r / L := by
      have hS0_sub : S0 ⊆ {x} := by
        intro y hy
        have hd0 : supDist y x = 0 := (Finset.mem_filter.mp hy).2
        rw [Finset.mem_singleton]
        funext i
        have hi : ((y - x) i).natAbs ≤ 0 :=
          (Finset.le_sup (f := fun j : Fin 3 => ((y - x) j).natAbs) (Finset.mem_univ i)).trans hd0.le
        have hsub : y i - x i = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hi)
        omega
      by_cases hxS : x ∈ S
      · calc ∑ y ∈ S0, V y * truncPair β x y
            ≤ ∑ y ∈ ({x} : Finset Site), (D_dens / (L * (r : ℝ)) ^ 3) * 1 := by
              refine (Finset.sum_le_sum_of_subset_of_nonneg hS0_sub fun y _ _ =>
                mul_nonneg (hV_nn y) (hT_nn x y)).trans (Finset.sum_le_sum fun y hy => ?_)
              have hyx : y = x := Finset.mem_singleton.mp hy
              subst hyx
              exact mul_le_mul (hV_dens y hxS) (htrunc_le1 y y) (hT_nn y y) (by positivity)
          _ = D_dens / (L * (r : ℝ)) ^ 3 := by simp
          _ ≤ (D_dens * (C_A / criticalA 1)) * criticalA r / L := by
              have hA1r := (hA_ratio 1 r le_rfl hr1).2
              simp only [Nat.cast_one, div_one] at hA1r
              have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
              have hpow_le : (r : ℝ) ^ pPlus ≤ (r : ℝ) ^ (3 : ℕ) := by
                rw [← Real.rpow_natCast]
                exact Real.rpow_le_rpow_of_exponent_le hr_ge1 (by push_cast; linarith)
              rw [div_le_div_iff₀ (pow_pos hLr_pos 3) hL_pos]
              have h2 : criticalA 1 ≤ C_A * (r : ℝ) ^ 3 * criticalA r :=
                ((div_le_iff₀ hAr_pos).mp hA1r).trans
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hpow_le hC_A.le) hAr_pos.le)
              have h3 : L * criticalA 1 ≤ L ^ 3 * (C_A * (r : ℝ) ^ 3 * criticalA r) :=
                mul_le_mul hL3_ge_L h2 hA1_pos.le (by positivity)
              have h4 := mul_le_mul_of_nonneg_left h3 (div_nonneg hD.le hA1_pos.le)
              have hlhs : (D_dens / criticalA 1) * (L * criticalA 1) = D_dens * L := by
                field_simp [hA1_pos.ne']
              have hrhs : (D_dens / criticalA 1) * (L ^ 3 * (C_A * (r : ℝ) ^ 3 * criticalA r)) =
                  D_dens * (C_A / criticalA 1) * criticalA r * (L * (r : ℝ)) ^ 3 := by
                field_simp [hA1_pos.ne']
              linarith
      · have hS0_empty : S0 = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro y hy
          have hyx : y = x := Finset.mem_singleton.mp (hS0_sub hy)
          exact hxS (hyx ▸ (Finset.mem_filter.mp hy).1)
        rw [hS0_empty, Finset.sum_empty]
        positivity
    -- Region 1 (`1 ≤ supDist y x < r`):
    have hS1_le : ∑ y ∈ S1, V y * truncPair β x y ≤
        (26 * C_G * C_A * D_dens) * criticalA r / L := by
      -- Group `y ∈ S1` by `k = supDist y x ∈ Finset.Ico 1 r`
      have hmaps1 : ∀ y ∈ S1, supDist y x ∈ Finset.Ico 1 r := fun y hy =>
        Finset.mem_Ico.mpr (Finset.mem_filter.mp hy).2
      rw [← Finset.sum_fiberwise_of_maps_to hmaps1]
      have hshell1 : ∀ k ∈ Finset.Ico 1 r,
          (∑ y ∈ S1.filter (fun y => supDist y x = k), V y * truncPair β x y) ≤
          (D_dens / (L * (r : ℝ)) ^ 3) * (26 * C_G * C_A * (r : ℝ) ^ 2 * criticalA r) := by
        intro k hk
        obtain ⟨hk1, hkr⟩ := Finset.mem_Ico.mp hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hsub_k : S1.filter (fun y => supDist y x = k) ⊆
            (closedCube x k).filter (fun y => supDist y x = k) := by
          intro y hy
          have hdist : supDist y x = k := (Finset.mem_filter.mp hy).2
          exact Finset.mem_filter.mpr ⟨(mem_closedCube_iff_supDist x y k).mpr hdist.le, hdist⟩
        have hterm_k : ∀ y ∈ S1.filter (fun y => supDist y x = k),
            V y * truncPair β x y ≤
            (D_dens / (L * (r : ℝ)) ^ 3) * (C_G * C_A * ((r : ℝ) / (k : ℝ)) ^ pPlus * criticalA r) := by
          intro y hy
          have hyS : y ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
          have hdist : supDist y x = k := (Finset.mem_filter.mp hy).2
          have hyx_ne : y - x ≠ 0 := by
            intro h0
            have : supDist y x = 0 := by
              unfold supDist supNorm; rw [h0]
              exact Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ => by simp)
            omega
          have hT_le_G : truncPair β x y ≤ plusPair β 0 (y - x) := by
            have htr := (htrans 0 (y - x) x).1
            rw [zero_add, sub_add_cancel] at htr
            unfold truncPair
            linarith [htr, sq_nonneg (spontMag β)]
          have hG_yx := (hGβ (y - x) hyx_ne).2
          have hnorm_yx : supNorm (y - x) = k := hdist
          rw [hnorm_yx, Nat.min_eq_left (hkr.le.trans hrN)] at hG_yx
          have hA_kr := (div_le_iff₀ hAr_pos).mp (hA_ratio k r hk1 hkr.le).2
          have hT_ub : truncPair β x y ≤ C_G * C_A * ((r : ℝ) / (k : ℝ)) ^ pPlus * criticalA r := by
            calc truncPair β x y
                ≤ C_G * criticalA k := hT_le_G.trans hG_yx
              _ ≤ C_G * (C_A * ((r : ℝ) / (k : ℝ)) ^ pPlus * criticalA r) :=
                  mul_le_mul_of_nonneg_left hA_kr hC_G.le
              _ = C_G * C_A * ((r : ℝ) / (k : ℝ)) ^ pPlus * criticalA r := by ring
          exact mul_le_mul (hV_dens y hyS) hT_ub (hT_nn x y) (by positivity)
        calc ∑ y ∈ S1.filter (fun y => supDist y x = k), V y * truncPair β x y
            ≤ ∑ _y ∈ S1.filter (fun y => supDist y x = k),
                (D_dens / (L * (r : ℝ)) ^ 3) * (C_G * C_A * ((r : ℝ) / (k : ℝ)) ^ pPlus * criticalA r) :=
              Finset.sum_le_sum hterm_k
          _ = ((S1.filter (fun y => supDist y x = k)).card : ℝ) *
                ((D_dens / (L * (r : ℝ)) ^ 3) * (C_G * C_A * ((r : ℝ) / (k : ℝ)) ^ pPlus * criticalA r)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (26 * (k : ℝ) ^ 2) *
                ((D_dens / (L * (r : ℝ)) ^ 3) * (C_G * C_A * ((r : ℝ) / (k : ℝ)) ^ pPlus * criticalA r)) :=
              mul_le_mul_of_nonneg_right
                ((Nat.cast_le.mpr (Finset.card_le_card hsub_k)).trans (card_shell_supDist_le x hk1))
                (by positivity)
          _ = (D_dens / (L * (r : ℝ)) ^ 3) * (26 * C_G * C_A * criticalA r) *
                ((r : ℝ) ^ pPlus * (k : ℝ) ^ (2 - pPlus)) := by
              rw [Real.div_rpow hr_pos.le hk_pos.le, div_eq_mul_inv ((r : ℝ) ^ pPlus),
                ← Real.rpow_neg hk_pos.le]
              have hk2 : (k : ℝ) ^ (2 : ℕ) * (k : ℝ) ^ (-pPlus) = (k : ℝ) ^ (2 - pPlus) := by
                rw [← Real.rpow_natCast, ← Real.rpow_add hk_pos]
                congr 1
              calc (26 * (k : ℝ) ^ 2) * ((D_dens / (L * (r : ℝ)) ^ 3) *
                      (C_G * C_A * ((r : ℝ) ^ pPlus * (k : ℝ) ^ (-pPlus)) * criticalA r))
                  = (D_dens / (L * (r : ℝ)) ^ 3) * (26 * C_G * C_A * criticalA r) *
                      ((r : ℝ) ^ pPlus * ((k : ℝ) ^ (2 : ℕ) * (k : ℝ) ^ (-pPlus))) := by ring
                _ = _ := by rw [hk2]
          _ ≤ (D_dens / (L * (r : ℝ)) ^ 3) * (26 * C_G * C_A * criticalA r) *
                ((r : ℝ) ^ pPlus * (r : ℝ) ^ (2 - pPlus)) := by
              refine mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow hk_pos.le (Nat.cast_le.mpr hkr.le) (by linarith))
                  (by positivity))
                (by positivity)
          _ = (D_dens / (L * (r : ℝ)) ^ 3) * (26 * C_G * C_A * (r : ℝ) ^ 2 * criticalA r) := by
              rw [← Real.rpow_add hr_pos, show pPlus + (2 - pPlus) = ((2 : ℕ) : ℝ) by push_cast; ring,
                Real.rpow_natCast]
              ring
      calc ∑ k ∈ Finset.Ico 1 r, ∑ y ∈ S1.filter (fun y => supDist y x = k), V y * truncPair β x y
          ≤ ∑ _k ∈ Finset.Ico 1 r,
              (D_dens / (L * (r : ℝ)) ^ 3) * (26 * C_G * C_A * (r : ℝ) ^ 2 * criticalA r) :=
            Finset.sum_le_sum hshell1
        _ ≤ (r : ℝ) * ((D_dens / (L * (r : ℝ)) ^ 3) * (26 * C_G * C_A * (r : ℝ) ^ 2 * criticalA r)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [Nat.card_Ico]
            exact_mod_cast Nat.sub_le r 1
        _ = (26 * C_G * C_A * D_dens) * criticalA r / L ^ 3 := by
            field_simp [hr_pos.ne', hL_pos.ne']
        _ ≤ (26 * C_G * C_A * D_dens) * criticalA r / L :=
            div_le_div_of_nonneg_left (by positivity) hL_pos hL3_ge_L
    -- Region 2 (`r ≤ supDist y x ≤ M`):
    have hS2_le : ∑ y ∈ S2, V y * truncPair β x y ≤
        (104 * C_LT * D_dens) * criticalA r / L := by
      have hmaps2 : ∀ y ∈ S2, supDist y x ∈ Finset.Icc r M := fun y hy =>
        Finset.mem_Icc.mpr (Finset.mem_filter.mp hy).2
      rw [← Finset.sum_fiberwise_of_maps_to hmaps2]
      have hshell2 : ∀ k ∈ Finset.Icc r M,
          (∑ y ∈ S2.filter (fun y => supDist y x = k), V y * truncPair β x y) ≤
          (D_dens / (L * (r : ℝ)) ^ 3) * (26 * C_LT * (r : ℝ) * (M : ℝ) * criticalA r) := by
        intro k hk
        obtain ⟨hkr, hkM⟩ := Finset.mem_Icc.mp hk
        have hk1 : 1 ≤ k := hr1.trans hkr
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hsub_k : S2.filter (fun y => supDist y x = k) ⊆
            (closedCube x k).filter (fun y => supDist y x = k) := by
          intro y hy
          have hdist : supDist y x = k := (Finset.mem_filter.mp hy).2
          exact Finset.mem_filter.mpr ⟨(mem_closedCube_iff_supDist x y k).mpr hdist.le, hdist⟩
        have hterm_k : ∀ y ∈ S2.filter (fun y => supDist y x = k),
            V y * truncPair β x y ≤
            (D_dens / (L * (r : ℝ)) ^ 3) * (C_LT * (r : ℝ) * criticalA r / (k : ℝ)) := by
          intro y hy
          have hyS : y ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
          have hdist : supDist y x = k := (Finset.mem_filter.mp hy).2
          have htr := (htrans 0 (y - x) x).2
          rw [zero_add, sub_add_cancel] at htr
          have hlt := hLTβ r (y - x) hr1 hrN (by change r ≤ supDist y x; omega)
          rw [← htr, show (supNorm (y - x) : ℝ) = (k : ℝ) from congrArg Nat.cast hdist] at hlt
          exact mul_le_mul (hV_dens y hyS) hlt (hT_nn x y) (by positivity)
        calc ∑ y ∈ S2.filter (fun y => supDist y x = k), V y * truncPair β x y
            ≤ ∑ _y ∈ S2.filter (fun y => supDist y x = k),
                (D_dens / (L * (r : ℝ)) ^ 3) * (C_LT * (r : ℝ) * criticalA r / (k : ℝ)) :=
              Finset.sum_le_sum hterm_k
          _ = ((S2.filter (fun y => supDist y x = k)).card : ℝ) *
                ((D_dens / (L * (r : ℝ)) ^ 3) * (C_LT * (r : ℝ) * criticalA r / (k : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (26 * (k : ℝ) ^ 2) *
                ((D_dens / (L * (r : ℝ)) ^ 3) * (C_LT * (r : ℝ) * criticalA r / (k : ℝ))) :=
              mul_le_mul_of_nonneg_right
                ((Nat.cast_le.mpr (Finset.card_le_card hsub_k)).trans (card_shell_supDist_le x hk1))
                (by positivity)
          _ = (D_dens / (L * (r : ℝ)) ^ 3) * (26 * C_LT * (r : ℝ) * criticalA r) * (k : ℝ) := by
              field_simp [hk_pos.ne']
          _ ≤ (D_dens / (L * (r : ℝ)) ^ 3) * (26 * C_LT * (r : ℝ) * (M : ℝ) * criticalA r) := by
              have hkM_r : (k : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hkM
              have hm := mul_le_mul_of_nonneg_left hkM_r
                (by positivity : 0 ≤ (D_dens / (L * (r : ℝ)) ^ 3) * (26 * C_LT * (r : ℝ) * criticalA r))
              linarith [show (D_dens / (L * (r : ℝ)) ^ 3) * (26 * C_LT * (r : ℝ) * criticalA r) * (M : ℝ) =
                (D_dens / (L * (r : ℝ)) ^ 3) * (26 * C_LT * (r : ℝ) * (M : ℝ) * criticalA r) by ring]
      have hcard_Icc : ((Finset.Icc r M).card : ℝ) ≤ (M : ℝ) := by
        rw [Nat.card_Icc]
        exact_mod_cast (by omega : M + 1 - r ≤ M)
      calc ∑ k ∈ Finset.Icc r M, ∑ y ∈ S2.filter (fun y => supDist y x = k), V y * truncPair β x y
          ≤ ∑ _k ∈ Finset.Icc r M,
              (D_dens / (L * (r : ℝ)) ^ 3) * (26 * C_LT * (r : ℝ) * (M : ℝ) * criticalA r) :=
            Finset.sum_le_sum hshell2
        _ ≤ (M : ℝ) * ((D_dens / (L * (r : ℝ)) ^ 3) * (26 * C_LT * (r : ℝ) * (M : ℝ) * criticalA r)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hcard_Icc (by positivity)
        _ = (26 * C_LT * D_dens * criticalA r * (r : ℝ) / (L * (r : ℝ)) ^ 3) * (M : ℝ) ^ 2 := by ring
        _ ≤ (26 * C_LT * D_dens * criticalA r * (r : ℝ) / (L * (r : ℝ)) ^ 3) * (2 * (L * (r : ℝ))) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le_2Lr 2) (by positivity)
        _ = (104 * C_LT * D_dens) * criticalA r / L := by
            field_simp [hr_pos.ne', hL_pos.ne']
            norm_num
    -- Region 3 (`M < supDist y x`):
    have hS3_le : ∑ y ∈ S3, V y * truncPair β x y ≤ C_LT * criticalA r / L := by
      have hterm3 : ∀ y ∈ S3, V y * truncPair β x y ≤ V y * (C_LT * criticalA r / L) := by
        intro y hy
        have hgt : M < supDist y x := (Finset.mem_filter.mp hy).2
        have htr := (htrans 0 (y - x) x).2
        rw [zero_add, sub_add_cancel] at htr
        have hlt := hLTβ r (y - x) hr1 hrN (by change r ≤ supDist y x; omega)
        rw [← htr] at hlt
        have hLr_le_dist : L * (r : ℝ) ≤ (supNorm (y - x) : ℝ) :=
          hLr_le_M.trans (Nat.cast_le.mpr hgt.le)
        have hT_ub : truncPair β x y ≤ C_LT * criticalA r / L := by
          refine hlt.trans ?_
          calc C_LT * (r : ℝ) * criticalA r / (supNorm (y - x) : ℝ)
              ≤ C_LT * (r : ℝ) * criticalA r / (L * (r : ℝ)) :=
                div_le_div_of_nonneg_left (by positivity) hLr_pos hLr_le_dist
            _ = C_LT * criticalA r / L := by field_simp [hr_pos.ne', hL_pos.ne']
        exact mul_le_mul_of_nonneg_left hT_ub (hV_nn y)
      calc ∑ y ∈ S3, V y * truncPair β x y
          ≤ ∑ y ∈ S3, V y * (C_LT * criticalA r / L) := Finset.sum_le_sum hterm3
        _ = (∑ y ∈ S3, V y) * (C_LT * criticalA r / L) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (C_LT * criticalA r / L) :=
            mul_le_mul_of_nonneg_right
              ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
                fun y _ _ => hV_nn y).trans_eq hV_sum)
              (by positivity)
        _ = C_LT * criticalA r / L := one_mul _
    calc ∑ y ∈ S, V y * truncPair β x y
        ≤ (D_dens * (C_A / criticalA 1)) * criticalA r / L +
          (26 * C_G * C_A * D_dens) * criticalA r / L +
          (104 * C_LT * D_dens) * criticalA r / L +
          C_LT * criticalA r / L := by
            linarith [hsplit_S, hS0_le, hS1_le, hS2_le, hS3_le]
      _ = C_D * criticalA r / L := by dsimp [C_D]; ring
  refine ⟨hone_x, ?_⟩
  -- Average `hone_x x` against `V x ≥ 0` (`∑ x ∈ S, V x = 1`)
  calc ∑ x ∈ S, ∑ y ∈ S, V x * V y * truncPair β x y
      = ∑ x ∈ S, V x * (∑ y ∈ S, V y * truncPair β x y) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
    _ ≤ ∑ x ∈ S, V x * (C_D * criticalA r / L) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hone_x x) (hV_nn x)
    _ = (∑ x ∈ S, V x) * (C_D * criticalA r / L) := (Finset.sum_mul _ _ _).symm
    _ = C_D * criticalA r / L := by rw [hV_sum, one_mul]

/-! ### 4. Appendix A.1 deductions -/

end IsingOrderedGap.AppAFull
