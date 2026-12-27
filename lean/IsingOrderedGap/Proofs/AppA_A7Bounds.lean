-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.AppA_A7Density
public import Mathlib.Probability.Martingale.Convergence
import all IsingOrderedGap.Proofs.AppA_Identities
import all IsingOrderedGap.Proofs.AppA_A7Density

/-!
# Discharge of the `L²(μ)` Conditional Bond Norm & Prior-Paper Interface for Lemma A.7

This module discharges the `L²(μ)` conditional bond expectation bound (`hu_norm`) of
Version 3 Lemma A.7 directly from `Stage1PublishedInputs` (Part Eight v2 Proposition 4.1(i)–(ii)
+ `Hot` Lemma 3.1 `bondNorm_ratio` + Lévy's upward martingale convergence `tendsto_ae_condExp`):

- `condExp_ext_l2_le_heatedBondNorm`: for any `β`, `z`, `dir`, `ρ > 0`, the `L²(μ_β^f)` norm of
  `u = μ[B_e - E_μ[B_e] | extMeasurableSpace z ρ]` is at most `heatedBondNorm (coupling β) (z, dir) ρ`.
- `a7_cond_bond_norm_of_prop41`: derives `√(∫ τ, u τ ^ 2 ∂μ) ≤ C_u * bondNorm (r : ℝ)` for
  `4 ≤ r`, `(r : ℝ) ≤ cstar * N(β, δ)` directly from `h : Stage1PublishedInputs Δ E δ`.
- `ballSites_eq_of_le`: `ballSites z (C₂ * r) ((r : ℝ) / 8) = ballSites z r ((r : ℝ) / 8)` for
  `1 ≤ C₂`, removing The paper's exterior radius parameter `C₂` from the homogeneous-lattice OPE.
- Prior-paper homogeneous-lattice interfaces (without the extra parameters `F`, `C₂`):
  1. `HotHeatedLatticeOPE` (`Hot` Lemma 3.1(3) lifted to heated couplings by Part Eight Prop. 4.1 steps 1–2);
  2. `PartEightHeatedBondSpinCov` (Part Eight Prop. 4.1 steps 1 & 4 spin-average covariance lower bound & Wick `L²` bound).
-/

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators ENNReal

namespace IsingOrderedGap.AppAFull

/-! ### 1. Prior-Paper Homogeneous-Lattice Inputs for Lemma A.7 -/

/-- **Large-scale form of `Hot` Lemma 3.1(3) lifted to heated couplings by Part Eight v2 Prop. 4.1 steps 1–2:**
On the homogeneous lattice at coupling `β > β_c` (`r ≤ cstar * N(β, δ)`), for sufficiently large `s` and
`r / s` (a common threshold `L` suffices), there exist smooth disjoint scale-`s` ball weights `(π₁, π₂)` inside the `s`-ball
about `z` and `b ≍ A_s / d_s`, `c_star` such that the centered conditional expectation of
`Y - b B_e` outside the Euclidean ball of radius `r / 8` about `z` is uniformly bounded by
`C_ope * b * d_r * (s / r)^ω`. -/
def HotHeatedLatticeOPE (δ : ℝ) : Prop :=
  ∃ cstar ω C_ope c_b C_b L : ℝ,
    8 ≤ L ∧ 0 < cstar ∧ 0 < ω ∧ 0 < C_ope ∧ 0 < c_b ∧ 0 < C_b ∧
    ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      let N := firstExcessScale β δ
      ∀ (z : Site) (dir : Fin 3) (s r : ℕ),
        ⌊L⌋₊ ≤ s → L * (s : ℝ) ≤ (r : ℝ) → (r : ℝ) ≤ cstar * (N : ℝ) →
        ∃ (S_π₁ S_π₂ : Finset Site) (π₁ π₂ : Site → ℝ) (b c_star : ℝ),
          Disjoint S_π₁ S_π₂ ∧
          S_π₁ ⊆ closedCube z s ∧ S_π₂ ⊆ closedCube z s ∧
          (∀ x ∈ S_π₁, ‖scaled 1 (x - z)‖ ≤ (s : ℝ)) ∧
          (∀ x ∈ S_π₂, ‖scaled 1 (x - z)‖ ≤ (s : ℝ)) ∧
          (∀ x, 0 ≤ π₁ x ∧ 0 ≤ π₂ x) ∧
          (∀ x, x ∉ S_π₁ → π₁ x = 0) ∧ (∀ x, x ∉ S_π₂ → π₂ x = 0) ∧
          (∑ x ∈ S_π₁, π₁ x = 1) ∧ (∑ x ∈ S_π₂, π₂ x = 1) ∧
          (∀ x, π₁ x ≤ C_ope / (s : ℝ) ^ 3 ∧ π₂ x ≤ C_ope / (s : ℝ) ^ 3) ∧
          c_b * (criticalA s / bondNorm (s : ℝ)) ≤ b ∧
          b ≤ C_b * (criticalA s / bondNorm (s : ℝ)) ∧
          (let U := AppA1Local261GProof.ballSites z r ((r : ℝ) / 8)
           let Y : (Site → Bool) → ℝ := fun τ =>
             weightedSpin S_π₁ π₁ τ * weightedSpin S_π₂ π₂ τ
           ∀ τ : Site → Bool,
             |boxExpect β U (boundaryField β U (fun y => spin (τ y)))
               (fun σ => Y σ - b * edgeSpin (z, dir) σ) - c_star| ≤
               C_ope * b * bondNorm (r : ℝ) * ((s : ℝ) / (r : ℝ)) ^ ω)

/-- **Part Eight v2 Proposition 4.1 steps 1 & 4 (`limit3:heated`):**
On the homogeneous lattice free state `μ = couplingState (coupling β)` (`r₀ ≤ r ≤ cstar * N(β, δ)`),
there exist smooth disjoint scale-`r` ball averages `(ν₁, ν₂)` at distance `[r, 2r]` from `z`
with density `≤ C_X / r^3`, Wick `L²(μ)` bound `‖X_{ν₁} X_{ν₂}‖₂ ≤ C_X A_r`, and bond-spin
covariance lower bound `Cov_μ(B_e, X_{ν₁} X_{ν₂}) ≥ c₄ d_r A_r`. -/
def PartEightHeatedBondSpinCov (δ : ℝ) : Prop :=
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
          √(∫ τ, (weightedSpin S₁ ν₁ τ * weightedSpin S₂ ν₂ τ) ^ 2 ∂μ) ≤ C_X * criticalA r ∧
          c₄ * bondNorm (r : ℝ) * criticalA r ≤
            ProbabilityTheory.covariance (edgeSpin (z, dir))
              (fun σ => weightedSpin S₁ ν₁ σ * weightedSpin S₂ ν₂ σ) μ

/-! ### 2. `ballSites` Independence of Outer Cube Radius `C₂ * r` -/

theorem ballSites_eq_of_le (z : Site) (r C₂ : ℕ) (hC₂ : 1 ≤ C₂) :
    AppA1Local261GProof.ballSites z (C₂ * r) ((r : ℝ) / 8) =
    AppA1Local261GProof.ballSites z r ((r : ℝ) / 8) := by
  ext x
  simp only [AppA1Local261GProof.ballSites, Finset.mem_filter]
  constructor
  · rintro ⟨_, hnorm⟩
    refine ⟨?_, hnorm⟩
    have hsup_real : (supDist x z : ℝ) ≤ (r : ℝ) := by
      have h1 : (supDist x z : ℝ) ≤ ‖scaled 1 (x - z)‖ :=
        AppA1Local261GProof.supDist_le_norm_scaled_one x z
      have h2 : (r : ℝ) / 8 ≤ (r : ℝ) := by
        have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        linarith
      exact h1.trans (hnorm.trans h2)
    have hsup : supDist x z ≤ r := by exact_mod_cast hsup_real
    exact (mem_closedCube_iff_supDist z x r).mpr hsup
  · rintro ⟨hx, hnorm⟩
    have hr_le : r ≤ C₂ * r := Nat.le_mul_of_pos_left r (by omega)
    exact ⟨AppA1Local261GProof.closedCube_mono z hr_le hx, hnorm⟩

/-! ### 3. Local Proof of `‖μ[B_bar | extMeasurableSpace z ρ]‖₂ ≤ heatedBondNorm` via Lévy Upward -/

private lemma cube_mono_a7 {m n : ℕ} (hmn : m ≤ n) : cube m ⊆ cube n := by
  intro x hx
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
  intro i
  have hi := hx i
  have hcast : (m : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hmn
  exact ⟨by linarith, by linarith⟩

private lemma mem_cube_supNorm_a7 (x : Site) : x ∈ cube (supNorm x) := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have hi : (x i).natAbs ≤ supNorm x :=
    Finset.le_sup (f := fun j : Fin 3 => (x j).natAbs) (Finset.mem_univ i)
  have habs : |x i| ≤ (supNorm x : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr hi
  exact abs_le.mp habs

set_option warn.classDefReducibility false in
/-- Increasing filtration of finite-box exterior σ-algebras approximating `extMeasurableSpace z ρ`. -/
private noncomputable def extFiltration (z : Site) (ρ : ℝ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Site → Bool)) where
  seq n :=
    ⨆ (x : Site) (_ : x ∈ cube n ∧ ρ < ‖scaled 1 (x - z)‖),
      MeasurableSpace.comap (fun σ : Site → Bool => σ x) inferInstance
  mono' m n hmn := by
    refine iSup₂_le fun x ⟨hxm, hρ⟩ => ?_
    exact le_iSup₂_of_le x ⟨cube_mono_a7 hmn hxm, hρ⟩ le_rfl
  le' n := by
    refine iSup₂_le fun x _ => ?_
    exact le_iSup (fun y : Site => MeasurableSpace.comap (fun σ : Site → Bool => σ y) inferInstance) x

set_option warn.classDefReducibility false in
private lemma iSup_extFiltration (z : Site) (ρ : ℝ) :
    (⨆ n : ℕ, extFiltration z ρ n) = AppA1Local261GProof.extMeasurableSpace z ρ := by
  apply le_antisymm
  · refine iSup_le fun n => iSup₂_le fun x ⟨_, hρ⟩ => ?_
    exact le_iSup₂_of_le x hρ le_rfl
  · refine iSup₂_le fun x hρ => ?_
    refine le_iSup_of_le (supNorm x) ?_
    exact le_iSup₂_of_le x ⟨mem_cube_supNorm_a7 x, hρ⟩ le_rfl

set_option warn.classDefReducibility false in
/-- σ-algebra of sets of configurations saturated under agreement on a site subset `S`. -/
private def saturatedMeasurableSpace (S : Set Site) : MeasurableSpace (Site → Bool) where
  MeasurableSet' E := ∀ σ τ : Site → Bool, (∀ x ∈ S, σ x = τ x) → σ ∈ E → τ ∈ E
  measurableSet_empty := fun _ _ _ h => h
  measurableSet_compl E hE σ τ heq hnot hτ :=
    hnot (hE τ σ (fun x hx => (heq x hx).symm) hτ)
  measurableSet_iUnion f hf σ τ heq hmem := by
    rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, hf i σ τ heq hi⟩

set_option warn.classDefReducibility false in
private lemma extFiltration_le_saturated (z : Site) (ρ : ℝ) (n : ℕ) :
    extFiltration z ρ n ≤ saturatedMeasurableSpace {x : Site | x ∈ cube n ∧ ρ < ‖scaled 1 (x - z)‖} := by
  refine iSup₂_le fun x hx => ?_
  intro E hE
  rcases hE with ⟨B, _, rfl⟩
  intro σ τ heq hσ
  change τ x ∈ B
  rw [← heq x hx]
  exact hσ

set_option warn.classDefReducibility false in
private lemma dependsOn_of_measurable_extFiltration {z : Site} {ρ : ℝ} {n : ℕ}
    {f : (Site → Bool) → ℝ} (hf : Measurable[extFiltration z ρ n] f) :
    IsLocal f ∧ DependsOn f {y : Site | ρ < ‖scaled 1 (y - z)‖} := by
  have hsat : ∀ σ τ : Site → Bool,
      (∀ x : Site, x ∈ cube n → ρ < ‖scaled 1 (x - z)‖ → σ x = τ x) → f σ = f τ := by
    intro σ τ heq
    have hmeas_pre : MeasurableSet[extFiltration z ρ n] (f ⁻¹' {f σ}) :=
      hf (measurableSet_singleton (f σ))
    have hmem : τ ∈ f ⁻¹' {f σ} :=
      extFiltration_le_saturated z ρ n _ hmeas_pre σ τ (fun x hx => heq x hx.1 hx.2) rfl
    exact hmem.symm
  refine ⟨⟨n, fun {σ τ} heq => hsat σ τ (fun x hxn _ => heq x hxn)⟩,
    fun {σ τ} heq => hsat σ τ (fun x _ hρ => heq x hρ)⟩

private lemma edgeSpin_measurable_a7 (e : Site × Fin 3) : Measurable (edgeSpin e) := by
  let y : Site := e.1 + Pi.single e.2 1
  exact ((measurable_of_finite spin).comp (measurable_pi_apply e.1)).mul
    ((measurable_of_finite spin).comp (measurable_pi_apply y))

private lemma abs_edgeSpin_le_one_a7 (e : Site × Fin 3) (σ : Site → Bool) :
    |edgeSpin e σ| ≤ 1 := by
  unfold edgeSpin spin
  cases σ e.1 <;> cases σ (e.1 + Pi.single e.2 1) <;> norm_num

private lemma bddAbove_heatedBondNorm_set (J : Site → Site → ℝ) (e : Site × Fin 3) (ρ : ℝ) :
    BddAbove {u : ℝ | ∃ F : (Site → Bool) → ℝ, IsLocal F ∧
      DependsOn F {y : Site | ρ < ‖scaled 1 (y - e.1)‖} ∧
      couplingMean J (fun σ => F σ ^ 2) ≤ 1 ∧
      u = ProbabilityTheory.covariance (edgeSpin e) F (couplingState J : Measure (Site → Bool))} := by
  refine ⟨2, ?_⟩
  rintro u ⟨F, hFloc, _, hF2, rfl⟩
  set μ : Measure (Site → Bool) := (couplingState J : Measure (Site → Bool))
  have hF_meas : Measurable F := by
    rcases hFloc with ⟨m, hm⟩
    let proj : (Site → Bool) → (cube m → Bool) := fun σ x => σ x.1
    let g : (cube m → Bool) → ℝ := fun τ => F (extend (cube m) τ)
    have hFeq : F = g ∘ proj := by
      funext σ
      exact hm fun x hx => by
        have hx' : x ∈ cube m := Finset.mem_coe.mp hx
        simp [extend, proj, hx']
    rw [hFeq]
    have hproj_meas : Measurable proj :=
      measurable_pi_iff.mpr fun x : cube m => measurable_pi_apply x.1
    exact (measurable_of_finite g).comp hproj_meas
  have hF_bdd : ∃ M : ℝ, ∀ σ, |F σ| ≤ M := by
    rcases hFloc with ⟨m, hm⟩
    let S : Finset ℝ := Finset.univ.image fun τ : cube m → Bool => |F (extend (cube m) τ)|
    have hne : S.Nonempty := Finset.univ_nonempty.image _
    refine ⟨S.max' hne, fun σ => ?_⟩
    have hEq : F σ = F (extend (cube m) fun x => σ x.1) :=
      hm fun x hx => by
        have hx' : x ∈ cube m := Finset.mem_coe.mp hx
        simp [extend, hx']
    rw [hEq]
    exact Finset.le_max' S _ (Finset.mem_image.mpr ⟨fun x => σ x.1, Finset.mem_univ _, rfl⟩)
  rcases hF_bdd with ⟨M, hM⟩
  have hB_meas : Measurable (edgeSpin e) := edgeSpin_measurable_a7 e
  have hB_memLp : MemLp (edgeSpin e) 2 μ :=
    MemLp.of_bound hB_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun σ => by simpa [Real.norm_eq_abs] using abs_edgeSpin_le_one_a7 e σ)
  have hF_memLp : MemLp F 2 μ :=
    MemLp.of_bound hF_meas.aestronglyMeasurable M
      (Eventually.of_forall fun σ => by simpa [Real.norm_eq_abs] using hM σ)
  set B_bar : (Site → Bool) → ℝ := fun σ => edgeSpin e σ - ∫ τ, edgeSpin e τ ∂μ
  have hBmean_le : |∫ τ, edgeSpin e τ ∂μ| ≤ 1 := by
    calc |∫ τ, edgeSpin e τ ∂μ|
        ≤ ∫ τ, |edgeSpin e τ| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _τ, (1 : ℝ) ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            (integrable_const 1) (Eventually.of_forall fun τ => abs_edgeSpin_le_one_a7 e τ)
      _ = 1 := by simp
  have hBbar_bdd : ∀ σ, |B_bar σ| ≤ 2 := fun σ => by
    calc |edgeSpin e σ - ∫ τ, edgeSpin e τ ∂μ|
        ≤ |edgeSpin e σ| + |∫ τ, edgeSpin e τ ∂μ| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (abs_edgeSpin_le_one_a7 e σ) hBmean_le
      _ = 2 := by norm_num
  have hBbar_memLp : MemLp B_bar 2 μ :=
    MemLp.of_bound (hB_meas.sub measurable_const).aestronglyMeasurable 2
      (Eventually.of_forall fun σ => by simpa [Real.norm_eq_abs] using hBbar_bdd σ)
  have hcov_eq : ProbabilityTheory.covariance (edgeSpin e) F μ = ∫ σ, B_bar σ * F σ ∂μ := by
    rw [ProbabilityTheory.covariance_eq_sub hB_memLp hF_memLp]
    simp only [Pi.mul_apply]
    have hprod_int : Integrable (fun σ => edgeSpin e σ * F σ) μ := hB_memLp.integrable_mul hF_memLp
    have hF_int : Integrable F μ := hF_memLp.integrable one_le_two
    have h1 : (fun σ => B_bar σ * F σ) = fun σ => edgeSpin e σ * F σ - (∫ τ, edgeSpin e τ ∂μ) * F σ := by
      funext σ; dsimp [B_bar]; ring
    rw [h1, integral_sub hprod_int (hF_int.const_mul _), integral_const_mul]
  rw [hcov_eq]
  have hcs := AppA1Local261GProof.memLp_two_integral_abs_mul_le hBbar_memLp hF_memLp
  have hBbar_sq : √(∫ σ, B_bar σ ^ 2 ∂μ) ≤ 2 := by
    have hle4 : ∫ σ, B_bar σ ^ 2 ∂μ ≤ 4 := by
      calc ∫ σ, B_bar σ ^ 2 ∂μ
          ≤ ∫ _σ, (4 : ℝ) ∂μ :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
              (integrable_const 4)
              (Eventually.of_forall fun σ => by
                have h := hBbar_bdd σ
                nlinarith [abs_le.mp h])
        _ = 4 := by simp
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    calc √(∫ σ, B_bar σ ^ 2 ∂μ) ≤ √4 := Real.sqrt_le_sqrt hle4
      _ = 2 := by rw [h4, Real.sqrt_sq (by norm_num)]
  have hF_sq : √(∫ σ, F σ ^ 2 ∂μ) ≤ 1 := by
    calc √(∫ σ, F σ ^ 2 ∂μ) ≤ √1 := Real.sqrt_le_sqrt hF2
      _ = 1 := by simp
  calc ∫ σ, B_bar σ * F σ ∂μ
      ≤ ∫ σ, |B_bar σ * F σ| ∂μ :=
        integral_mono hcs.1 hcs.1.abs fun σ => le_abs_self _
    _ ≤ √(∫ σ, B_bar σ ^ 2 ∂μ) * √(∫ σ, F σ ^ 2 ∂μ) := hcs.2
    _ ≤ 2 * 1 := mul_le_mul hBbar_sq hF_sq (Real.sqrt_nonneg _) (by norm_num)
    _ = 2 := by ring

set_option warn.classDefReducibility false in
/-- **Local Discharge of `‖μ[B_bar | extMeasurableSpace z ρ]‖₂ ≤ heatedBondNorm`:**
Uses Lévy's upward martingale convergence (`MeasureTheory.tendsto_ae_condExp`) along the finite-box
exterior filtration `extFiltration z ρ` to approximate `u` in `L²(μ)` by local exterior observables. -/
theorem condExp_ext_l2_le_heatedBondNorm (β : ℝ) (z : Site) (dir : Fin 3) (ρ : ℝ) :
    let μ : Measure (Site → Bool) := (couplingState (coupling β) : Measure (Site → Bool))
    let B_bar : (Site → Bool) → ℝ :=
      fun τ => edgeSpin (z, dir) τ - ∫ τ', edgeSpin (z, dir) τ' ∂μ
    let u : (Site → Bool) → ℝ := μ[B_bar | AppA1Local261GProof.extMeasurableSpace z ρ]
    √(∫ τ, u τ ^ 2 ∂μ) ≤ heatedBondNorm (coupling β) (z, dir) ρ := by
  intro μ B_bar u
  let ℱ := extFiltration z ρ
  have hB_meas : Measurable (edgeSpin (z, dir)) := edgeSpin_measurable_a7 (z, dir)
  have hBmean_le : |∫ τ, edgeSpin (z, dir) τ ∂μ| ≤ 1 := by
    calc |∫ τ, edgeSpin (z, dir) τ ∂μ|
        ≤ ∫ τ, |edgeSpin (z, dir) τ| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _τ, (1 : ℝ) ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            (integrable_const 1) (Eventually.of_forall fun τ => abs_edgeSpin_le_one_a7 (z, dir) τ)
      _ = 1 := by simp
  have hBbar_bdd : ∀ σ, |B_bar σ| ≤ 2 := fun σ => by
    calc |edgeSpin (z, dir) σ - ∫ τ, edgeSpin (z, dir) τ ∂μ|
        ≤ |edgeSpin (z, dir) σ| + |∫ τ, edgeSpin (z, dir) τ ∂μ| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (abs_edgeSpin_le_one_a7 (z, dir) σ) hBmean_le
      _ = 2 := by norm_num
  have hBbar_int : Integrable B_bar μ :=
    Integrable.of_bound (hB_meas.sub measurable_const).aestronglyMeasurable 2
      (Eventually.of_forall fun σ => by simpa [Real.norm_eq_abs] using hBbar_bdd σ)
  have hB_memLp : MemLp (edgeSpin (z, dir)) 2 μ :=
    MemLp.of_bound hB_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun σ => by simpa [Real.norm_eq_abs] using abs_edgeSpin_le_one_a7 (z, dir) σ)
  -- Step 1: Each finite-box conditional expectation `u_n := μ[B_bar | ℱ n]` has `‖u_n‖₂ ≤ heatedBondNorm`.
  have hstep : ∀ n : ℕ,
      √(∫ τ, (μ[B_bar | ℱ n]) τ ^ 2 ∂μ) ≤ heatedBondNorm (coupling β) (z, dir) ρ := by
    intro n
    set u_n : (Site → Bool) → ℝ := μ[B_bar | ℱ n]
    have hu_sm : StronglyMeasurable[ℱ n] u_n := stronglyMeasurable_condExp
    have hu_meas_n : Measurable[ℱ n] u_n := hu_sm.measurable
    have hu_meas : Measurable u_n := hu_meas_n.mono (ℱ.le n) le_rfl
    have hu_loc_dep := dependsOn_of_measurable_extFiltration hu_meas_n
    have hu_ae_bdd : ∀ᵐ σ ∂μ, ‖u_n σ‖ ≤ 2 := by
      filter_upwards [ae_bdd_abs_condExp_of_ae_bdd_abs (m := ℱ n) (μ := μ) (R := (2 : ℝ))
        (Eventually.of_forall hBbar_bdd)] with σ hσ
      simpa [Real.norm_eq_abs] using hσ
    have hu_memLp : MemLp u_n 2 μ :=
      MemLp.of_bound hu_meas.aestronglyMeasurable 2 hu_ae_bdd
    have hu_sq_nn : 0 ≤ ∫ τ, u_n τ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hbdd_set := bddAbove_heatedBondNorm_set (coupling β) (z, dir) ρ
    by_cases hzero : ∫ τ, u_n τ ^ 2 ∂μ = 0
    · rw [hzero, Real.sqrt_zero]
      refine le_csSup hbdd_set ⟨fun _ => 0, ⟨0, fun _ _ _ => rfl⟩, fun _ _ _ => rfl, ?_, ?_⟩
      · simp [couplingMean]
      · simp [ProbabilityTheory.covariance]
    · have hpos : 0 < ∫ τ, u_n τ ^ 2 ∂μ := lt_of_le_of_ne hu_sq_nn (Ne.symm hzero)
      set s_n : ℝ := √(∫ τ, u_n τ ^ 2 ∂μ)
      have hs_pos : 0 < s_n := Real.sqrt_pos.mpr hpos
      set F_n : (Site → Bool) → ℝ := fun τ => u_n τ / s_n
      have hFn_loc : IsLocal F_n := by
        rcases hu_loc_dep.1 with ⟨m, hm⟩
        exact ⟨m, fun _ _ heq => by dsimp [F_n]; rw [hm heq]⟩
      have hFn_dep : DependsOn F_n {y : Site | ρ < ‖scaled 1 (y - z)‖} :=
        fun _ _ heq => by dsimp [F_n]; rw [hu_loc_dep.2 heq]
      have hFn_sq : couplingMean (coupling β) (fun τ => F_n τ ^ 2) ≤ 1 := by
        change ∫ τ, (u_n τ / s_n) ^ 2 ∂μ ≤ 1
        have hEq : (fun τ => (u_n τ / s_n) ^ 2) = fun τ => (s_n ^ 2)⁻¹ * u_n τ ^ 2 := by
          funext τ; field_simp
        rw [hEq, integral_const_mul, Real.sq_sqrt hu_sq_nn]
        rw [inv_mul_cancel₀ hpos.ne']
      -- Compute `Cov(B_e, F_n) = (∫ B_bar * u_n ∂μ) / s_n = (∫ u_n² ∂μ) / s_n = s_n`.
      have hFn_memLp : MemLp F_n 2 μ := by
        have hEq : F_n = fun τ => s_n⁻¹ * u_n τ := by funext τ; dsimp [F_n]; ring
        rw [hEq]
        exact hu_memLp.const_mul s_n⁻¹
      have hBbar_u_eq : ∫ τ, u_n τ * B_bar τ ∂μ = ∫ τ, u_n τ ^ 2 ∂μ := by
        have hcond_mul : μ[fun τ => u_n τ * B_bar τ | ℱ n] =ᵐ[μ] fun τ => u_n τ * u_n τ := by
          have hBbar_memLp : MemLp B_bar 2 μ :=
            MemLp.of_bound (hB_meas.sub measurable_const).aestronglyMeasurable 2
              (Eventually.of_forall fun σ => by simpa [Real.norm_eq_abs] using hBbar_bdd σ)
          have hint_prod : Integrable (fun τ => u_n τ * B_bar τ) μ :=
            hu_memLp.integrable_mul hBbar_memLp
          exact condExp_mul_of_stronglyMeasurable_left hu_sm hint_prod hBbar_int
        have h1 : ∫ τ, u_n τ * B_bar τ ∂μ = ∫ τ, (μ[fun τ => u_n τ * B_bar τ | ℱ n]) τ ∂μ :=
          (integral_condExp (ℱ.le n)).symm
        rw [h1, integral_congr_ae hcond_mul]
        congr 1; funext τ; ring
      have hcov_Fn : ProbabilityTheory.covariance (edgeSpin (z, dir)) F_n μ = s_n := by
        rw [ProbabilityTheory.covariance_eq_sub hB_memLp hFn_memLp]
        simp only [Pi.mul_apply]
        have hprod_int : Integrable (fun σ => edgeSpin (z, dir) σ * F_n σ) μ :=
          hB_memLp.integrable_mul hFn_memLp
        have hFn_int : Integrable F_n μ := hFn_memLp.integrable one_le_two
        have hrew : (∫ σ, edgeSpin (z, dir) σ * F_n σ ∂μ) -
            (∫ σ, edgeSpin (z, dir) σ ∂μ) * (∫ σ, F_n σ ∂μ) =
            ∫ σ, B_bar σ * F_n σ ∂μ := by
          have h1 : (fun σ => B_bar σ * F_n σ) =
              fun σ => edgeSpin (z, dir) σ * F_n σ - (∫ τ, edgeSpin (z, dir) τ ∂μ) * F_n σ := by
            funext σ; dsimp [B_bar]; ring
          rw [h1, integral_sub hprod_int (hFn_int.const_mul _), integral_const_mul]
        rw [hrew]
        have hdiv : (fun σ => B_bar σ * F_n σ) = fun σ => s_n⁻¹ * (u_n σ * B_bar σ) := by
          funext σ; dsimp [F_n]; ring
        rw [hdiv, integral_const_mul, hBbar_u_eq]
        have hsq : ∫ τ, u_n τ ^ 2 ∂μ = s_n ^ 2 := (Real.sq_sqrt hu_sq_nn).symm
        rw [hsq, sq]
        field_simp [hs_pos.ne']
      exact le_csSup hbdd_set ⟨F_n, hFn_loc, hFn_dep, hFn_sq, hcov_Fn.symm⟩
  -- Step 2: Pass to `n → ∞` using Lévy's upward theorem (`tendsto_ae_condExp`) + DCT.
  have hle_iSup : ∀ᵐ τ ∂μ, Tendsto (fun n => (μ[B_bar | ℱ n]) τ) atTop (𝓝 ((μ[B_bar | ⨆ n, ℱ n]) τ)) :=
    tendsto_ae_condExp B_bar
  have hsup_eq : (⨆ n, ℱ n) = AppA1Local261GProof.extMeasurableSpace z ρ := iSup_extFiltration z ρ
  have hlim_sq : Tendsto (fun n => ∫ τ, (μ[B_bar | ℱ n]) τ ^ 2 ∂μ) atTop (𝓝 (∫ τ, u τ ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (4 : ℝ))
      (fun n => ((stronglyMeasurable_condExp.mono (ℱ.le n)).aestronglyMeasurable).pow 2)
      (integrable_const 4)
      (fun n => by
        filter_upwards [ae_bdd_abs_condExp_of_ae_bdd_abs (m := ℱ n) (μ := μ) (R := (2 : ℝ))
          (Eventually.of_forall hBbar_bdd)] with τ hτ
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [abs_le.mp hτ])
      (by
        filter_upwards [hle_iSup] with τ hτ
        rw [hsup_eq] at hτ
        exact hτ.pow 2)
  have hlim_sqrt : Tendsto (fun n => √(∫ τ, (μ[B_bar | ℱ n]) τ ^ 2 ∂μ)) atTop
      (𝓝 (√(∫ τ, u τ ^ 2 ∂μ))) :=
    (Real.continuous_sqrt.tendsto _).comp hlim_sq
  exact le_of_tendsto hlim_sqrt (Eventually.of_forall hstep)

/-! ### 4. Discharge of `hu_norm` Directly from `Stage1PublishedInputs` -/

/-- **Discharge of the `L²(μ)` Conditional Bond Expectation Bound in Lemma A.7 (`join:bond`):**
Proves `√(∫ τ, μ[B_e - E_μ B_e | extMeasurableSpace z (r/4)] τ ^ 2 ∂μ) ≤ C_u * bondNorm r`
directly from `Stage1PublishedInputs` (Part Eight v2 Proposition 4.1(i)–(ii) + `Hot` Lemma 3.1
`bondNorm_ratio` + `condExp_ext_l2_le_heatedBondNorm`). -/
theorem a7_cond_bond_norm_of_prop41 {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ) :
    ∃ cstar C_u : ℝ, 0 < cstar ∧ 0 < C_u ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        let N := firstExcessScale β δ
        let μ : Measure (Site → Bool) := (couplingState (coupling β) : Measure (Site → Bool))
        ∀ (z : Site) (dir : Fin 3) (r : ℕ),
          4 ≤ r → (r : ℝ) ≤ cstar * (N : ℝ) →
          let B_bar : (Site → Bool) → ℝ :=
            fun τ => edgeSpin (z, dir) τ - ∫ τ', edgeSpin (z, dir) τ' ∂μ
          let u : (Site → Bool) → ℝ :=
            μ[B_bar | AppA1Local261GProof.extMeasurableSpace z ((r : ℝ) / 4)]
          √(∫ τ, u τ ^ 2 ∂μ) ≤ C_u * bondNorm (r : ℝ) := by
  obtain ⟨_, C_W, _, hCW_pos, hev_p1⟩ := h.p261G_prop41.part_i
  obtain ⟨c₃, C', hc₃_pos, hC'_pos, hev_p2⟩ := h.p261G_prop41.part_ii C_W hCW_pos
  obtain ⟨c_rat, _, hc_rat_pos, _, hrat⟩ := h.critical.bondNorm_ratio (1 / 4) (by norm_num)
  have hev_N : ∀ᶠ β in 𝓝[>] criticalCoupling, 1 ≤ firstExcessScale β δ := by
    have hgt := h.upstream.firstExcess_atTop.eventually (Filter.eventually_ge_atTop (1 : ℝ))
    filter_upwards [hgt] with β hβ
    exact_mod_cast hβ
  let cstar : ℝ := 4 * c₃
  let C_u : ℝ := C' / (c_rat * (4 : ℝ) ^ (-E - (1 / 4 : ℝ)))
  have hpow_pos : 0 < (4 : ℝ) ^ (-E - (1 / 4 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hCu_pos : 0 < C_u := div_pos hC'_pos (mul_pos hc_rat_pos hpow_pos)
  refine ⟨cstar, C_u, by dsimp [cstar]; positivity, hCu_pos, ?_⟩
  filter_upwards [hev_p1, hev_p2, hev_N, eventually_nhdsWithin_of_forall fun _ hβ => hβ] with
    β hp1 hp2 hN1 hβ_gt
  intro N μ z dir r hr4 hr_N B_bar u
  have hheated : IsHeated β (coupling β) := by
    refine ⟨fun x y => ?_, fun x y hna => ?_, fun x y ha => ?_⟩
    · have hiff : Adjacent x y ↔ Adjacent y x := by
        unfold Adjacent
        constructor <;> intro h <;> exact Eq.trans (Finset.sum_congr rfl fun c _ => abs_sub_comm _ _) h
      simp only [coupling, hiff]
    · simp only [coupling, ite_eq_right_iff]; intro ha; exact absurd ha hna
    · simp only [coupling, if_pos ha]
      exact ⟨hβ_gt.le, le_rfl⟩
  have h_p2_N := (hp2 (coupling β) hheated).2 N hN1 hp1.2.1
  have hr4_ge1 : (1 : ℝ) ≤ (r : ℝ) / 4 := by
    have : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
    linarith
  have hr4_le : (r : ℝ) / 4 ≤ c₃ * (N : ℝ) := by
    dsimp [cstar] at hr_N
    linarith
  have hD_le : heatedBondNorm (coupling β) (z, dir) ((r : ℝ) / 4) ≤ C' * bondNorm ((r : ℝ) / 4) :=
    (h_p2_N.1 (z, dir) ((r : ℝ) / 4) hr4_ge1 hr4_le).2
  have hrat_r := (hrat ((r : ℝ) / 4) (r : ℝ) hr4_ge1 (by linarith)).1
  have hdiv4 : (r : ℝ) / ((r : ℝ) / 4) = 4 := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    field_simp [hr_pos.ne']
  rw [hdiv4] at hrat_r
  have hd_r4_pos : 0 < bondNorm ((r : ℝ) / 4) := h.critical.bondNorm_pos _ hr4_ge1
  have h_dr4_le : bondNorm ((r : ℝ) / 4) ≤
      (c_rat * (4 : ℝ) ^ (-E - (1 / 4 : ℝ)))⁻¹ * bondNorm (r : ℝ) := by
    have hmul : c_rat * (4 : ℝ) ^ (-E - (1 / 4 : ℝ)) * bondNorm ((r : ℝ) / 4) ≤ bondNorm (r : ℝ) :=
      (le_div_iff₀ hd_r4_pos).mp hrat_r
    have hden_pos : 0 < c_rat * (4 : ℝ) ^ (-E - (1 / 4 : ℝ)) := mul_pos hc_rat_pos hpow_pos
    calc bondNorm ((r : ℝ) / 4)
        = (c_rat * (4 : ℝ) ^ (-E - (1 / 4 : ℝ)))⁻¹ *
            (c_rat * (4 : ℝ) ^ (-E - (1 / 4 : ℝ)) * bondNorm ((r : ℝ) / 4)) := by
            field_simp [hden_pos.ne']
      _ ≤ (c_rat * (4 : ℝ) ^ (-E - (1 / 4 : ℝ)))⁻¹ * bondNorm (r : ℝ) :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hden_pos.le)
  calc √(∫ τ, u τ ^ 2 ∂μ)
      ≤ heatedBondNorm (coupling β) (z, dir) ((r : ℝ) / 4) :=
        condExp_ext_l2_le_heatedBondNorm β z dir ((r : ℝ) / 4)
    _ ≤ C' * bondNorm ((r : ℝ) / 4) := hD_le
    _ ≤ C' * ((c_rat * (4 : ℝ) ^ (-E - (1 / 4 : ℝ)))⁻¹ * bondNorm (r : ℝ)) :=
        mul_le_mul_of_nonneg_left h_dr4_le hC'_pos.le
    _ = C_u * bondNorm (r : ℝ) := by dsimp [C_u]; ring

end IsingOrderedGap.AppAFull
