-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.Basic

/-!
# Core definitions for the ordered 3D Ising magnet in the scaling limit (version 3)

This file defines the lattice, finite-volume Gibbs measures, smeared fields,
reflection positivity, time evolution and the conclusions of Theorems 1.1 and 1.2.

Conventions of Lean: `limUnder` takes an arbitrary value when a limit does not exist;
a non-convergent `tsum` or non-integrable Bochner integral evaluates to `0`; `x / 0 = 0`,
`Real.log 0 = 0`, and `sSup`/`sInf` of empty or unbounded sets take default values.
Public statements and local lemmas guard convergence, summability, integrability,
differentiability, and positivity explicitly where these operations are used.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ComplexConjugate InnerProductSpace BigOperators

namespace IsingOrderedGap

/-! ### 1. Finite Ising models (matching `IsingMag` v2.02) -/

/-- The value `±1` of a Boolean spin (`true ↦ 1`, `false ↦ -1`). -/
def spin (b : Bool) : ℝ := if b then 1 else -1

section Finite

variable {V : Type*} [Fintype V]

/-- Finite-volume Ising Hamiltonian `H(σ) = (1/2) ∑_{u, v} J u v σ_u σ_v + ∑_u g u σ_u`.
For symmetric `J` with zero diagonal, each unordered pair `{u, v}` is counted once with weight `J u v`. -/
noncomputable def interaction (J : V → V → ℝ) (g : V → ℝ) (σ : V → Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, J u v * (spin (σ u) * spin (σ v)) +
    ∑ u : V, g u * spin (σ u)

/-- Unnormalized Gibbs weight `exp (H(σ))`. -/
noncomputable def weight (J : V → V → ℝ) (g : V → ℝ) (σ : V → Bool) : ℝ :=
  Real.exp (interaction J g σ)

theorem weight_pos (J : V → V → ℝ) (g : V → ℝ) (σ : V → Bool) : 0 < weight J g σ :=
  Real.exp_pos _

variable [DecidableEq V]

/-- Partition function `Z = ∑_σ exp (H(σ))`. -/
noncomputable def partitionFn (J : V → V → ℝ) (g : V → ℝ) : ℝ :=
  ∑ σ : V → Bool, weight J g σ

theorem partitionFn_pos (J : V → V → ℝ) (g : V → ℝ) : 0 < partitionFn J g :=
  Finset.sum_pos (fun σ _ => weight_pos J g σ) (Finset.univ_nonempty : (Finset.univ : Finset (V → Bool)).Nonempty)

/-- Gibbs expectation `E[F] = (∑_σ weight σ * F σ) / Z`. -/
noncomputable def gibbsMean (J : V → V → ℝ) (g : V → ℝ) (F : (V → Bool) → ℝ) : ℝ :=
  (∑ σ : V → Bool, weight J g σ * F σ) / partitionFn J g

/-- Gibbs covariance `Cov(F, G) = E[F G] - E[F] E[G]`. -/
noncomputable def gibbsCov (J : V → V → ℝ) (g : V → ℝ) (F G : (V → Bool) → ℝ) : ℝ :=
  gibbsMean J g (fun σ => F σ * G σ) - gibbsMean J g F * gibbsMean J g G

end Finite

/-! ### 2. The cubic lattice `ℤ³`, norms, cubes, and finite-box states -/

/-- Sites of the three-dimensional cubic lattice `ℤ³`. -/
abbrev Site := Fin 3 → ℤ

/-- Nearest-neighbor adjacency on `ℤ³`: `∑_i |u_i - v_i| = 1`. -/
def Adjacent (u v : Site) : Prop := ∑ i : Fin 3, |u i - v i| = 1

instance (u v : Site) : Decidable (Adjacent u v) := inferInstanceAs (Decidable (_ = _))

/-- Nearest-neighbor uniform coupling of strength `β`. -/
def coupling (β : ℝ) (u v : Site) : ℝ := if Adjacent u v then β else 0

/-- Maximum norm `|x| = max_i |x_i|` of a lattice site as a natural number. -/
def supNorm (x : Site) : ℕ := Finset.univ.sup fun i : Fin 3 => (x i).natAbs

/-- Maximum-norm distance `|x - y|` between two lattice sites as a natural number. -/
def supDist (x y : Site) : ℕ := supNorm (x - y)

/-- Nearest neighbors of a site `v ∈ ℤ³`. -/
def neighbours (v : Site) : Finset Site :=
  (Fintype.piFinset fun i : Fin 3 => Finset.Icc (v i - 1) (v i + 1)).filter (Adjacent v)

/-- Sites at maximum distance strictly less than `r` from `x`. -/
def openCube (x : Site) (r : ℕ) : Finset Site :=
  Fintype.piFinset fun i : Fin 3 => Finset.Ioo (x i - (r : ℤ)) (x i + (r : ℤ))

/-- Sites `Q_r(z)` at maximum distance at most `r` from `z`. -/
def closedCube (z : Site) (r : ℕ) : Finset Site :=
  Fintype.piFinset fun i : Fin 3 => Finset.Icc (z i - (r : ℤ)) (z i + (r : ℤ))

/-- Origin-centered closed cube `Q_n(0)`. -/
def cube (n : ℕ) : Finset Site :=
  Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(n : ℤ)) (n : ℤ)

/-- Outer vertex boundary `∂Q_r(x)`: sites outside `Q_r(x)` with a neighbor in `Q_r(x)`. -/
def outerBoundary (Λ : Finset Site) : Finset Site :=
  (Λ.biUnion neighbours) \ Λ

/-- Boundary magnetic field exerted on `v ∈ Λ` by fixed exterior spins `τ` outside `Λ`. -/
def boundaryField (β : ℝ) (Λ : Finset Site) (τ : Site → ℝ) (v : Site) : ℝ :=
  β * ∑ u ∈ neighbours v \ Λ, τ u

/-- Extension of a spin configuration on `Λ` by `+1` outside `Λ`. -/
def extend (Λ : Finset Site) (σ : Λ → Bool) (x : Site) : Bool :=
  if h : x ∈ Λ then σ ⟨x, h⟩ else true

/-- Free-box expectation in `Λ` at coupling `β` and site field `g`. -/
noncomputable def boxExpect (β : ℝ) (Λ : Finset Site) (g : Site → ℝ)
    (F : (Site → Bool) → ℝ) : ℝ :=
  gibbsMean (fun u v : Λ => coupling β u v) (fun u : Λ => g u) (fun σ => F (extend Λ σ))

/-- Free-box single-spin expectation at `x`. -/
noncomputable def boxMean (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) (x : Site) : ℝ :=
  boxExpect β Λ g (fun σ => spin (σ x))

/-- Central spin expectation in `openCube 0 r` with plus boundary condition and zero bulk field. -/
noncomputable def plusMean (β : ℝ) (r : ℕ) : ℝ :=
  boxMean β (openCube 0 r) (boundaryField β (openCube 0 r) fun _ => 1) 0

/-- Critical inverse temperature `β_c = inf { β ≥ 0 | inf_r plusMean β r > 0 }`. -/
noncomputable def criticalCoupling : ℝ :=
  sInf {β : ℝ | 0 ≤ β ∧ ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, c ≤ plusMean β r}

/-- Zero-field infinite-volume spin correlation (limit over growing free cubes). -/
noncomputable def stateCorr (β : ℝ) (k : ℕ) (z : Fin k → Site) : ℝ :=
  limUnder atTop fun n : ℕ => boxExpect β (cube n) 0 fun σ => ∏ i : Fin k, spin (σ (z i))

/-- Critical zero-field spin correlation `G_c` (for `k = 2`). -/
noncomputable def criticalCorr : (k : ℕ) → (Fin k → Site) → ℝ := stateCorr criticalCoupling

/-- Critical pair function `G_c(x, y)`. -/
noncomputable def criticalPair (x y : Site) : ℝ := criticalCorr 2 ![x, y]

/-- Mean of the critical pair function over the cube `Q_r(0)` of radius `r ≥ 1`, with `A_0 := A_1`.
(Matches version 3 Sections 1.1 & 2.1: `A_r` is the mean over `Q_r(0)` for `r ≥ 1`, and `A_r = A_1` for `r < 1`.) -/
noncomputable def criticalA (r : ℕ) : ℝ :=
  let r' := max r 1
  (∑ x ∈ cube r', criticalPair 0 x) / ((cube r').card : ℝ)

/-- Axis point `k e_1 = (k, 0, 0) ∈ ℤ³`. -/
def axisPoint (k : ℕ) : Site := Pi.single 0 (k : ℤ)

/-! ### 3. Infinite-volume states, plus phase, magnetization, susceptibility, and correlation length -/

/-- Symmetric nearest-neighbor couplings with values in `[b₀, b₁]`. -/
structure IsCoupling (b₀ b₁ : ℝ) (J : Site → Site → ℝ) : Prop where
  symm : ∀ u v : Site, J u v = J v u
  zero : ∀ u v : Site, ¬ Adjacent u v → J u v = 0
  mem : ∀ u v : Site, Adjacent u v → b₀ ≤ J u v ∧ J u v ≤ b₁

/-- A coupling family `J` is heated (for `β ≥ β_c`) if `β_c ≤ J_e ≤ β` on every nearest-neighbor bond. -/
def IsHeated (β : ℝ) (J : Site → Site → ℝ) : Prop :=
  IsCoupling criticalCoupling β J

/-- The probabilities `weight σ / partitionFn` on `Λ` define a probability measure on `Site → Bool`. -/
theorem isProbabilityMeasure_couplingSum (J : Site → Site → ℝ) (Λ : Finset Site) (g : Site → ℝ) :
    IsProbabilityMeasure (∑ σ : Λ → Bool,
      ENNReal.ofReal (weight (fun u v : Λ => J u v) (fun u : Λ => g u) σ
        / partitionFn (fun u v : Λ => J u v) (fun u : Λ => g u)) •
      Measure.dirac (extend Λ σ)) := by
  refine ⟨?_⟩
  have hZ := partitionFn_pos (fun u v : Λ => J u v) (fun u : Λ => g u)
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  have hterm : ∀ σ : Λ → Bool,
      (ENNReal.ofReal (weight (fun u v : Λ => J u v) (fun u : Λ => g u) σ
        / partitionFn (fun u v : Λ => J u v) (fun u : Λ => g u)) •
        Measure.dirac (extend Λ σ)) Set.univ =
      ENNReal.ofReal (weight (fun u v : Λ => J u v) (fun u : Λ => g u) σ
        / partitionFn (fun u v : Λ => J u v) (fun u : Λ => g u)) := by
    intro σ
    rw [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl (fun σ _ => hterm σ)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ => div_nonneg (weight_pos _ _ σ).le hZ.le)]
  rw [← Finset.sum_div]
  change ENNReal.ofReal
      (partitionFn (fun u v : Λ => J u v) (fun u : Λ => g u) /
        partitionFn (fun u v : Λ => J u v) (fun u : Λ => g u)) = 1
  rw [div_self hZ.ne', ENNReal.ofReal_one]

/-- Finite-box Gibbs law on `Λ` with couplings `J` and external field `g` (extended by `+1` outside `Λ`). -/
noncomputable def couplingLaw (J : Site → Site → ℝ) (Λ : Finset Site) (g : Site → ℝ) :
    ProbabilityMeasure (Site → Bool) :=
  ⟨∑ σ : Λ → Bool,
    ENNReal.ofReal (weight (fun u v : Λ => J u v) (fun u : Λ => g u) σ
      / partitionFn (fun u v : Λ => J u v) (fun u : Λ => g u)) •
    Measure.dirac (extend Λ σ),
   isProbabilityMeasure_couplingSum J Λ g⟩

/-- Zero-field infinite-volume state with couplings `J` (limit of free cubes). -/
noncomputable def couplingState (J : Site → Site → ℝ) : ProbabilityMeasure (Site → Bool) :=
  limUnder atTop fun n : ℕ => couplingLaw J (cube n) 0

/-- Mean of `F` in `couplingState J`. -/
noncomputable def couplingMean (J : Site → Site → ℝ) (F : (Site → Bool) → ℝ) : ℝ :=
  ∫ σ, F σ ∂(couplingState J : Measure (Site → Bool))

/-- Finite-box Gibbs law at uniform coupling `β` and site field `g` (free boundary). -/
noncomputable def boxLaw (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) :
    ProbabilityMeasure (Site → Bool) :=
  couplingLaw (coupling β) Λ g

/-- Finite-box Gibbs law at uniform coupling `β` with plus boundary condition outside `Λ`
and additional bulk field `g`. -/
noncomputable def plusBoxLaw (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) :
    ProbabilityMeasure (Site → Bool) :=
  boxLaw β Λ (fun v => g v + boundaryField β Λ (fun _ => 1) v)

/-- Infinite-volume state at coupling `β` with external field `g` (free-cube limit). -/
noncomputable def fieldState (β : ℝ) (g : Site → ℝ) : ProbabilityMeasure (Site → Bool) :=
  limUnder atTop fun n : ℕ => boxLaw β (cube n) g

/-- Infinite-volume plus state `⟨·⟩^+_β` at coupling `β` and zero bulk field. -/
noncomputable def plusState (β : ℝ) : ProbabilityMeasure (Site → Bool) :=
  limUnder atTop fun n : ℕ => plusBoxLaw β (cube n) 0

/-- Finite-box Gibbs law at uniform coupling `β` with minus boundary condition outside `Λ`
and additional bulk field `g`. -/
noncomputable def minusBoxLaw (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) :
    ProbabilityMeasure (Site → Bool) :=
  boxLaw β Λ (fun v => g v + boundaryField β Λ (fun _ => -1) v)

/-- Infinite-volume minus state `⟨·⟩^-_β` at coupling `β` and zero bulk field. -/
noncomputable def minusState (β : ℝ) : ProbabilityMeasure (Site → Bool) :=
  limUnder atTop fun n : ℕ => minusBoxLaw β (cube n) 0

/-- Truncated pair function in the infinite-volume minus state. -/
noncomputable def minusTruncPair (β : ℝ) (x y : Site) : ℝ :=
  (∫ σ, spin (σ x) * spin (σ y) ∂(minusState β : Measure (Site → Bool))) -
    (∫ σ, spin (σ 0) ∂(minusState β : Measure (Site → Bool))) ^ 2

/-- Expectation in the infinite-volume plus state `⟨F⟩^+_β`. -/
noncomputable def plusExpect (β : ℝ) (F : (Site → Bool) → ℝ) : ℝ :=
  ∫ σ, F σ ∂(plusState β : Measure (Site → Bool))

/-- Spontaneous magnetization `m(β) = ⟨σ_0⟩^+_β`. -/
noncomputable def spontMag (β : ℝ) : ℝ :=
  plusExpect β (fun σ => spin (σ 0))

/-- Pair correlation `⟨σ_x σ_y⟩^+_β` in the plus state (equals the free zero-field pair function `G_β`). -/
noncomputable def plusPair (β : ℝ) (x y : Site) : ℝ :=
  plusExpect β (fun σ => spin (σ x) * spin (σ y))

/-- Truncated pair function `T_β(x, y) = ⟨σ_x σ_y⟩^+_β - m(β)²`. -/
noncomputable def truncPair (β : ℝ) (x y : Site) : ℝ :=
  plusPair β x y - spontMag β ^ 2

/-- Pure-phase susceptibility `χ(β) = ∑_x T_β(0, x)`. -/
noncomputable def pureChi (β : ℝ) : ℝ :=
  ∑' x : Site, truncPair β 0 x

/-- Inverse correlation length `1 / ξ(β) = -lim_{k → ∞} (1 / k) log T_β(0, k e_1)` in lattice steps. -/
noncomputable def pureCorrLengthInv (β : ℝ) : ℝ :=
  limUnder atTop fun k : ℕ => -Real.log (truncPair β 0 (axisPoint k)) / (k : ℝ)

/-- Local observable depending on finitely many spins. -/
def IsLocal (F : (Site → Bool) → ℝ) : Prop :=
  ∃ m : ℕ, DependsOn F (cube m : Set Site)

/-! ### 4. Energy response `d_r`, `W(r)`, length scale `R(β)`, and first excess scale `N(β)` -/

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Scaled lattice point `z / R ∈ ℝ³`. -/
noncomputable def scaled (R : ℝ) (z : Site) : Space :=
  WithLp.toLp 2 fun i : Fin 3 => (z i : ℝ) / R

/-- Bond spin observable `B_e = σ_x σ_{x + e_i}`. -/
def edgeSpin (e : Site × Fin 3) (σ : Site → Bool) : ℝ :=
  spin (σ e.1) * spin (σ (e.1 + Pi.single e.2 1))

/-- Prediction norm `D_J(e, r)`: the L² norm under `couplingState J` of the conditional expectation
of `B_e - E[B_e]` given the spins outside the Euclidean ball of radius `r` about `e.1`,
realized equivalently as the supremum of `Cov_J(B_e, F)` over local exterior `F` with `E[F²] ≤ 1`. -/
noncomputable def heatedBondNorm (J : Site → Site → ℝ) (e : Site × Fin 3) (r : ℝ) : ℝ :=
  sSup {u : ℝ | ∃ F : (Site → Bool) → ℝ, IsLocal F ∧
    DependsOn F {y : Site | r < ‖scaled 1 (y - e.1)‖} ∧
    couplingMean J (fun σ => F σ ^ 2) ≤ 1 ∧
    u = ProbabilityTheory.covariance (edgeSpin e) F (couplingState J : Measure (Site → Bool))}

/-- Critical bond prediction norm `d_r = D_{β_c}((0, 0), r)`. -/
noncomputable def bondNorm (r : ℝ) : ℝ :=
  heatedBondNorm (coupling criticalCoupling) (0, 0) r

/-- Energy response `W(r) = r³ d_r`. -/
noncomputable def energyResponse (r : ℕ) : ℝ :=
  (r : ℝ) ^ 3 * bondNorm (r : ℝ)

/-- Energy-response length scale `R(β) = max { r ∈ ℕ | r ≥ 1 ∧ (β - β_c) W(r) ≤ 1 }` (eq. (2.3)). -/
noncomputable def lengthScale (β : ℝ) : ℕ :=
  sSup {r : ℕ | 1 ≤ r ∧ (β - criticalCoupling) * energyResponse r ≤ 1}

/-- First non-critical excess scale `N(β, δ)` (Section 2.1): smallest integer `r ≥ 1` such that
`G_β(0, x) - G_c(0, x) ≥ δ A_r` for some `x` with `|x| = r`. -/
noncomputable def firstExcessScale (β δ : ℝ) : ℕ :=
  sInf {r : ℕ | 1 ≤ r ∧ ∃ x : Site, supNorm x = r ∧
    δ * criticalA r ≤ stateCorr β 2 ![0, x] - criticalPair 0 x}

open scoped Classical in
/-- Coupling equal to `β` on bonds with both endpoints in the Euclidean ball `Ω_K` of radius `K R`
and `β_c` on all other bonds (Section 2.3). -/
noncomputable def orderedBallCoupling (β K R : ℝ) (x y : Site) : ℝ :=
  if Adjacent x y then
    if ‖scaled R x‖ ≤ K ∧ ‖scaled R y‖ ≤ K then β else criticalCoupling
  else 0

/-- Law `μ_{K, R}` on the whole lattice with coupling `β` in `Ω_K` and `β_c` outside, zero field. -/
noncomputable def orderedBallState (β K R : ℝ) : ProbabilityMeasure (Site → Bool) :=
  couplingState (orderedBallCoupling β K R)

/-! ### 5. Rescaled fields, random tempered distributions, Euclidean motions, and mass gap -/

/-- Gaussian profile `g(x) = exp (-‖x‖²)` used in the critical spin normalization. -/
noncomputable def gauss (x : Space) : ℝ := Real.exp (-‖x‖ ^ 2)

/-- Critical spin normalization denominator `S_R = √(∑_{z, z'} g(z/R) g(z'/R) G_c(z, z'))`. -/
noncomputable def blockScale (corr : (k : ℕ) → (Fin k → Site) → ℝ) (R : ℝ) : ℝ :=
  √(∑' z : Site × Site, gauss (scaled R z.1) * gauss (scaled R z.2) * corr 2 ![z.1, z.2])

/-- Critical field scale `S_R = R³ / b_R` at scale `R`. -/
noncomputable def criticalScale (R : ℝ) : ℝ := blockScale criticalCorr R

/-- Critical spin normalization `b_R = R³ / S_R` (Section 2.2). -/
noncomputable def spinNorm (R : ℝ) : ℝ := R ^ 3 / criticalScale R

/-- Real tempered distributions with the topology of pointwise convergence (`𝓢'(ℝ³)`). -/
abbrev TemperedField := 𝓢(Space, ℝ) →Lₚₜ[ℝ] ℝ

noncomputable instance : MeasurableSpace TemperedField := borel _
instance : BorelSpace TemperedField := ⟨rfl⟩
noncomputable instance : Inhabited TemperedField := ⟨0⟩

/-- Real tempered distributions with the strong dual topology. -/
abbrev StrongField := 𝓢(Space, ℝ) →L[ℝ] ℝ

noncomputable instance : MeasurableSpace StrongField := borel _
instance : BorelSpace StrongField := ⟨rfl⟩

/-- Canonical map from strong dual topology to pointwise topology on `𝓢'(ℝ³)`. -/
noncomputable def toPointwise (T : StrongField) : TemperedField :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℝ (RingHom.id ℝ) 𝓢(Space, ℝ) ℝ T

open scoped Classical in
/-- Rescaled spin distribution `X_R(f) = s⁻¹ ∑_z f(z/R) σ_z` as a `StrongField` for `R ≥ 1`. -/
noncomputable def strongField (s R : ℝ) (σ : Site → Bool) : StrongField :=
  if h : 1 ≤ R ∧ ∃ T : StrongField,
      ∀ f : 𝓢(Space, ℝ), T f = s⁻¹ * ∑' z : Site, f (scaled R z) * spin (σ z)
  then h.2.choose
  else 0

/-- Rescaled spin distribution `X_R` in the pointwise topology `TemperedField`. -/
noncomputable def blockField (s R : ℝ) (σ : Site → Bool) : TemperedField :=
  toPointwise (strongField s R σ)

/-- Law of the rescaled spin field `X_R` (`R = R(β)`, `S = S_R`) in the infinite-volume plus state. -/
noncomputable def orderedLaw (β : ℝ) : ProbabilityMeasure TemperedField :=
  let R : ℝ := (lengthScale β : ℝ)
  (plusState β).map (blockField (criticalScale R) R)

/-- Law of the rescaled spin field `X_R` (`R = R(β)`, `S = S_R`) in the infinite-volume minus state. -/
noncomputable def minusOrderedLaw (β : ℝ) : ProbabilityMeasure TemperedField :=
  let R : ℝ := (lengthScale β : ℝ)
  (minusState β).map (blockField (criticalScale R) R)

/-- Sign-reversal map `T ↦ -T` on `TemperedField` (for minus-phase symmetry `-X`). -/
noncomputable def negField (T : TemperedField) : TemperedField := -T

/-- Law of the rescaled spin field `X_R` in the strong dual topology. -/
noncomputable def orderedStrongLaw (β : ℝ) : ProbabilityMeasure StrongField :=
  let R : ℝ := (lengthScale β : ℝ)
  (plusState β).map (strongField (criticalScale R) R)

/-- Temperate growth of every affine isometry of `ℝ³`. -/
theorem motion_temperate (g : Space ≃ᵃⁱ[ℝ] Space) : Function.HasTemperateGrowth ⇑g := by
  have h : ⇑g = fun x =>
      (g.linearIsometryEquiv.toContinuousLinearEquiv : Space →L[ℝ] Space) x + g 0 :=
    funext fun x => by
      have h0 := g.map_vadd 0 x
      rw [vadd_eq_add, add_zero, vadd_eq_add] at h0
      exact h0
  exact h ▸ (ContinuousLinearMap.hasTemperateGrowth _).add (Function.HasTemperateGrowth.const _)

/-- Pullback `f ↦ f ∘ g` on Schwartz functions for a Euclidean rigid motion `g`. -/
noncomputable def pullTest (g : Space ≃ᵃⁱ[ℝ] Space) : 𝓢(Space, ℝ) →L[ℝ] 𝓢(Space, ℝ) :=
  SchwartzMap.compCLMOfAntilipschitz ℝ (motion_temperate g) g.antilipschitzWith

/-- Pushforward/pullback action of a Euclidean rigid motion `g` on `TemperedField`. -/
noncomputable def pullField (g : Space ≃ᵃⁱ[ℝ] Space) (T : TemperedField) : TemperedField :=
  PointwiseConvergenceCLM.precomp ℝ (pullTest g) T

/-- Reflection of the Euclidean time coordinate `x₀ ↦ -x₀`. -/
noncomputable def timeReflection : Space ≃ᵃⁱ[ℝ] Space :=
  (LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 3 =>
    if i = 0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ).toAffineIsometryEquiv

/-- Time translation `x ↦ x - u e₀` (shifts test supports forward by `u e₀`). -/
noncomputable def timeShift (u : ℝ) : Space ≃ᵃⁱ[ℝ] Space :=
  AffineIsometryEquiv.constVAdd ℝ Space (-(EuclideanSpace.single 0 u))

/-- Bounded continuous cylinder function of finitely many positive-time compactly supported smears. -/
def IsHalfSpaceCylinder (F : TemperedField → ℂ) : Prop :=
  ∃ (n : ℕ) (f : Fin n → 𝓢(Space, ℝ)) (φ : (Fin n → ℝ) → ℂ),
    (∀ i, HasCompactSupport (f i)) ∧
    (∀ i, tsupport (f i) ⊆ {x : Space | 0 < x 0}) ∧
    Continuous φ ∧
    (∃ C : ℝ, ∀ y, ‖φ y‖ ≤ C) ∧
    F = fun T => φ fun i => T (f i)

theorem IsHalfSpaceCylinder.add {F G : TemperedField → ℂ}
    (hF : IsHalfSpaceCylinder F) (hG : IsHalfSpaceCylinder G) :
    IsHalfSpaceCylinder (F + G) := by
  obtain ⟨n, f, φ, hf, hf', hφ, ⟨C, hC⟩, rfl⟩ := hF
  obtain ⟨m, g, ψ, hg, hg', hψ, ⟨D, hD⟩, rfl⟩ := hG
  refine ⟨n + m, Fin.append f g,
    fun y => φ (fun i => y (Fin.castAdd m i)) + ψ (fun i => y (Fin.natAdd n i)),
    Fin.addCases (fun i => by simpa [Fin.append_left] using hf i)
      (fun j => by simpa [Fin.append_right] using hg j),
    Fin.addCases (fun i => by simpa [Fin.append_left] using hf' i)
      (fun j => by simpa [Fin.append_right] using hg' j),
    (hφ.comp (continuous_pi fun i => continuous_apply _)).add
      (hψ.comp (continuous_pi fun j => continuous_apply _)),
    ⟨C + D, fun y => (norm_add_le _ _).trans (add_le_add (hC _) (hD _))⟩,
    ?_⟩
  funext T
  change φ (fun i => T (f i)) + ψ (fun j => T (g j)) =
    φ (fun i => T (Fin.append f g (Fin.castAdd m i))) +
      ψ (fun j => T (Fin.append f g (Fin.natAdd n j)))
  simp [Fin.append_left, Fin.append_right]

theorem IsHalfSpaceCylinder.zero : IsHalfSpaceCylinder 0 :=
  ⟨0, Fin.elim0, 0, fun i => i.elim0, fun i => i.elim0, continuous_const,
    ⟨0, fun _ => by simp⟩, rfl⟩

theorem IsHalfSpaceCylinder.smul (c : ℂ) {F : TemperedField → ℂ} (hF : IsHalfSpaceCylinder F) :
    IsHalfSpaceCylinder (c • F) := by
  obtain ⟨n, f, φ, hf, hf', hφ, ⟨C, hC⟩, rfl⟩ := hF
  exact ⟨n, f, fun y => c * φ y, hf, hf', continuous_const.mul hφ,
    ⟨‖c‖ * C, fun y => (norm_mul c (φ y)).trans_le (mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _))⟩,
    rfl⟩

theorem IsHalfSpaceCylinder.one : IsHalfSpaceCylinder (fun _ => 1) :=
  ⟨0, Fin.elim0, fun _ => 1, fun i => i.elim0, fun i => i.elim0, continuous_const,
    ⟨1, fun _ => by simp⟩, rfl⟩

/-- Complex vector space of positive-time half-space cylinder functions. -/
def halfSpaceCylinders : Submodule ℂ (TemperedField → ℂ) where
  carrier := {F | IsHalfSpaceCylinder F}
  add_mem' hF hG := IsHalfSpaceCylinder.add hF hG
  zero_mem' := IsHalfSpaceCylinder.zero
  smul_mem' c _ hF := IsHalfSpaceCylinder.smul c hF

/-- Constant function `1`, representing the vacuum vector `Ω`. -/
def oneCylinder : halfSpaceCylinders := ⟨fun _ => 1, IsHalfSpaceCylinder.one⟩

/-- Osterwalder–Schrader Hilbert space and Euclidean time-evolution semigroup for a law `μ` on `𝓢'(ℝ³)`. -/
structure IsTimeEvolution (μ : Measure TemperedField) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (vec : halfSpaceCylinders →ₗ[ℂ] H) (T : ℝ → H →L[ℂ] H) : Prop where
  inner_vec : ∀ F G : halfSpaceCylinders,
    ⟪vec F, vec G⟫_ℂ = ∫ ω, conj (F.1 (pullField timeReflection ω)) * G.1 ω ∂μ
  dense : DenseRange vec
  shift : ∀ u : ℝ, 0 ≤ u → ∀ F G : halfSpaceCylinders,
    (∀ ω, G.1 ω = F.1 (pullField (timeShift u) ω)) → T u (vec F) = vec G
  semigroup : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → T (u + v) = T u ∘L T v
  symmetric : ∀ u : ℝ, 0 ≤ u → ∀ v w : H, ⟪T u v, w⟫_ℂ = ⟪v, T u w⟫_ℂ
  contraction : ∀ u : ℝ, 0 ≤ u → ‖T u‖ ≤ 1
  strongly_continuous : ∀ v : H, ContinuousOn (fun u => T u v) (Ici 0)

/-- Unique vacuum, existence of non-vacuum states ("it has other states"), and exact mass gap `m > 0`
for the Osterwalder–Schrader time evolution of `μ`. -/
def HasNontrivialMassGap (μ : Measure TemperedField) (m : ℝ) : Prop :=
  0 < m ∧
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (vec : halfSpaceCylinders →ₗ[ℂ] H) (T : ℝ → H →L[ℂ] H),
    IsTimeEvolution μ vec T ∧
    (∀ v : H, (∀ u : ℝ, 0 ≤ u → T u v = v) → ∃ c : ℂ, v = c • vec oneCylinder) ∧
    (∃ v : H, ⟪vec oneCylinder, v⟫_ℂ = 0 ∧ v ≠ 0) ∧
    ∀ u : ℝ, 0 ≤ u →
      IsLUB {r : ℝ | ∃ v : H, ⟪vec oneCylinder, v⟫_ℂ = 0 ∧ ‖v‖ ≤ 1 ∧ r = ‖T u v‖}
        (Real.exp (-(m * u)))

/-! ### 6. Regular variation (Karamata definition) -/

/-- `f : ℝ → ℝ` is regularly varying at `t = 0⁺` with index `α`:
eventually positive near `0⁺`, and `f (c * t) / f t → c ^ α` as `t ↓ 0` for every `c > 0`. -/
def IsRegularlyVaryingAtZero (f : ℝ → ℝ) (α : ℝ) : Prop :=
  (∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), 0 < f t) ∧
  ∀ c : ℝ, 0 < c → Tendsto (fun t : ℝ => f (c * t) / f t) (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α))

/-- `f : ℝ → ℝ` is regularly varying at `+∞` with index `α`:
eventually positive at `+∞`, and `f (c * r) / f r → c ^ α` as `r → +∞` for every `c > 0`. -/
def IsRegularlyVaryingAtTop (f : ℝ → ℝ) (α : ℝ) : Prop :=
  (∀ᶠ (r : ℝ) in atTop, 0 < f r) ∧
  ∀ c : ℝ, 0 < c → Tendsto (fun r : ℝ => f (c * r) / f r) atTop (𝓝 (c ^ α))

/-! ### 7. Infinite lattice row and transfer-operator semigroup (Corollary 3.2) -/

/-- Sites of an infinite two-dimensional lattice row `ℤ²` (plane at fixed time `x₀`). -/
abbrev RowSite := Fin 2 → ℤ

/-- Embedding of the time-`k` row into `ℤ³`: `(y₀, y₁) ↦ (k, y₀, y₁)`. -/
def rowSliceAt (k : ℤ) (y : RowSite) : Site :=
  fun i : Fin 3 =>
    match i with
    | ⟨0, _⟩ => k
    | ⟨1, _⟩ => y 0
    | ⟨2, _⟩ => y 1

/-- Restriction of a 3D spin configuration `σ` to the time-`k` row. -/
def rowProjAt (k : ℤ) (σ : Site → Bool) : RowSite → Bool :=
  fun y => σ (rowSliceAt k y)

/-- Law `π` of the infinite time-`0` row in the plus state at coupling `β`. -/
noncomputable def rowLaw (β : ℝ) : ProbabilityMeasure (RowSite → Bool) :=
  (plusState β).map (rowProjAt 0)

/-- Local observable on a lattice row depending on finitely many row sites. -/
def IsLocalRow (f : (RowSite → Bool) → ℂ) : Prop :=
  ∃ S : Finset RowSite, ∀ σ τ : RowSite → Bool, (∀ y ∈ S, σ y = τ y) → f σ = f τ

/-- Predicate asserting that `T : ℝ → L²(π) →L[ℂ] L²(π)` is the reversible Markov transfer semigroup
`e^{-s H_R}` (in scaling-limit time units `s = k / R`) of the infinite lattice row in the plus state
at coupling `β` (`R = lengthScale β`). Matching version 3 Section 4.1 ("if the transfer operator has
a kernel, we put `H = ∞` there, so `e^{-t H}` is zero on it for `t > 0`"), strong continuity is
required on `(0, ∞)` (`Ioi 0`), `markov_step` holds for every positive lattice step `1 ≤ k`, and
`T 0` is not forced to be `id` on any kernel. -/
structure IsRowTransferSemigroup (β : ℝ)
    (T : ℝ → (Lp ℂ 2 (rowLaw β : Measure (RowSite → Bool))) →L[ℂ]
             (Lp ℂ 2 (rowLaw β : Measure (RowSite → Bool)))) : Prop where
  semigroup : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → T (u + v) = T u ∘L T v
  symmetric : ∀ u : ℝ, 0 ≤ u →
    ∀ f g : Lp ℂ 2 (rowLaw β : Measure (RowSite → Bool)), ⟪T u f, g⟫_ℂ = ⟪f, T u g⟫_ℂ
  contraction : ∀ u : ℝ, 0 ≤ u → ‖T u‖ ≤ 1
  strongly_continuous : ∀ f : Lp ℂ 2 (rowLaw β : Measure (RowSite → Bool)),
    ContinuousOn (fun u => T u f) (Ioi 0)
  markov_step : ∀ (k : ℕ), 1 ≤ k → ∀ (f g : (RowSite → Bool) → ℂ)
    (hf : MemLp f 2 (rowLaw β : Measure (RowSite → Bool)))
    (hg : MemLp g 2 (rowLaw β : Measure (RowSite → Bool))),
    IsLocalRow f → IsLocalRow g →
    ⟪hf.toLp, T ((k : ℝ) / (lengthScale β : ℝ)) hg.toLp⟫_ℂ =
      ∫ σ : Site → Bool, conj (f (rowProjAt 0 σ)) * g (rowProjAt (k : ℤ) σ)
        ∂(plusState β : Measure (Site → Bool))

/-! ### 8. Finite ferromagnetic graphs, random currents, bands, capacity, and patches (Apps A–B) -/

/-- A finite ferromagnetic graph without external field (ghost vertices represent boundaries/fields). -/
structure FiniteGraph (V : Type*) [Fintype V] [DecidableEq V] where
  J : V → V → ℝ
  symm : ∀ u v : V, J u v = J v u
  nonneg : ∀ u v : V, 0 ≤ J u v
  diag : ∀ u : V, J u u = 0

/-- Expectation on a finite ferromagnetic graph without external field. -/
noncomputable def FiniteGraph.expect {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (f : (V → Bool) → ℝ) : ℝ :=
  gibbsMean F.J (fun _ => 0) f

/-- Pair correlation `G_F(u, v) = ⟨σ_u σ_v⟩_F` on a finite graph without external field. -/
noncomputable def FiniteGraph.pair {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (u v : V) : ℝ :=
  F.expect (fun σ => spin (σ u) * spin (σ v))

/-- Bilinear extension `G_F(α, α') = ∑_{u, v} α u * α' v * G_F(u, v)` to finite weights. -/
noncomputable def FiniteGraph.pairMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (α α' : V → ℝ) : ℝ :=
  ∑ u : V, ∑ v : V, α u * α' v * F.pair u v

/-- Covariance on a finite graph without external field. -/
noncomputable def FiniteGraph.cov {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (f g : (V → Bool) → ℝ) : ℝ :=
  gibbsCov F.J (fun _ => 0) f g

/-- Subgraph `F - D` obtained by zeroing all couplings incident to vertices in `D`.
Note: for random-current identities (`LowTemp` (A.5), Appendix A.1 & A.2) where spins on
deleted vertices `D` are set to `0`, use `FiniteGraph.pairDeleted` / `FiniteGraph.pairMeasureDeleted`
so that `G_{F-D}(u, v) = 0` whenever `u ∈ D ∨ v ∈ D` (including the diagonal `u = v ∈ D`). -/
def FiniteGraph.deleteVertices {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (D : Finset V) : FiniteGraph V where
  J u v := if u ∈ D ∨ v ∈ D then 0 else F.J u v
  symm u v := by
    by_cases h : u ∈ D ∨ v ∈ D
    · have h' : v ∈ D ∨ u ∈ D := h.symm
      simp [h, h']
    · have h' : ¬ (v ∈ D ∨ u ∈ D) := fun hv => h hv.symm
      simp [h, h', F.symm u v]
  nonneg u v := by
    split_ifs
    · exact le_rfl
    · exact F.nonneg u v
  diag u := by
    split_ifs
    · rfl
    · exact F.diag u

/-- Zero-extended pair correlation `G_{F - D}(u, v)` on `F` with vertices `D` deleted:
equals `0` whenever `u ∈ D ∨ v ∈ D` (in particular on the diagonal `u = v ∈ D`), and equals
`(F.deleteVertices D).pair u v` otherwise (matching version 3 Apps A.1–A.2, `LowTemp` (A.5)). -/
noncomputable def FiniteGraph.pairDeleted {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (D : Finset V) (u v : V) : ℝ :=
  if u ∈ D ∨ v ∈ D then 0 else (F.deleteVertices D).pair u v

/-- Bilinear extension `G_{F - D}(α, α')` of the zero-extended deleted-vertex pair correlation. -/
noncomputable def FiniteGraph.pairMeasureDeleted {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (D : Finset V) (α α' : V → ℝ) : ℝ :=
  ∑ u : V, ∑ v : V, α u * α' v * F.pairDeleted D u v

/-- Subgraph relation `J ⊂ F`: pointwise `J.J u v ≤ F.J u v`. -/
def FiniteGraph.IsSubgraph {V : Type*} [Fintype V] [DecidableEq V]
    (J F : FiniteGraph V) : Prop :=
  ∀ u v : V, J.J u v ≤ F.J u v

/-- Random-current band `E_m(z) = { x ∈ ℤ³ | 2m ≤ |x - z| ≤ 6m }` (Appendix A.1). -/
def bandSet (z : Site) (m : ℕ) : Finset Site :=
  closedCube z (6 * m) \ openCube z (2 * m)

/-- Uniform probability weight `V_Q` on a nonempty finite set `Q ⊆ ℤ³`. -/
noncomputable def uniformWeight (Q : Finset Site) (x : Site) : ℝ :=
  if x ∈ Q then (Q.card : ℝ)⁻¹ else 0

/-- A finite graph `F` on vertex type `V` with an embedding `ι : Site → Option V` is homogeneous
in `Q_R(z)` at coupling `β` if `Q_R(z)` embeds injectively into `V`, and every edge of `F` with
an endpoint strictly inside `Q_R(z)` (`|x - z| < R`) is a nearest-neighbor lattice bond of
strength `β`. -/
structure IsHomogeneousInCube {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (ι : Site → Option V) (β : ℝ) (z : Site) (R : ℕ) : Prop where
  emb_some : ∀ x ∈ closedCube z R, (ι x).isSome
  emb_inj : ∀ x ∈ closedCube z R, ∀ y ∈ closedCube z R, ι x = ι y → x = y
  interior_bonds : ∀ x : Site, supDist x z < R → ∀ (vx : V), ι x = some vx →
    ∀ w : V, F.J vx w =
      if ∃ y ∈ closedCube z R, ι y = some w ∧ Adjacent x y then β else 0

/-- A family of `n` sites `z : Fin n → Site` is `H`-sparse at cell scale `r` with constant `C₀`
(Appendix B.2, eq. `(B.4)`). -/
def IsSparseFamily (r : ℕ) (H C₀ : ℝ) {n : ℕ} (z : Fin n → Site) : Prop :=
  (∀ i j : Fin n, i ≠ j → H * (r : ℝ) ≤ (supDist (z i) (z j) : ℝ)) ∧
  (∀ (R : ℕ) (y : Site), 1 ≤ R →
    ((Finset.univ.filter fun i : Fin n => z i ∈ closedCube y R).card : ℝ) ≤
      C₀ * (1 + (R : ℝ) / (H * (r : ℝ))))

/-- Good temperature condition (Appendix B.3, eq. `(B.8)`): `m(β) ≤ (3/2) m(β - δ (β - β_c))`. -/
def IsGoodTemp (δ β : ℝ) : Prop :=
  spontMag β ≤ (3 / 2 : ℝ) * spontMag (β - δ * (β - criticalCoupling))

/-- Family of `n` patches `(z_i, π_i)` at cell scale `r` satisfying the energy bound
`G_β(π_i, π_i) ≤ C₃ A_r` and the growth bound eq. `(B.7)` with exponent `a ∈ [1, 2)`
(Appendix B.3, Theorem B.9 `tilt:many`). -/
structure IsGrowthPatchFamily (β : ℝ) (r : ℕ) (a C₃ C₄ : ℝ) {n : ℕ}
    (z : Fin n → Site) (π : Fin n → Site → ℝ) : Prop where
  prob_nonneg : ∀ i x, 0 ≤ π i x
  prob_support : ∀ i x, x ∉ closedCube (z i) (4 * r) → π i x = 0
  prob_sum_one : ∀ i, ∑ x ∈ closedCube (z i) (4 * r), π i x = 1
  energy_bound : ∀ i,
    ∑ x ∈ closedCube (z i) (4 * r), ∑ y ∈ closedCube (z i) (4 * r),
      π i x * π i y * plusPair β x y ≤ C₃ * criticalA r
  count_bound : ∀ (R : ℕ) (y : Site), r ≤ R → 1 ≤ r →
    ((Finset.univ.filter fun i : Fin n => z i ∈ closedCube y R).card : ℝ) ≤
      C₄ * ((R : ℝ) / (r : ℝ)) ^ a

/-- Total patch spin sum `X = ∑_i σ(π_i)` for a family of patches supported in `Q_{4r}(z_i)`. -/
noncomputable def patchSpinSum (r : ℕ) {n : ℕ} (z : Fin n → Site) (π : Fin n → Site → ℝ)
    (σ : Site → Bool) : ℝ :=
  ∑ i : Fin n, ∑ x ∈ closedCube (z i) (4 * r), π i x * spin (σ x)

/-! ### 9. Main theorem conclusion predicates (Theorems 1.1, 1.2, 3.1, Corollaries 3.2–3.4) -/

/-- Full conclusion of Theorem 1.1 (`thm:limit`, public v3): convergence in law and in all
Schwartz joint moments of the rescaled plus-phase spin fields `X_R` to a Euclidean-invariant,
reflection-positive field `X` with unique vacuum, non-vacuum states, mass gap in `(0, ∞)`,
and strictly positive mean `M`. -/
structure IsOrderedScalingLimit (X : ProbabilityMeasure TemperedField) (M : ℝ) : Prop where
  plus_state_exists : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
    Tendsto (fun n : ℕ => plusBoxLaw β (cube n) 0) atTop (𝓝 (plusState β))
  length_atTop : Tendsto (fun β : ℝ => (lengthScale β : ℝ)) (𝓝[>] criticalCoupling) atTop
  law : Tendsto orderedLaw (𝓝[>] criticalCoupling) (𝓝 X)
  moments : ∀ (k : ℕ) (f : Fin k → 𝓢(Space, ℝ)),
    Integrable (fun T : TemperedField => ∏ i : Fin k, T (f i)) (X : Measure TemperedField) ∧
    (∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      Integrable (fun T : TemperedField => ∏ i : Fin k, T (f i))
        (orderedLaw β : Measure TemperedField)) ∧
    Tendsto (fun β : ℝ => ∫ T : TemperedField, ∏ i : Fin k, T (f i)
        ∂(orderedLaw β : Measure TemperedField))
      (𝓝[>] criticalCoupling)
      (𝓝 (∫ T : TemperedField, ∏ i : Fin k, T (f i) ∂(X : Measure TemperedField)))
  euclidean : ∀ g : Space ≃ᵃⁱ[ℝ] Space,
    (X : Measure TemperedField).map (pullField g) = (X : Measure TemperedField)
  reflection_positive : ∀ F : TemperedField → ℂ, IsHalfSpaceCylinder F →
    0 ≤ (∫ ω : TemperedField, conj (F (pullField timeReflection ω)) * F ω
      ∂(X : Measure TemperedField)).re ∧
    (∫ ω : TemperedField, conj (F (pullField timeReflection ω)) * F ω
      ∂(X : Measure TemperedField)).im = 0
  mass_gap : ∃ m : ℝ, HasNontrivialMassGap (X : Measure TemperedField) m
  mean_pos : 0 < M
  mean_eq : ∀ f : 𝓢(Space, ℝ),
    ∫ ω : TemperedField, ω f ∂(X : Measure TemperedField) = M * ∫ x : Space, f x
  minus_state_exists : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
    Tendsto (fun n : ℕ => minusBoxLaw β (cube n) 0) atTop (𝓝 (minusState β))
  minus_law : Tendsto minusOrderedLaw (𝓝[>] criticalCoupling) (𝓝 (X.map negField))

/-- Full conclusion of Theorem 1.2 (`thm:lattice`, public v3): rescaled magnetization and
susceptibility limits, correlation-length comparability `c R ≤ ξ(β) ≤ C R`, uniform exponential
decay of `T_β(x, y)` (in both plus and minus phases), and regular variation of `m(β_c + t)` and
`χ(β_c + t)` at `t = 0⁺`. -/
structure PurePhaseLatticeBounds (Δ E M : ℝ) : Prop where
  exists_constants : ∃ c C chiHat : ℝ, 0 < c ∧ 0 < C ∧ 0 < chiHat ∧
    Tendsto (fun β : ℝ => spinNorm (lengthScale β : ℝ) * spontMag β)
      (𝓝[>] criticalCoupling) (𝓝 M) ∧
    (∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, Summable fun x : Site => truncPair β 0 x) ∧
    Tendsto (fun β : ℝ =>
        spinNorm (lengthScale β : ℝ) ^ 2 / (lengthScale β : ℝ) ^ 3 * pureChi β)
      (𝓝[>] criticalCoupling) (𝓝 chiHat) ∧
    (∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      Tendsto (fun k : ℕ => -Real.log (truncPair β 0 (axisPoint k)) / (k : ℝ))
        atTop (𝓝 (pureCorrLengthInv β)) ∧
      0 < pureCorrLengthInv β ∧
      c * (lengthScale β : ℝ) ≤ 1 / pureCorrLengthInv β ∧
      1 / pureCorrLengthInv β ≤ C * (lengthScale β : ℝ)) ∧
    (∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, ∀ x y : Site, x ≠ y →
      0 ≤ truncPair β x y ∧
      minusTruncPair β x y = truncPair β x y ∧
      truncPair β x y ≤
        C * criticalA (min (supDist x y) (lengthScale β)) *
          Real.exp (-(c * (supDist x y : ℝ) / (lengthScale β : ℝ))))
  mag_reg_var : IsRegularlyVaryingAtZero (fun t : ℝ => spontMag (criticalCoupling + t))
    (Δ / (3 - E))
  chi_reg_var : IsRegularlyVaryingAtZero (fun t : ℝ => pureChi (criticalCoupling + t))
    (-(3 - 2 * Δ) / (3 - E))

end IsingOrderedGap
