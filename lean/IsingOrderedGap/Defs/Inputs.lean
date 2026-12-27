-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Defs.Core
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Probability.ConditionalProbability

/-!
# Stage 1 hypotheses for the paper (version 3)

The two main deductions use the lattice shell estimate below. The auxiliary
terminal is introduced and eliminated in the proof of Lemma B.11.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ComplexConjugate InnerProductSpace BigOperators

namespace IsingOrderedGap

/-! ### Auxiliary observables for Named Inputs -/

/-- The probability that the spins on `S` match `τ` under a measure `μ` on `Site → Bool`. -/
noncomputable def assignmentMass (μ : Measure (Site → Bool)) (S : Finset Site)
    (τ : Site → Bool) : ℝ :=
  μ.real {σ : Site → Bool | ∀ x ∈ S, σ x = τ x}

/-- Logarithm of the cross-ratio `P(B τ, D τ) / (P(B τ) P(D τ))` for disjoint `B, D`. -/
noncomputable def logOdds (μ : Measure (Site → Bool)) (B D : Finset Site)
    (τ : Site → Bool) : ℝ :=
  Real.log (assignmentMass μ (B ∪ D) τ / (assignmentMass μ B τ * assignmentMass μ D τ))

/-- Smeared spin observable `X_R(f) = S_R⁻¹ ∑_x f(x / R) σ_x` for a bounded compactly supported
function `f : Space → ℝ`. -/
noncomputable def smearBounded (R : ℝ) (f : Space → ℝ) (σ : Site → Bool) : ℝ :=
  (criticalScale R)⁻¹ * ∑' x : Site, f (scaled R x) * spin (σ x)

/-- Product of `ℓ` smeared spin observables `∏_i X_R(f_i)`. -/
noncomputable def smearBoundedProd {ℓ : ℕ} (R : ℝ) (f : Fin ℓ → Space → ℝ)
    (σ : Site → Bool) : ℝ :=
  ∏ i : Fin ℓ, smearBounded R (f i) σ

/-- Bounded real function on `ℝ³` supported in the closed Euclidean ball of radius `K`
that is continuous outside a closed Lebesgue-null set (as in Part Eight v2 Proposition 4.2). -/
def IsBallTest (K : ℝ) (f : Space → ℝ) : Prop :=
  (∃ B : ℝ, ∀ x : Space, |f x| ≤ B) ∧
  (∀ x : Space, K < ‖x‖ → f x = 0) ∧
  ∃ Z : Set Space, IsClosed Z ∧ volume Z = 0 ∧ ContinuousOn f Zᶜ

/-- Uniform probability on a finite set `Q ⊆ ℤ³` applied to spins: `σ(V_Q) = |Q|⁻¹ ∑_{x ∈ Q} σ_x`. -/
noncomputable def spinAvg (Q : Finset Site) (σ : Site → Bool) : ℝ :=
  ∑ x ∈ Q, uniformWeight Q x * spin (σ x)

/-- Weighted spin sum `σ(π) = ∑_{x ∈ S} π x * σ_x` for a finitely supported weight `π`. -/
noncomputable def weightedSpin (S : Finset Site) (π : Site → ℝ) (σ : Site → Bool) : ℝ :=
  ∑ x ∈ S, π x * spin (σ x)

/-- Total variation distance on a finite set of sites `Γ` between two probability measures `μ, ν`. -/
noncomputable def tvDistOn (Γ : Finset Site) (μ ν : Measure (Site → Bool)) : ℝ :=
  (1 / 2 : ℝ) * ∑ τ : Γ → Bool,
    |μ.real {σ : Site → Bool | ∀ x : Γ, σ x.1 = τ x} -
     ν.real {σ : Site → Bool | ∀ x : Γ, σ x.1 = τ x}|

/-- Conditional probability measure of `μ` given fixed spin assignment `η` on a finite set `V`. -/
noncomputable def condOn (μ : Measure (Site → Bool)) (V : Finset Site)
    (η : Site → Bool) : Measure (Site → Bool) :=
  ProbabilityTheory.cond μ {σ : Site → Bool | ∀ x ∈ V, σ x = η x}

/-! ### 1. Published critical 3D Ising inputs (`Huang`, `Hot`, `Therm`) -/

/-- Published properties of the critical 3D Ising model and its energy/spin scaling dimensions
`Δ ∈ (1/2, 3/4)` and `E ∈ (1, 2.71)`:
- T. C. Huang, Hexagon 2612.02399v2, Theorem 1.1 & (3.9), (5.13): `Δ`, `G_c ≍ A_r`, eq. `(2.1)`.
- D. Goel (`Therm`), Hexagon 2612.03280v1, Theorem 1.1: `1 < E < 2.71`.
- D. Goel (`Hot`), Zenodo 25582076, Lemma 3.1, (4.2), Section 4.1, Proposition 5.1:
  `d_r` power bounds, `W(r)` growth eq. `(2.2)`, `W(r+1)/W(r) → 1`, regular variation of `W`
  (index `3 - E`) and `b_R` (index `Δ`), and `b_R ≍ A_R^{-1/2}`. -/
structure CriticalTheoryInputs (Δ E : ℝ) : Prop where
  delta_gt : (1 / 2 : ℝ) < Δ
  delta_lt : Δ < (3 / 4 : ℝ)
  energy_gt : (1 : ℝ) < E
  energy_lt : E < (2.71 : ℝ)
  critical_state_exists :
    Tendsto (fun n : ℕ => boxLaw criticalCoupling (cube n) 0) atTop
      (𝓝 (fieldState criticalCoupling 0))
  criticalA_pos : ∀ r : ℕ, 0 < criticalA r
  critical_pair_bounds :
    ∀ pMinus pPlus : ℝ, 1 < pMinus → pMinus < 2 * Δ → 2 * Δ < pPlus → pPlus < 3 / 2 →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        (∀ x : Site, x ≠ 0 →
          c * criticalA (supNorm x) ≤ criticalPair 0 x ∧
          criticalPair 0 x ≤ C * criticalA (supNorm x)) ∧
        (∀ r r' : ℕ, 1 ≤ r → r ≤ r' →
          c * ((r' : ℝ) / (r : ℝ)) ^ pMinus ≤ criticalA r / criticalA r' ∧
          criticalA r / criticalA r' ≤ C * ((r' : ℝ) / (r : ℝ)) ^ pPlus)
  bondNorm_pos : ∀ r : ℝ, 1 ≤ r → 0 < bondNorm r
  bondNorm_ratio :
    ∀ ε : ℝ, 0 < ε → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ u r : ℝ, 1 ≤ u → u ≤ r →
        c * (r / u) ^ (-E - ε) ≤ bondNorm r / bondNorm u ∧
        bondNorm r / bondNorm u ≤ C * (r / u) ^ (-E + ε)
  energyResponse_growth :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ r r' : ℕ, 1 ≤ r → r ≤ r' →
        c * ((r' : ℝ) / (r : ℝ)) ^ (0.28 : ℝ) ≤ energyResponse r' / energyResponse r ∧
        energyResponse r' / energyResponse r ≤ C * ((r' : ℝ) / (r : ℝ)) ^ (2.01 : ℝ)
  energyResponse_step :
    Tendsto (fun r : ℕ => energyResponse (r + 1) / energyResponse r) atTop (𝓝 1)
  energyResponse_reg_var :
    IsRegularlyVaryingAtTop (fun r : ℝ => r ^ 3 * bondNorm r) (3 - E)
  spinNorm_pos : ∀ R : ℝ, 1 ≤ R → 0 < spinNorm R
  spinNorm_reg_var : IsRegularlyVaryingAtTop spinNorm Δ

/-! ### 2. Published ordered-phase and sub-power inputs (`Ordered`, `LowTemp`, `DCGR`) -/

/-- Single-scale cited form of `LowTemp` Lemma 3.1 at a fixed fraction `c₀ ∈ (0, 1]` of `N(β, δ)`:
`T_β(0, y) ≤ C r₀ A_{r₀} / |y|` for all `|y| ≥ r₀ = ⌊c₀ N(β, δ)⌋₊`.
The full-range inverse-distance bound for all `1 ≤ r ≤ N(β, δ)` is derived from this in
`Proofs/LowTempInvDist.lean`. -/
def LowTempSingleScaleInvDist (δ : ℝ) : Prop :=
  ∃ c₀ C : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < C ∧
    ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      let r₀ : ℕ := ⌊c₀ * (firstExcessScale β δ : ℝ)⌋₊
      ∀ y : Site, r₀ ≤ supNorm y →
        truncPair β 0 y ≤ C * (r₀ : ℝ) * criticalA r₀ / (supNorm y : ℝ)

/-- Proposition 2.1 (`near9:local`) = D. Goel (`Ordered`), Zenodo 25549398, Theorem 2.5(i)–(iv):
local estimates up to scale `c_⋆ N(β, δ)` for `β > β_c` close to `β_c`. -/
structure LocalOrderedInputs (δ : ℝ) : Prop where
  exists_cstar : ∃ cstar c C : ℝ, 0 < cstar ∧ 0 < c ∧ 0 < C ∧
    ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      let N := firstExcessScale β δ
      -- (i) plus spins outside Q_s(x), 1 ≤ s ≤ c_* N
      (∀ (x : Site) (s : ℕ), 1 ≤ s → (s : ℝ) ≤ cstar * (N : ℝ) →
        let m_x := boxMean β (closedCube x s) (boundaryField β (closedCube x s) fun _ => 1) x
        c * √(criticalA s) ≤ m_x ∧ m_x ≤ C * √(criticalA s)) ∧
      -- (ii) plus spins in Q_s(y), 2s ≤ L ≤ c_* N, |x - y| = L (free state at infinity;
      -- upper bound also in large cubes with a free boundary)
      (∀ (x y : Site) (s L : ℕ), 1 ≤ s → supDist x y = L → 2 * s ≤ L →
        (L : ℝ) ≤ cstar * (N : ℝ) →
        let m_xy := ∫ σ, spin (σ x) ∂condOn (fieldState β 0 : Measure _) (closedCube y s) (fun _ => true)
        c * criticalA L / √(criticalA s) ≤ m_xy ∧ m_xy ≤ C * criticalA L / √(criticalA s) ∧
        ∀ᶠ (M_box : ℕ) in atTop,
          (∫ σ, spin (σ x) ∂condOn (boxLaw β (cube M_box) 0 : Measure _) (closedCube y s) (fun _ => true)) ≤
            C * criticalA L / √(criticalA s)) ∧
      -- (iii) joint density of Q_s(x) and outside Q_{L-1}(x) in free state
      (∀ (x : Site) (s L : ℕ) (τ : Site → Bool) (D : Finset Site),
        1 ≤ s → C * (s : ℝ) ≤ (L : ℝ) → (L : ℝ) ≤ cstar * (N : ℝ) →
        (∀ d ∈ D, L ≤ supDist d x) →
        |assignmentMass (fieldState β 0 : Measure _) (closedCube x s ∪ D) τ /
          (assignmentMass (fieldState β 0 : Measure _) (closedCube x s) τ *
           assignmentMass (fieldState β 0 : Measure _) D τ) - 1| ≤
          C * √(criticalA L / criticalA s)) ∧
      -- (iv) log cross-ratio bounds on any finite graph with couplings ≤ β and arbitrary fields
      (∀ (J : Site → Site → ℝ), IsCoupling 0 β J →
        ∀ (Λ B D : Finset Site) (g : Site → ℝ) (τ : Site → Bool),
          B ⊆ Λ → D ⊆ Λ → Disjoint B D →
          (∀ (x : Site) (u L : ℕ), 1 ≤ u → C * (u : ℝ) ≤ (L : ℝ) → (L : ℝ) ≤ cstar * (N : ℝ) →
            B ⊆ closedCube x u → (∀ d ∈ D, L ≤ supDist d x) →
            |logOdds (couplingLaw J Λ g : Measure _) B D τ| ≤ C * √(criticalA L / criticalA u)) ∧
          (∀ (x y : Site) (u v L : ℕ), 1 ≤ u → 1 ≤ v → supDist x y = L →
            C * (max u v : ℝ) ≤ (L : ℝ) → (L : ℝ) ≤ cstar * (N : ℝ) →
            B ⊆ closedCube x u → D ⊆ closedCube y v →
            |logOdds (couplingLaw J Λ g : Measure _) B D τ| ≤
              C * criticalA L / √(criticalA u * criticalA v)))
  exists_sep_bound : ∃ cstar : ℝ, 0 < cstar ∧
    ∀ (c₁ C₁ : ℝ), 0 < c₁ → 0 < C₁ → ∃ C_sep : ℝ, 0 < C_sep ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        let N := firstExcessScale β δ
        ∀ (J : Site → Site → ℝ), IsCoupling 0 β J →
          ∀ (Λ B D : Finset Site) (g : Site → ℝ) (τ : Site → Bool),
            B ⊆ Λ → D ⊆ Λ → Disjoint B D →
            ∀ (L : ℕ), 1 ≤ L → (L : ℝ) ≤ cstar * (N : ℝ) →
              (∀ b₁ ∈ B, ∀ b₂ ∈ B, (supDist b₁ b₂ : ℝ) ≤ C₁ * (L : ℝ)) →
              (∀ b ∈ B, ∀ d ∈ D, c₁ * (L : ℝ) ≤ (supDist b d : ℝ)) →
              |logOdds (couplingLaw J Λ g : Measure _) B D τ| ≤ C_sep

/-- Published upstream theorems on the ordered phase `β > β_c` (`Ordered` 164, `LowTemp` 166,
`DCGR` 2020):
- `Ordered` Lemma 2.1 & Section 2: existence of free/plus states, equality of pair functions `G_β`,
  `N(β, δ) → ∞`, and `c A_|x| ≤ G_β(0, x) ≤ C A_{min(|x|, N)}`.
- `Ordered` Theorem 2.5 (`LocalOrderedInputs`), `(3.2)` (`bondsum_deriv`), and main sub-power
  bound `m(β)² ≥ A_N N^{-o(1)}`.
- `DCGR` (2020): finite exponential correlation length `ξ(β) < ∞` for every fixed `β > β_c`.
- `LowTemp` Lemma 3.1 & Proposition 3.2: block variance / `T_β(y) ≤ C r A_r / |y|` and
  Laplace representation `T_β(k e₁) ≤ T_β(k₀ e₁) e^{-(k - k₀)/ξ'}` and `T_β(x) ≤ T_β(|x| e₁)`. -/
structure OrderedUpstreamInputs (δ : ℝ) : Prop where
  local_est : LocalOrderedInputs δ
  plus_state_exists : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
    Tendsto (fun n : ℕ => plusBoxLaw β (cube n) 0) atTop (𝓝 (plusState β))
  minus_state_exists : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
    Tendsto (fun n : ℕ => minusBoxLaw β (cube n) 0) atTop (𝓝 (minusState β))
  free_state_exists : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
    Tendsto (fun n : ℕ => boxLaw β (cube n) 0) atTop (𝓝 (fieldState β 0))
  pair_eq_free : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, ∀ x y : Site,
    plusPair β x y = stateCorr β 2 ![x, y]
  plus_trans_inv : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, ∀ x y z : Site,
    plusPair β (x + z) (y + z) = plusPair β x y ∧
    truncPair β (x + z) (y + z) = truncPair β x y
  plus_state_trans_inv : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, ∀ z : Site,
    (plusState β : Measure (Site → Bool)).map (fun σ x => σ (x + z)) =
      (plusState β : Measure (Site → Bool))
  firstExcess_atTop :
    Tendsto (fun β : ℝ => (firstExcessScale β δ : ℝ)) (𝓝[>] criticalCoupling) atTop
  pair_near_critical : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, ∀ x : Site, x ≠ 0 →
      c * criticalA (supNorm x) ≤ plusPair β 0 x ∧
      plusPair β 0 x ≤ C * criticalA (min (supNorm x) (firstExcessScale β δ))
  mag_monotone : MonotoneOn spontMag (Ioi criticalCoupling)
  mag_nonneg : ∀ β : ℝ, criticalCoupling < β → 0 ≤ spontMag β
  mag_upper : ∃ C : ℝ, 0 < C ∧ ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
    spontMag β ^ 2 ≤ C * criticalA (firstExcessScale β δ)
  mag_subpower_lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
    criticalA (firstExcessScale β δ) * (firstExcessScale β δ : ℝ) ^ (-ε) ≤ spontMag β ^ 2
  truncPair_nonneg : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, ∀ x y : Site,
    0 ≤ truncPair β x y
  dcgr_corr_length : ∀ β : ℝ, criticalCoupling < β →
    Tendsto (fun k : ℕ => -Real.log (truncPair β 0 (axisPoint k)) / (k : ℝ))
      atTop (𝓝 (pureCorrLengthInv β)) ∧
    0 < pureCorrLengthInv β
  lowtemp_laplace : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
    (∃ μ₀ : Measure ℝ, IsFiniteMeasure μ₀ ∧
      μ₀ (Icc 0 (Real.exp (-pureCorrLengthInv β)))ᶜ = 0 ∧
      ∀ k : ℕ, 1 ≤ k → truncPair β 0 (axisPoint k) = ∫ v, v ^ k ∂μ₀) ∧
    (∀ x : Site, truncPair β 0 x ≤ truncPair β 0 (axisPoint (supNorm x)))
  lowtemp_decay_single_scale : LowTempSingleScaleInvDist δ
  ordered_bondsum : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ),
    ∀ᵐ β ∂(volume.restrict (Icc (criticalCoupling + t) (criticalCoupling + 2 * t))),
      DifferentiableAt ℝ spontMag β →
      ∀ (e : Site × Fin 3) (S : Finset Site),
        (∑ a ∈ S, ProbabilityTheory.covariance (fun σ : Site → Bool => spin (σ a))
            (edgeSpin e) (plusState β : Measure (Site → Bool))) ≤
          deriv spontMag β

/-! ### 3. Stage-1 inputs of Part Eight v2 (`PartEight`, Zenodo 25610560) -/

/-- Proposition 4.1(i)–(ii) of Part Eight v2. The heated comparison data used in
the proof of Lemma A.7 are separate inputs in AppA_Full. -/
structure NI_261G_Prop41 (δ : ℝ) : Prop where
  part_i : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      c ≤ (β - criticalCoupling) * energyResponse (firstExcessScale β δ) ∧
      (β - criticalCoupling) * energyResponse (firstExcessScale β δ) ≤ C ∧
      c * (firstExcessScale β δ : ℝ) ≤ (lengthScale β : ℝ) ∧
      (lengthScale β : ℝ) ≤ C * (firstExcessScale β δ : ℝ)
  part_ii : ∀ C₁ : ℝ, 0 < C₁ → ∃ c₃ C' : ℝ, 0 < c₃ ∧ 0 < C' ∧
    ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      ∀ (J : Site → Site → ℝ), IsHeated β J →
      Tendsto (fun n : ℕ => couplingLaw J (cube n) 0) atTop (𝓝 (couplingState J)) ∧
      ∀ r : ℕ, 1 ≤ r → (β - criticalCoupling) * energyResponse r ≤ C₁ →
        (∀ (e : Site × Fin 3) (ρ : ℝ), 1 ≤ ρ → ρ ≤ c₃ * (r : ℝ) →
          bondNorm ρ / C' ≤ heatedBondNorm J e ρ ∧
          heatedBondNorm J e ρ ≤ C' * bondNorm ρ) ∧
        (∀ (z : Site) (ρ' ρ : ℝ), 1 ≤ ρ' → ρ' ≤ ρ → ρ ≤ c₃ * (r : ℝ) →
          ∀ f : (Site → Bool) → ℝ,
            IsLocal f →
            DependsOn f {y : Site | ‖scaled 1 (y - z)‖ ≤ ρ'} →
            (∀ σ : Site → Bool, f (fun x => !σ x) = f σ) →
            couplingMean J f = 0 →
            ∀ g : (Site → Bool) → ℝ,
              IsLocal g →
              DependsOn g {y : Site | ρ < ‖scaled 1 (y - z)‖} →
              couplingMean J (fun σ => g σ ^ 2) ≤ 1 →
              |couplingMean J (fun σ => f σ * g σ)| ≤
                C' * (bondNorm ρ / bondNorm ρ') * √(couplingMean J (fun σ => f σ ^ 2)))

/-- `NI_261G_Prop42`: statement of Part Eight v2 Proposition 4.2 including
eq. `(limit3:wick)` (= version 3 Proposition 2.3 `limit3:ball`). -/
structure NI_261G_Prop42 : Prop where
  ball_state_exists : ∀ (K : ℝ), 1 ≤ K →
    ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      Tendsto (fun n : ℕ => couplingLaw (orderedBallCoupling β K (lengthScale β : ℝ)) (cube n) 0)
        atTop (𝓝 (orderedBallState β K (lengthScale β : ℝ)))
  ball_moments_converge : ∀ (K : ℝ), 1 ≤ K →
    ∀ (ℓ : ℕ) (f : Fin ℓ → Space → ℝ), (∀ i, IsBallTest K (f i)) →
      ∃ L : ℝ,
        Tendsto (fun β : ℝ =>
            ∫ σ, smearBoundedProd (lengthScale β : ℝ) f σ
              ∂(orderedBallState β K (lengthScale β : ℝ) : Measure (Site → Bool)))
          (𝓝[>] criticalCoupling) (𝓝 L) ∧
        ∀ U : Space ≃ₗᵢ[ℝ] Space,
          Tendsto (fun β : ℝ =>
              ∫ σ, smearBoundedProd (lengthScale β : ℝ) (fun i x => f i (U x)) σ
                ∂(orderedBallState β K (lengthScale β : ℝ) : Measure (Site → Bool)))
            (𝓝[>] criticalCoupling) (𝓝 L)
  wick_bound : ∀ (K : ℝ), 1 ≤ K → ∃ C_K : ℝ, 0 < C_K ∧
    ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      ∀ (f : Space → ℝ) (B : ℝ), 0 ≤ B → (∀ x, |f x| ≤ B) → (∀ x, K < ‖x‖ → f x = 0) →
        ∀ k : ℕ, 1 ≤ k →
          ∫ σ, (smearBounded (lengthScale β : ℝ) f σ) ^ (2 * k)
            ∂(orderedBallState β K (lengthScale β : ℝ) : Measure (Site → Bool)) ≤
            ((Nat.doubleFactorial (2 * k - 1) : ℝ) * (C_K * B) ^ (2 * k))

/-- `NI_261G_Thm24_Lem32iv`: statement of Part Eight v2 Theorem 2.4 + Lemma 3.2(iv)
(= version 3 Proposition 2.4 `ring3:weak`): uniqueness and exponential TV decoupling in the
auxiliary field `h = 1 / S` on the whole lattice. -/
structure NI_261G_Thm24_Lem32iv : Prop where
  exists_params : ∃ ν C : ℝ, ∃ R₀ : ℕ, 0 < ν ∧ 0 < C ∧ 1 ≤ R₀ ∧
    ∀ β : ℝ, criticalCoupling < β → R₀ ≤ lengthScale β →
      let R : ℝ := (lengthScale β : ℝ)
      let P_R := fieldState β (fun _ => (criticalScale R)⁻¹)
      Tendsto (fun n : ℕ => boxLaw β (cube n) (fun _ => (criticalScale R)⁻¹)) atTop (𝓝 P_R) ∧
      (∀ τ : Site → ℝ, (∀ x, |τ x| ≤ 1) →
        Tendsto (fun n : ℕ => boxLaw β (cube n)
          (fun v => (criticalScale R)⁻¹ + boundaryField β (cube n) τ v)) atTop (𝓝 P_R)) ∧
      ∀ (q : ℕ) (centers : Fin q → Site) (Γ V : Finset Site) (s : ℝ),
        (1 / 2 : ℝ) ≤ s →
        (∀ x ∈ Γ, ∃ j : Fin q, supDist x (centers j) ≤ lengthScale β) →
        (∀ x ∈ Γ, ∀ y ∈ V, s * R ≤ (supDist x y : ℝ)) →
        ∀ η₁ η₂ : Site → Bool,
          tvDistOn Γ (condOn (P_R : Measure _) V η₁) (condOn (P_R : Measure _) V η₂) ≤
            C * (q : ℝ) * Real.exp (-(ν * s))

/-! ### 4. Published prior-paper random-current & Appendix A–B inputs (`Therm`, `Huang`, `Hot`, `Ordered`, `LowTemp`) -/

/-- Random-current component weight `W_F(a, b)(D)` on a finite ferromagnetic graph `F`
(`Therm` eq. `(1.6)` & Section A.1). -/
structure RandomCurrentModel {V : Type*} [Fintype V] [DecidableEq V] (F : FiniteGraph V) where
  /-- Component weight `W_F(a, b)(D) ≥ 0` on subsets `D ⊆ V`. -/
  compWeight : V → V → Finset V → ℝ
  compWeight_nonneg : ∀ a b D, 0 ≤ compWeight a b D
  compWeight_sum_eq_pair : ∀ a b, ∑ D : Finset V, compWeight a b D = F.pair a b
  /-- Switching identity `Therm` eq. `(1.8)` (eq. `(A.1)`):
  `Cov_F(σ_a σ_{a'}, σ_b σ_{b'}) = M_F(a, b; a', b') + M_F(a, b'; a', b)` using the
  zero-extended deleted-vertex pair correlation `FiniteGraph.pairDeleted`. -/
  switching_cov : ∀ a a' b b' : V,
    F.cov (fun σ => spin (σ a) * spin (σ a')) (fun σ => spin (σ b) * spin (σ b')) =
      (∑ D : Finset V, compWeight a b D * F.pairDeleted D a' b') +
      (∑ D : Finset V, compWeight a b' D * F.pairDeleted D a' b)
  /-- LowTemp (A.5), for this same component weight. The two pair identities
  above alone would not identify the component law. -/
  switching_two_copy : ∀ (i j : V) (f : (V → ℝ) → ℝ),
    (∀ s, 0 ≤ f s) → (∀ s, f (-s) = f s) →
    let avg (J : V → V → ℝ) (g : (V → Bool) × (V → Bool) → ℝ) : ℝ :=
      (∑ p : (V → Bool) × (V → Bool),
        weight J (fun _ => 0) p.1 * weight J (fun _ => 0) p.2 * g p) /
        (partitionFn J (fun _ => 0) * partitionFn J (fun _ => 0))
    2 * avg F.J (fun p =>
      ((spin (p.1 i) - spin (p.2 i)) / 2) * ((spin (p.1 j) - spin (p.2 j)) / 2) *
        f (fun v => (spin (p.1 v) + spin (p.2 v)) / 2)) =
      ∑ D : Finset V, compWeight i j D *
        avg (F.deleteVertices D).J (fun p =>
          f (fun v => if v ∈ D then 0 else (spin (p.1 v) + spin (p.2 v)) / 2))

/-- Bilinear `M_F(a, b; a', b') = ∑_D W_F(a, b)(D) * G_{F - D}(a', b')`. -/
noncomputable def RandomCurrentModel.M {V : Type*} [Fintype V] [DecidableEq V]
    {F : FiniteGraph V} (rc : RandomCurrentModel F) (a b a' b' : V) : ℝ :=
  ∑ D : Finset V, rc.compWeight a b D * F.pairDeleted D a' b'

/-- Half-open lattice cube with lower corner x and u sites on each side. -/
def bandCell (x : Site) (u : ℕ) : Finset Site :=
  Fintype.piFinset fun i : Fin 3 => Finset.Ico (x i) (x i + (u : ℤ))

/-- Lower corners of cells of the grid based at z that lie wholly in E_m(z). -/
def bandGridCorners (z : Site) (m u : ℕ) : Finset Site :=
  (bandSet z m).filter fun x =>
    (∀ i : Fin 3, (u : ℤ) ∣ x i - z i) ∧ bandCell x u ⊆ bandSet z m

/-- Band loss `K_m(J) ≥ 1` on a band `E_m(z)` with reference graph `F` (Section A.1). -/
noncomputable def bandLoss {V : Type*} [Fintype V] [DecidableEq V]
    (F J : FiniteGraph V) (ι : Site → Option V) (z : Site) (m : ℕ) (ν₀ : ℝ) : ℝ :=
  1 + ∑ j ∈ Finset.range (Nat.log 2 m + 1),
    let u : ℕ := 2 ^ j
    ((u : ℝ) / (m : ℝ)) ^ (3 + ν₀) *
      ∑ x ∈ bandGridCorners z m u,
        let B := bandCell x u
        let α : V → ℝ := fun v =>
          ∑ y ∈ B, if ι y = some v then uniformWeight B y else 0
        (F.pairMeasure α α - J.pairMeasure α α) / criticalA m

/-- Finite-box plus-boundary expectation at coupling `β` in `Λ`. -/
noncomputable def plusBoxExpect (β : ℝ) (Λ : Finset Site) (F : (Site → Bool) → ℝ) : ℝ :=
  boxExpect β Λ (boundaryField β Λ fun _ => 1) F

/-- Finite-box plus-boundary covariance of two spins `σ_x, σ_y` at coupling `β` in `Λ`. -/
noncomputable def plusBoxCov (β : ℝ) (Λ : Finset Site) (x y : Site) : ℝ :=
  plusBoxExpect β Λ (fun σ => spin (σ x) * spin (σ y)) -
    plusBoxExpect β Λ (fun σ => spin (σ x)) * plusBoxExpect β Λ (fun σ => spin (σ y))

/-- Conditional expectation on `F` with external field `g_ext` given spins fixed to `b : Bool`
on a vertex subset `B`. -/
noncomputable def FiniteGraph.condMeanFieldOnConst {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (g_ext : V → ℝ) (B : Finset V) (b : Bool)
    (f : (V → Bool) → ℝ) : ℝ :=
  (∑ σ : V → Bool, if ∀ v ∈ B, σ v = b then weight F.J g_ext σ * f σ else 0) /
    (∑ σ : V → Bool, if ∀ v ∈ B, σ v = b then weight F.J g_ext σ else 0)

/-- Conditional expectation on `F` given spins fixed to `b : Bool` on a vertex subset `B`. -/
noncomputable def FiniteGraph.condMeanOnConst {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (B : Finset V) (b : Bool) (f : (V → Bool) → ℝ) : ℝ :=
  (∑ σ : V → Bool, if ∀ v ∈ B, σ v = b then weight F.J 0 σ * f σ else 0) /
    (∑ σ : V → Bool, if ∀ v ∈ B, σ v = b then weight F.J 0 σ else 0)

/-- Conditional expectation on `F` given `σ_s * σ_g = ±1` (represented by `eqSign : Bool`). -/
noncomputable def FiniteGraph.condMeanSign {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (s g : V) (eqSign : Bool) (f : (V → Bool) → ℝ) : ℝ :=
  (∑ σ : V → Bool, if (σ s == σ g) = eqSign then weight F.J 0 σ * f σ else 0) /
    (∑ σ : V → Bool, if (σ s == σ g) = eqSign then weight F.J 0 σ else 0)

/-- Inputs used in Appendix A.1. -/
structure AppA1PublishedInputs (δ : ℝ) : Prop where
  /-- Existence of one component law with Therm (1.6), (1.8) and LowTemp (A.5). -/
  exists_rc_model : ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V),
    Nonempty (RandomCurrentModel F)

/-- Therm, Lemma 2.3 (2.2), in the heated range of Ordered, Proposition 2.7.
The graph is a homogeneous lattice box, cut strictly beyond the separating
shell. The test is an increasing linear combination of exterior spins. The
only fields used are the plus boundary and a multiple of its coefficients. -/
def LatticeShellAt (β' : ℝ) (L b : ℕ) (C : ℝ) : Prop :=
  ∀ (M : ℕ) (y : Site) (F : FiniteGraph (cube M)) (h : cube M → ℝ) (t : ℝ),
    F.J = (fun u v : cube M => coupling β' u.1 v.1) →
    closedCube y (L * b + 1) ⊆ cube M →
    (∀ v, 0 ≤ h v) → (∀ v : cube M, v.1 ∈ closedCube y (L * b) → h v = 0) →
    -1 ≤ t → t ≤ 1 →
    let g := fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + t * h v
    let f := fun σ : cube M → Bool => ∑ v : cube M, h v * spin (σ v)
    let box := fun d : ℕ => Finset.univ.filter (fun v : cube M => v.1 ∈ closedCube y d)
    let D := fun U : Finset (cube M) =>
      F.condMeanFieldOnConst g U true f - F.condMeanFieldOnConst g U false f
    let Z := fun σ : cube M → Bool =>
      (√(criticalA b))⁻¹ * (((box b).card : ℝ)⁻¹ * ∑ v ∈ box b, spin (σ v))
    D (box b) ≤ (L : ℝ) ^ (-(10 : ℝ)) * D (box (L * b)) + C * gibbsCov F.J g f Z

/-- Lattice screening and the far-ray estimate used in Appendix B. -/
structure AppBPublishedInputs (E δ : ℝ) : Prop where
  /-- Therm (2.2) with fixed accuracy L⁻¹⁰ and Ordered Proposition 2.7,
  for sufficiently large inner radii in the heated window. -/
  lattice_shell : ∃ (L b₀ : ℕ) (cstar C : ℝ), 2 ≤ L ∧ 1 ≤ b₀ ∧ 0 < cstar ∧ 0 < C ∧
    ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      ∀ (β' : ℝ) (b : ℕ), criticalCoupling < β' → β' ≤ β →
        b₀ ≤ b → ((2 * (L * b) : ℕ) : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ) →
        LatticeShellAt β' L b C
  /-- **`LowTemp` (v4) Lemma 3.5 (`lem:low-relative-join`, eq. `(3.2)`):**
  Verbatim published far-ray comparison at `r' = ⌊(β - β_c)^{-(3 - E)⁻¹ + α₀}⌋₊` and
  `s' = ⌊(r')^{1 - 3 η₀}⌋₊` on any finite zero-field ferromagnetic graph `F` homogeneous at
  `β' ∈ [β_c + (β - β_c)/2, β]` inside `Q_{2 r'}(x)`, distinct exterior terminals `s ≠ g`
  outside `Q_{2 r'}(x)`, and `U_w ≥ (r')^{-D₀}` on `Q_{r'}(x)`:
  `|U vx * Vm vy - U vy * Vm vx| ≤ C A_{r'} (r')^{E + η₀} Δ(B_{x, dir}) +
    (r')^{-K} ∑_{f ⊂ Q_{r'}(x)} Δ(B_f)`. -/
  lowtemp_lem_3_5_far_ray :
    ∀ (α₀ η₀ D₀ K : ℝ),
      0 < α₀ → α₀ < (3 - E)⁻¹ / 2 →
      0 < η₀ → η₀ < 1 / 10 →
      0 < D₀ → 0 < K →
      ∃ C : ℝ, 0 < C ∧
        ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
          let t : ℝ := β - criticalCoupling
          let r' : ℕ := ⌊t ^ (-(3 - E)⁻¹ + α₀)⌋₊
          let s' : ℕ := ⌊(r' : ℝ) ^ (1 - 3 * η₀)⌋₊
          ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V) (ι : Site → Option V)
            (β' : ℝ) (x y : Site) (s g : V) (vx vy : V) (dir : Fin 3),
            criticalCoupling + t / 2 ≤ β' → β' ≤ β →
            supDist x y ≤ 200 * s' →
            IsHomogeneousInCube F ι β' x (2 * r') →
            ι x = some vx → ι y = some vy →
            s ≠ g →
            (∀ w ∈ closedCube x (2 * r'), ι w ≠ some s ∧ ι w ≠ some g) →
            let U (v : V) : ℝ := F.condMeanSign s g true (fun σ => spin (σ v) * spin (σ g))
            let Vm (v : V) : ℝ := F.condMeanSign s g false (fun σ => spin (σ v) * spin (σ g))
            let Δ (f : (V → Bool) → ℝ) : ℝ :=
              F.condMeanSign s g true f - F.condMeanSign s g false f
            (∀ w ∈ closedCube x r', ∀ vw : V, ι w = some vw → (r' : ℝ) ^ (-D₀) ≤ U vw) →
            ∀ (vx' : V), ι (x + Pi.single dir 1) = some vx' →
              |U vx * Vm vy - U vy * Vm vx| ≤
                C * criticalA r' * (r' : ℝ) ^ (E + η₀) * Δ (fun σ => spin (σ vx) * spin (σ vx')) +
                (r' : ℝ) ^ (-K) *
                  ∑ w ∈ closedCube x r', ∑ d : Fin 3,
                    if w + Pi.single d 1 ∈ closedCube x r' then
                      match ι w, ι (w + Pi.single d 1) with
                      | some u₁, some u₂ => Δ (fun σ => spin (σ u₁) * spin (σ u₂))
                      | _, _ => 0
                    else 0

/-- Intermediate hypotheses used in the main deductions. See Stage1InfraredInputs. -/
structure Stage1PublishedInputs (Δ E δ : ℝ) : Prop where
  delta_tol_pos : 0 < δ
  critical : CriticalTheoryInputs Δ E
  upstream : OrderedUpstreamInputs δ
  p261G_prop41 : NI_261G_Prop41 δ
  p261G_prop42 : NI_261G_Prop42
  p261G_thm24 : NI_261G_Thm24_Lem32iv
  appA1 : AppA1PublishedInputs δ
  appB : AppBPublishedInputs E δ

end IsingOrderedGap
