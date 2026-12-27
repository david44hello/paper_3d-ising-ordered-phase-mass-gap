-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Defs.Core
public import IsingOrderedGap.Defs.Inputs
public import IsingOrderedGap.Proofs.LowTempInvDist
public import IsingOrderedGap.Proofs.LebowitzPfister
public import IsingOrderedGap.Proofs.DiscreteIsoperimetry
public import IsingOrderedGap.Proofs.AppA2_BlockChiCore
public import IsingOrderedGap.Proofs.AppA2_OrderCutAndBlock
public import IsingOrderedGap.Proofs.OrderMainAssembly
public import IsingOrderedGap.Proofs.RandomCurrentMeet
public import IsingOrderedGap.Proofs.AppA1_Local261GProof
public import IsingOrderedGap.Proofs.Ising.Finite
public import IsingOrderedGap.Proofs.Ising.Griffiths
public import IsingOrderedGap.Proofs.Ising.GHS
public import IsingOrderedGap.Proofs.Ising.DingSongSun
public import IsingOrderedGap.Proofs.Ising.Exponential
public import IsingOrderedGap.Proofs.Ising.FieldMoments
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Estimates for Appendix A.2, version 3

This file supplies the joining application, comparison estimates and the
geometry used in the block argument. AppA2_Chi and AppA2_Cut treat the
block estimate as an explicit hypothesis. The island radius and grid
cutoff in this construction differ from the choices in the text.
-/

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators ENNReal

namespace IsingOrderedGap

/-! ### 1. Exact Verbatim Statements of Theorem A.1 (`join:main`) and Theorem A.2 (`join:two`) -/

/-- Probability `p = P_F(σ_s = σ_g)` that `σ_s * σ_g = +1` on a finite ferromagnetic graph `F`
(version 3 eq. `(A.2)` `join:Delta`). -/
noncomputable def signMatchProb {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (s g : V) : ℝ :=
  F.expect (fun σ => if (σ s == σ g) = true then 1 else 0)

/-- Pushforward of a site weight `w : Site → ℝ` supported on `S : Finset Site` along a lattice
embedding `ι : Site → Option V`. -/
noncomputable def embeddedWeight {V : Type*} [DecidableEq V]
    (ι : Site → Option V) (S : Finset Site) (w : Site → ℝ) (v : V) : ℝ :=
  ∑ x ∈ S, if ι x = some v then w x else 0

/-- Pushforward of `uniformWeight Q` along `ι : Site → Option V`. -/
noncomputable def embeddedUniform {V : Type*} [DecidableEq V]
    (ι : Site → Option V) (Q : Finset Site) (v : V) : ℝ :=
  embeddedWeight ι Q (uniformWeight Q) v

/-- **Theorem A.1 (`join:main`, version 3 TeX lines 501–515, verbatim):**
There exist absolute constants `c₀ > 0` and `C₂ ≥ 1` such that for all `0 < ε < 1 / 10`, `P ≥ 1`,
and `C₁ ≥ 1`, there exist `C > 0`, `C₅ ≥ 1`, and `H₀ ≥ 2` such that eventually as `β ↓ β_c`
(`N = firstExcessScale β δ`), for all `H ≥ H₀` and `H ^ C₅ ≤ r ≤ c₀ N`, every bond `e = {z, z'}`
with endpoint `z` (`Adjacent z z'`), every finite ferromagnetic graph `F : FiniteGraph V`
homogeneous in `Q_{C₂ r}(z)` (`IsHomogeneousInCube F ι β z (C₂ * r)`), `ϱ = ⌊r H^{-ε}⌋₊`,
every probability `η` on pairs of sites in `Q_ϱ(z)` whose marginals `η₁, η₂` satisfy
`G_c(η_i, η_i) ≤ H^{C₁} A_r`, and all finite nonnegative measures `α₁, α₂ ≥ 0` on vertices of `F`
outside `Q_{2 r}(z)` satisfying the floor condition
`N_i = G_F(V_{Q_r(z)}, α_i) ≥ H^{-C₁} A_r^{1/2} ‖S_i‖_2` (`S_i = ∑_a α_i(a) σ_a`), we have
`Cov_F(S₁ S₂, ∫ σ_x σ_y dη) ≤ C (A_r / d_r) Cov_F(S₁ S₂, B_e) + H^{-P} N₁ N₂`. -/
def ThmA1JoinOne (δ : ℝ) : Prop :=
  ∃ (c₀ : ℝ) (C₂ : ℕ), 0 < c₀ ∧ 1 ≤ C₂ ∧
    ∀ (ε P C₁ : ℝ), 0 < ε → ε < 1 / 10 → 1 ≤ P → 1 ≤ C₁ →
      ∃ (C C₅ H₀ : ℝ), 0 < C ∧ 1 ≤ C₅ ∧ 2 ≤ H₀ ∧
        ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
          let N := firstExcessScale β δ
          ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V) (ι : Site → Option V)
            (z z' : Site) (vz vz' : V) (r : ℕ) (H : ℝ),
            H₀ ≤ H → H ^ C₅ ≤ (r : ℝ) → (r : ℝ) ≤ c₀ * (N : ℝ) →
            Adjacent z z' →
            IsHomogeneousInCube F ι β z (C₂ * r) →
            ι z = some vz → ι z' = some vz' →
            let ϱ : ℕ := ⌊(r : ℝ) * H ^ (-ε)⌋₊
            ∀ (η : Site → Site → ℝ),
              (∀ x y, 0 ≤ η x y) →
              (∀ x y, η x y ≠ 0 → x ∈ closedCube z ϱ ∧ y ∈ closedCube z ϱ) →
              (∑ x ∈ closedCube z ϱ, ∑ y ∈ closedCube z ϱ, η x y = 1) →
              let η₁ : Site → ℝ := fun x => ∑ y ∈ closedCube z ϱ, η x y
              let η₂ : Site → ℝ := fun y => ∑ x ∈ closedCube z ϱ, η x y
              (∑ x ∈ closedCube z ϱ, ∑ y ∈ closedCube z ϱ, η₁ x * η₁ y * criticalPair x y) ≤
                H ^ C₁ * criticalA r →
              (∑ x ∈ closedCube z ϱ, ∑ y ∈ closedCube z ϱ, η₂ x * η₂ y * criticalPair x y) ≤
                H ^ C₁ * criticalA r →
              ∀ (α₁ α₂ : V → ℝ),
                (∀ a, 0 ≤ α₁ a) → (∀ a, 0 ≤ α₂ a) →
                (∀ x ∈ closedCube z (2 * r), ∀ a, ι x = some a → α₁ a = 0 ∧ α₂ a = 0) →
                let S₁ : (V → Bool) → ℝ := linearSpin α₁
                let S₂ : (V → Bool) → ℝ := linearSpin α₂
                let V_Qr : V → ℝ := embeddedUniform ι (closedCube z r)
                let N₁ : ℝ := F.pairMeasure V_Qr α₁
                let N₂ : ℝ := F.pairMeasure V_Qr α₂
                H ^ (-C₁) * √(criticalA r) * √(F.expect (fun σ => S₁ σ ^ 2)) ≤ N₁ →
                H ^ (-C₁) * √(criticalA r) * √(F.expect (fun σ => S₂ σ ^ 2)) ≤ N₂ →
                let X_η : (V → Bool) → ℝ := fun σ =>
                  ∑ x ∈ closedCube z ϱ, ∑ y ∈ closedCube z ϱ,
                    η x y *
                      match ι x, ι y with
                      | some vx, some vy => spin (σ vx) * spin (σ vy)
                      | _, _ => 0
                F.cov (fun σ => S₁ σ * S₂ σ) X_η ≤
                  C * (criticalA r / bondNorm (r : ℝ)) *
                    F.cov (fun σ => S₁ σ * S₂ σ) (fun σ => spin (σ vz) * spin (σ vz')) +
                  H ^ (-P) * N₁ * N₂

/-- **Theorem A.2 (`join:two`, version 3 TeX lines 526–535, verbatim):**
There exist absolute constants `c₀ > 0` and `C₂ ≥ 1` such that for all `0 < ε < 1 / 10`, `P ≥ 1`,
and `C₁ ≥ 1`, there exist `C > 0`, `C₅ ≥ 1`, and `H₀ ≥ 2` such that eventually as `β ↓ β_c`
(`N = firstExcessScale β δ`), for all `H ≥ H₀`, `H ^ C₅ ≤ r ≤ c₀ N`, and `F, e = {z, z'}, z, η`
as in Theorem A.1, and for any two vertices `s, g` of `F` outside `Q_{2 r}(z)` such that `σ_s σ_g`
takes both signs with positive probabilities (`0 < signMatchProb F s g < 1`), with
`Δ_F(f) = E_F[f | σ_s σ_g = +1] - E_F[f | σ_s σ_g = -1]`,
  `Δ_F(∫ σ_x σ_y dη) ≤ C (A_r / d_r) Δ_F(B_e) + H^{-P} A_r`. -/
def ThmA2JoinTwo (δ : ℝ) : Prop :=
  ∃ (c₀ : ℝ) (C₂ : ℕ), 0 < c₀ ∧ 1 ≤ C₂ ∧
    ∀ (ε P C₁ : ℝ), 0 < ε → ε < 1 / 10 → 1 ≤ P → 1 ≤ C₁ →
      ∃ (C C₅ H₀ : ℝ), 0 < C ∧ 1 ≤ C₅ ∧ 2 ≤ H₀ ∧
        ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
          let N := firstExcessScale β δ
          ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V) (ι : Site → Option V)
            (z z' : Site) (vz vz' : V) (r : ℕ) (H : ℝ),
            H₀ ≤ H → H ^ C₅ ≤ (r : ℝ) → (r : ℝ) ≤ c₀ * (N : ℝ) →
            Adjacent z z' →
            IsHomogeneousInCube F ι β z (C₂ * r) →
            ι z = some vz → ι z' = some vz' →
            let ϱ : ℕ := ⌊(r : ℝ) * H ^ (-ε)⌋₊
            ∀ (η : Site → Site → ℝ),
              (∀ x y, 0 ≤ η x y) →
              (∀ x y, η x y ≠ 0 → x ∈ closedCube z ϱ ∧ y ∈ closedCube z ϱ) →
              (∑ x ∈ closedCube z ϱ, ∑ y ∈ closedCube z ϱ, η x y = 1) →
              let η₁ : Site → ℝ := fun x => ∑ y ∈ closedCube z ϱ, η x y
              let η₂ : Site → ℝ := fun y => ∑ x ∈ closedCube z ϱ, η x y
              (∑ x ∈ closedCube z ϱ, ∑ y ∈ closedCube z ϱ, η₁ x * η₁ y * criticalPair x y) ≤
                H ^ C₁ * criticalA r →
              (∑ x ∈ closedCube z ϱ, ∑ y ∈ closedCube z ϱ, η₂ x * η₂ y * criticalPair x y) ≤
                H ^ C₁ * criticalA r →
              ∀ (s g : V),
                (∀ x ∈ closedCube z (2 * r), ι x ≠ some s ∧ ι x ≠ some g) →
                0 < signMatchProb F s g → signMatchProb F s g < 1 →
                let Δ_F (f : (V → Bool) → ℝ) : ℝ :=
                  F.condMeanSign s g true f - F.condMeanSign s g false f
                let X_η : (V → Bool) → ℝ := fun σ =>
                  ∑ x ∈ closedCube z ϱ, ∑ y ∈ closedCube z ϱ,
                    η x y *
                      match ι x, ι y with
                      | some vx, some vy => spin (σ vx) * spin (σ vy)
                      | _, _ => 0
                Δ_F X_η ≤
                  C * (criticalA r / bondNorm (r : ℝ)) *
                    Δ_F (fun σ => spin (σ vz) * spin (σ vz')) +
                  H ^ (-P) * criticalA r

namespace AppA2OrderPropA14

/-! ### 2. Unconditional Finite-Graph Ising Identities & Lattice Geometry Helpers -/

theorem criticalCoupling_nonneg : 0 ≤ criticalCoupling := by
  unfold criticalCoupling
  by_cases hne : ({β : ℝ | 0 ≤ β ∧ ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, c ≤ plusMean β r}).Nonempty
  · exact le_csInf hne fun β hβ => hβ.1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

private lemma spin_mul_eq_ite_beq (a b : Bool) :
    spin a * spin b = if (a == b) = true then 1 else -1 := by
  cases a <;> cases b <;> norm_num [spin]

/-- **Equation `(A.2)` (`join:Delta`):**
On any finite ferromagnetic graph `F : FiniteGraph V`, for any vertices `s, g : V` with
`0 < signMatchProb F s g < 1` and any observable `f : (V → Bool) → ℝ`,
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
  have hWp_pos : 0 < Wp := (div_pos_iff_of_pos_right hZ_pos).mp (hp_eq ▸ hp0)
  have hWm_pos : 0 < Wm := (div_pos_iff_of_pos_right hZ_pos).mp (h1p_eq ▸ sub_pos.mpr hp1)
  have hsum_f : (∑ σ : V → Bool, weight F.J (fun _ => 0) σ * f σ) = Np + Nm := by
    dsimp [Np, Nm]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_; cases (σ s == σ g) <;> simp [hw0]
  have hsum_sg : (∑ σ : V → Bool, weight F.J (fun _ => 0) σ * (spin (σ s) * spin (σ g))) =
      Wp - Wm := by
    dsimp [Wp, Wm]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [spin_mul_eq_ite_beq]; cases (σ s == σ g) <;> simp [hw0]
  have hsum_sgf :
      (∑ σ : V → Bool, weight F.J (fun _ => 0) σ * ((spin (σ s) * spin (σ g)) * f σ)) =
      Np - Nm := by
    dsimp [Np, Nm]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [spin_mul_eq_ite_beq]; cases (σ s == σ g) <;> simp [hw0]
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
    rw [hw_eq t σ]; ring
  have hF := hnum_d F
  have h1 := hnum_d (fun _ => 1)
  have hZ_eq : (fun s => ∑ σ : V → Bool, weight J (fun v => g v + s * h v) σ * 1) =
      (fun s => partitionFn J (fun v => g v + s * h v)) := by
    funext s; simp [partitionFn]
  rw [hZ_eq] at h1
  have hZ_pos : 0 < partitionFn J (fun v => g v + t * h v) := partitionFn_pos _ _
  refine (hF.div h1 hZ_pos.ne').congr_deriv ?_
  unfold gibbsCov gibbsMean
  simp only [one_mul]
  field_simp [hZ_pos.ne']

/-- **GHS covariance monotonicity (Section A.2 Fact (b)):**
On any finite ferromagnetic Ising model `(V, J)` (`0 ≤ J`), raising a nonnegative field `g ≥ 0`
by `h ≥ 0` does not increase the covariance of any two spins `σ_x, σ_y`. -/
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

/-- **Ding–Song–Sun Corollary 1.3 (Section A.2 Fact (a)):**
On any finite ferromagnetic graph `(V, J)`, in EVERY external field `g : V → ℝ` and for EVERY
nonnegative weight `φ : V → ℝ` (`0 ≤ φ`), `Var_{J, g}(linearSpin φ) ≤ E_{J, 0}[(linearSpin φ)^2]`. -/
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
    simp only [zero_add]; field_simp [hne]; ring
  refine le_of_tendsto hlim_symm (Eventually.of_forall fun n => ?_)
  have hε := hε_pos n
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
Used in Proposition A.12 eq. `(A.23)` (`order:three`). -/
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
      unfold partitionFn; congr 1; ring
    rwa [hident] at hdiv
  have h1 : |spinMean J h' u| ≤ spinMean J h u := by
    unfold spinMean; rw [abs_le]
    refine ⟨?_, ?_⟩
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
  have h2 : |gibbsMean J h' (fun σ => spin (σ x) * spin (σ y))| ≤
      gibbsMean J h (fun σ => spin (σ x) * spin (σ y)) := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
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
  have h3 : |gibbsMean J h' (fun σ => spin (σ x) * spin (σ y) * spin (σ u))| ≤
      gibbsMean J h (fun σ => spin (σ x) * spin (σ y) * spin (σ u)) := by
    have hmono3 : ∀ (a₁ a₂ a₃ b₁ b₂ b₃ : V → ℕ) (σ τ : V → Bool),
        pqMono (a₁ + a₂ + a₃) (b₁ + b₂ + b₃) σ τ =
        pqMono a₁ b₁ σ τ * pqMono a₂ b₂ σ τ * pqMono a₃ b₃ σ τ := by
      intro a₁ a₂ a₃ b₁ b₂ b₃ σ τ; rw [pqMono_add, pqMono_add]
    rw [abs_le]
    refine ⟨?_, ?_⟩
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
        simp only [hmono3, pqMono_single_p, pqMono_single_q]; dsimp [pqP, pqQ]; ring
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
        simp only [hmono3, pqMono_single_p, pqMono_single_q]; dsimp [pqP, pqQ]; ring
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

/-- **Zero-field fourth-moment bound (Lemma A.11 & Proposition A.13):**
`E_{J, 0}[(linearSpin φ)^4] ≤ 48 * exp(1 / 2) * (E_{J, 0}[(linearSpin φ)^2])^2`. -/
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
  · have hsum0 : ∑ σ : V → Bool, weight J (fun _ => 0) σ * (linearSpin φ σ ^ 2) = 0 := by
      have h0 : secondMoment J φ = 0 := hs0.symm
      unfold secondMoment gibbsMean at h0
      exact (div_eq_zero_iff.mp h0).resolve_right (partitionFn_pos _ _).ne'
    have hall0 : ∀ σ : V → Bool, linearSpin φ σ = 0 := by
      intro σ
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun τ _ =>
        mul_nonneg (weight_pos J (fun _ => 0) τ).le (sq_nonneg (linearSpin φ τ))).mp hsum0
        σ (Finset.mem_univ σ)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm0).resolve_left (weight_pos J (fun _ => 0) σ).ne')
    rw [← hs0]; unfold gibbsMean; simp [hall0]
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
      nlinarith [Real.exp_abs_le y]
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
        unfold gibbsMean expMoment; congr 1
        rw [← Equiv.sum_comp hflip_inv.toPerm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hw : weight J (fun _ => 0) (fun v => !σ v) = weight J (fun _ => 0) σ := by
          simpa using weight_flip J (fun _ => (0 : ℝ)) σ
        have hlin : linearSpin φ (fun v => !σ v) = -linearSpin φ σ := by
          unfold linearSpin; simp only [spin_not, mul_neg, Finset.sum_neg_distrib]
        change weight J (fun _ => 0) (fun v => !σ v) *
            Real.exp (-(u * linearSpin φ (fun v => !σ v))) = _
        rw [hw, hlin, mul_neg, neg_neg]
      unfold gibbsMean at hneg_eq ⊢
      rw [show (∑ σ : V → Bool, weight J (fun _ => 0) σ *
            (Real.exp (u * linearSpin φ σ) + Real.exp (-(u * linearSpin φ σ)))) =
          (∑ σ : V → Bool, weight J (fun _ => 0) σ * Real.exp (u * linearSpin φ σ)) +
          (∑ σ : V → Bool, weight J (fun _ => 0) σ * Real.exp (-(u * linearSpin φ σ))) by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => mul_add _ _ _]
      rw [add_div, hneg_eq]; unfold expMoment gibbsMean; ring
    rw [hadd_eq] at hmean_le
    have hexp_ub := expMoment_le J hJ_symm hJ_diag hJ_nn φ hφ hu_pos.le
    have hu2_eq : u ^ 2 * secondMoment J φ / 2 = (1 / 2 : ℝ) := by
      dsimp [u, s]; rw [inv_pow, Real.sq_sqrt hs_pos.le, inv_mul_cancel₀ hs_pos.ne']
    rw [hu2_eq] at hexp_ub
    have hu4_pull :
        gibbsMean J (fun _ => 0) (fun σ => (u * linearSpin φ σ) ^ 4) =
        u ^ 4 * gibbsMean J (fun _ => 0) (fun σ => linearSpin φ σ ^ 4) := by
      have hfun : (fun σ : V → Bool => (u * linearSpin φ σ) ^ 4) =
          (fun σ => u ^ 4 * linearSpin φ σ ^ 4) := funext fun _ => mul_pow _ _ 4
      rw [hfun, gibbsMean_const_mul]
    rw [hu4_pull] at hmean_le
    have hcomb : u ^ 4 * gibbsMean J (fun _ => 0) (fun σ => linearSpin φ σ ^ 4) ≤
        48 * Real.exp (1 / 2 : ℝ) := by linarith
    have hs4_eq : s ^ 4 = (secondMoment J φ) ^ 2 := by
      dsimp [s]
      calc (√(secondMoment J φ)) ^ 4 = ((√(secondMoment J φ)) ^ 2) ^ 2 := by ring
        _ = (secondMoment J φ) ^ 2 := by rw [Real.sq_sqrt hs_pos.le]
    have hmul := mul_le_mul_of_nonneg_left hcomb (pow_nonneg hs_sqrt_pos.le 4)
    have hcancel : s ^ 4 * (u ^ 4 * gibbsMean J (fun _ => 0) (fun σ => linearSpin φ σ ^ 4)) =
        gibbsMean J (fun _ => 0) (fun σ => linearSpin φ σ ^ 4) := by
      dsimp [u]; rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hs_sqrt_pos.ne', one_pow, one_mul]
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
  let tauOf (m σ : V → Bool) : V → Bool := fun u => if m u then σ u else !(σ u)
  have hb_left : ∀ a b : Bool, (b == if a = true then b else !b) = a := by decide
  have hb_right : ∀ a b : Bool, (if (a == b) = true then a else !a) = b := by decide
  let equiv1 : (V → Bool) × (V → Bool) ≃ (V → Bool) × (V → Bool) :=
    { toFun := fun ⟨m, σ⟩ => (σ, tauOf m σ)
      invFun := fun ⟨σ, τ⟩ => (fun u => σ u == τ u, σ)
      left_inv := fun ⟨m, σ⟩ => by ext u; exact hb_left (m u) (σ u); rfl
      right_inv := fun ⟨σ, τ⟩ => by ext u; rfl; exact hb_right (σ u) (τ u) }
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
    intro ξ; funext u; dsimp [pqP, tauOf, s_mη]
    by_cases hu : p u
    · have hmu : m u = false := hu
      simp only [hu, hmu, Bool.false_eq_true, ite_false, dite_true]
      cases join (ξ, η) u <;> norm_num [spin]
    · have hmu : m u = true := by
        dsimp [p] at hu; cases hm_val : m u; exact absurd hm_val hu; rfl
      have hout : join (ξ, η) u = η ⟨u, hu⟩ := by simp [join, Equiv.piEquivPiSubtypeProd, hu]
      simp only [hu, hmu, ite_true, dite_false, hout]; ring
  have hpqQ_eq : ∀ (ξ : {u : V // p u} → Bool) (u : V),
      pqQ (join (ξ, η)) (tauOf m (join (ξ, η))) u =
        if hu : p u then spin (ξ ⟨u, hu⟩) else 0 := by
    intro ξ u; dsimp [pqQ, tauOf]
    by_cases hu : p u
    · have hmu : m u = false := hu
      have hin : join (ξ, η) u = ξ ⟨u, hu⟩ := by simp [join, Equiv.piEquivPiSubtypeProd, hu]
      simp only [hu, hmu, Bool.false_eq_true, ite_false, dite_true, hin]
      cases ξ ⟨u, hu⟩ <;> norm_num [spin]
    · have hmu : m u = true := by
        dsimp [p] at hu; cases hm_val : m u; exact absurd hm_val hu; rfl
      simp [hu, hmu]
  let C_mη : ℝ := Real.exp (∑ u : V, ∑ w : V, J u w * (s_mη u * s_mη w) + ∑ u : V, 2 * h u * s_mη u)
  have hw_prod : ∀ ξ : {u : V // p u} → Bool,
      weight J h (join (ξ, η)) * weight J h (tauOf m (join (ξ, η))) =
        C_mη * weight (fun u w : {u : V // p u} => 2 * J u.1 w.1) (fun _ => 0) ξ := by
    intro ξ
    let σ := join (ξ, η)
    let τ := tauOf m σ
    change weight J h σ * weight J h τ = _
    rw [weight, weight, ← Real.exp_add]; dsimp [C_mη]; rw [weight, ← Real.exp_add]; congr 1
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
      dsimp [σ, τ]; simp_rw [hpqQ_eq ξ]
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
      simp only [u.2, w.2, dite_true]; ring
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
    rw [hlhs]; simp_rw [hpair_pq, hfield_pq, Finset.sum_add_distrib, hsum_q]; ring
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
    simp only [hx, ha, dite_true]; ring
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

/-- **Unconditional Two-Copy Positivity & Splitting Identity (version 3 Prop A.13 eq. `(A.26)`):** -/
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
    · unfold twoCopyMean; dsimp only
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← mul_add, ← Finset.sum_add_distrib]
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
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      simp_rw [hfac]; unfold gibbsCov gibbsMean partitionFn; field_simp [hZ1]; ring
  have hpart2 : ∀ (π V_w : V → ℝ) (a : V) (m : ℝ), (∀ x, 0 ≤ π x) →
      (m / 2) * gibbsCov J h (linearSpin π) (fun σ => spin (σ a)) ≤
        (∑ v : V, V_w v *
          (2 * twoCopyMean J h
            (fun p => (∑ x : V, π x * pqQ p.1 p.2 x) * pqQ p.1 p.2 a * pqP p.1 p.2 v))) +
        2 * twoCopyMean J h
          (fun p => (∑ x : V, π x * pqQ p.1 p.2 x) * pqQ p.1 p.2 a *
            max (m / 2 - ∑ v : V, V_w v * pqP p.1 p.2 v) 0) := by
    intro π V_w a m hπ
    have hcov_eq :
        gibbsCov J h (linearSpin π) (fun σ => spin (σ a)) =
        2 * twoCopyMean J h (fun p => (∑ x : V, π x * pqQ p.1 p.2 x) * pqQ p.1 p.2 a) := by
      have hone_x : ∀ x : V,
          gibbsCov J h (fun σ => spin (σ x)) (fun σ => spin (σ a)) =
          2 * twoCopyMean J h (fun p => pqQ p.1 p.2 x * pqQ p.1 p.2 a) := by
        intro x; unfold twoCopyMean; dsimp only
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
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
        simp_rw [hfac]; unfold gibbsCov gibbsMean partitionFn; field_simp [hZ1]; ring
      have hlin_cov :
          gibbsCov J h (linearSpin π) (fun σ => spin (σ a)) =
          ∑ x : V, π x * gibbsCov J h (fun σ => spin (σ x)) (fun σ => spin (σ a)) := by
        unfold gibbsCov
        have h1 : gibbsMean J h (fun σ => linearSpin π σ * spin (σ a)) =
            ∑ x : V, π x * gibbsMean J h (fun σ => spin (σ x) * spin (σ a)) := by
          have hf : (fun σ : V → Bool => linearSpin π σ * spin (σ a)) =
              (fun σ => ∑ x : V, π x * (spin (σ x) * spin (σ a))) := by
            funext σ; unfold linearSpin; rw [Finset.sum_mul]; congr 1; ext x; ring
          rw [hf, gibbsMean_sum]; exact Finset.sum_congr rfl fun x _ => gibbsMean_const_mul J h (π x) _
        have h2 : gibbsMean J h (linearSpin π) =
            ∑ x : V, π x * gibbsMean J h (fun σ => spin (σ x)) := gibbsMean_linearSpin J h π
        rw [h1, h2, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [hlin_cov]; simp_rw [hone_x]; unfold twoCopyMean; dsimp only
      simp_rw [← mul_div_assoc]; rw [← Finset.sum_div]; congr 1
      calc (∑ x : V, π x * (2 * ∑ p : (V → Bool) × (V → Bool),
              weight J h p.1 * weight J h p.2 * (pqQ p.1 p.2 x * pqQ p.1 p.2 a)))
          = ∑ x : V, ∑ p : (V → Bool) × (V → Bool),
              2 * (weight J h p.1 * weight J h p.2 * ((π x * pqQ p.1 p.2 x) * pqQ p.1 p.2 a)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← mul_assoc, Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
        _ = ∑ p : (V → Bool) × (V → Bool), ∑ x : V,
              2 * (weight J h p.1 * weight J h p.2 * ((π x * pqQ p.1 p.2 x) * pqQ p.1 p.2 a)) :=
            Finset.sum_comm
        _ = 2 * ∑ p : (V → Bool) × (V → Bool),
              weight J h p.1 * weight J h p.2 *
                ((∑ x : V, π x * pqQ p.1 p.2 x) * pqQ p.1 p.2 a) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            simp only [Finset.sum_mul, Finset.mul_sum]
    let ψ_diff : (V → ℝ) → ℝ := fun s =>
      (∑ v : V, V_w v * s v) + max (m / 2 - ∑ v : V, V_w v * s v) 0 - m / 2
    have hψ_nn : ∀ s : V → ℝ, 0 ≤ ψ_diff s := fun s => by
      dsimp [ψ_diff]; linarith [le_max_left (m / 2 - ∑ v : V, V_w v * s v) 0]
    have hdiff_nn :
        0 ≤ ∑ x : V, π x * (2 * twoCopyMean J h
          (fun p => pqQ p.1 p.2 x * pqQ p.1 p.2 a * ψ_diff (pqP p.1 p.2))) :=
      Finset.sum_nonneg fun x _ =>
        mul_nonneg (hπ x) (mul_nonneg zero_le_two (hpart1 x a ψ_diff hψ_nn))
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
      unfold twoCopyMean; dsimp only
      simp_rw [← mul_div_assoc, ← Finset.sum_div]
      rw [← add_div, ← sub_div]; congr 1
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
              rw [← mul_assoc, Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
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
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
            rw [hv_sum]; ring
        _ = _ := by
            rw [Finset.sum_comm]; congr 2
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hcov_eq]; linarith
  exact ⟨hpart1, hpart2, hpart3⟩

/-! #### 2.1 Lattice Cubes, Shells, Fact (c), and Ghost-Graph Realizations -/

lemma card_closedCube_eq (z : Site) (k : ℕ) :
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

lemma mem_closedCube_iff_supDist (z y : Site) (k : ℕ) :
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

lemma card_shell_supDist_le (x : Site) {k : ℕ} (hk : 1 ≤ k) :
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
    push_cast; rw [hk1]; ring
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  calc (((closedCube x k).filter fun y : Site => supDist y x = k).card : ℝ)
      ≤ (((2 * k + 1) ^ 3 - (2 * (k - 1) + 1) ^ 3 : ℕ) : ℝ) := Nat.cast_le.mpr hcard_nat
    _ = (2 * (k : ℝ) + 1) ^ 3 - (2 * (k : ℝ) - 1) ^ 3 := hcast
    _ = 24 * (k : ℝ) ^ 2 + 2 := by ring
    _ ≤ 26 * (k : ℝ) ^ 2 := by nlinarith

/-- **Section A.2 Fact (c) (`LowTemp` Lemma 3.1 weighted covariance & variance bound for all `L ≥ 1`):** -/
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
  obtain ⟨_, C_A, _, hC_A, _, hA_ratio⟩ :=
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
    have hLr_le_M : L * (r : ℝ) ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hM_le_2Lr : (M : ℝ) ≤ 2 * (L * (r : ℝ)) := by
      dsimp [M]; rw [Nat.cast_max]
      refine max_le (by nlinarith) ?_
      have hceil_lt : (⌈L * (r : ℝ)⌉₊ : ℝ) < L * (r : ℝ) + 1 := Nat.ceil_lt_add_one hLr_pos.le
      have h1_le_Lr : 1 ≤ L * (r : ℝ) := by
        have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        nlinarith
      linarith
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
        intro A B; rw [← Finset.sum_union_inter]
        linarith [Finset.sum_nonneg (s := A ∩ B) fun y _ => mul_nonneg (hV_nn y) (hT_nn x y)]
      linarith [h_u_nn S0 (S1 ∪ (S2 ∪ S3)), h_u_nn S1 (S2 ∪ S3), h_u_nn S2 S3]
    have hplusPair_le1 : ∀ u w : Site, plusPair β u w ≤ 1 := fun u w => by
      unfold plusPair plusExpect
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun σ => ?_)).trans_eq ?_
      · rw [Real.norm_eq_abs]; cases σ u <;> cases σ w <;> norm_num [spin]
      · simp [probReal_univ]
    have htrunc_le1 : ∀ u w : Site, truncPair β u w ≤ 1 := fun u w => by
      unfold truncPair; linarith [hplusPair_le1 u w, sq_nonneg (spontMag β)]
    have hS0_le : ∑ y ∈ S0, V y * truncPair β x y ≤
        (D_dens * (C_A / criticalA 1)) * criticalA r / L := by
      have hS0_sub : S0 ⊆ {x} := by
        intro y hy
        have hd0 : supDist y x = 0 := (Finset.mem_filter.mp hy).2
        rw [Finset.mem_singleton]; funext i
        have hi : ((y - x) i).natAbs ≤ 0 :=
          (Finset.le_sup (f := fun j : Fin 3 => ((y - x) j).natAbs) (Finset.mem_univ i)).trans hd0.le
        have hsub : y i - x i = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hi)
        omega
      by_cases hxS : x ∈ S
      · calc ∑ y ∈ S0, V y * truncPair β x y
            ≤ ∑ _y ∈ ({x} : Finset Site), (D_dens / (L * (r : ℝ)) ^ 3) * 1 := by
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
          exact hxS ((Finset.mem_singleton.mp (hS0_sub hy)) ▸ (Finset.mem_filter.mp hy).1)
        rw [hS0_empty, Finset.sum_empty]; positivity
    have hS1_le : ∑ y ∈ S1, V y * truncPair β x y ≤
        (26 * C_G * C_A * D_dens) * criticalA r / L := by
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
            (closedCube x k).filter (fun y => supDist y x = k) := fun y hy =>
          Finset.mem_filter.mpr
            ⟨(mem_closedCube_iff_supDist x y k).mpr (Finset.mem_filter.mp hy).2.le,
              (Finset.mem_filter.mp hy).2⟩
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
            unfold truncPair; linarith [htr, sq_nonneg (spontMag β)]
          have hG_yx := (hGβ (y - x) hyx_ne).2
          have hnorm_yx : supNorm (y - x) = k := hdist
          rw [hnorm_yx, Nat.min_eq_left (hkr.le.trans hrN)] at hG_yx
          have hA_kr := (div_le_iff₀ hAr_pos).mp (hA_ratio k r hk1 hkr.le).2
          have hT_ub : truncPair β x y ≤ C_G * C_A * ((r : ℝ) / (k : ℝ)) ^ pPlus * criticalA r := by
            calc truncPair β x y ≤ C_G * criticalA k := hT_le_G.trans hG_yx
              _ ≤ C_G * (C_A * ((r : ℝ) / (k : ℝ)) ^ pPlus * criticalA r) :=
                  mul_le_mul_of_nonneg_left hA_kr hC_G.le
              _ = _ := by ring
          exact mul_le_mul (hV_dens y hyS) hT_ub (hT_nn x y) (by positivity)
        calc ∑ y ∈ S1.filter (fun y => supDist y x = k), V y * truncPair β x y
            ≤ ∑ _y ∈ S1.filter (fun y => supDist y x = k),
                (D_dens / (L * (r : ℝ)) ^ 3) * (C_G * C_A * ((r : ℝ) / (k : ℝ)) ^ pPlus * criticalA r) :=
              Finset.sum_le_sum hterm_k
          _ ≤ (26 * (k : ℝ) ^ 2) *
                ((D_dens / (L * (r : ℝ)) ^ 3) * (C_G * C_A * ((r : ℝ) / (k : ℝ)) ^ pPlus * criticalA r)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right
                ((Nat.cast_le.mpr (Finset.card_le_card hsub_k)).trans (card_shell_supDist_le x hk1))
                (by positivity)
          _ = (D_dens / (L * (r : ℝ)) ^ 3) * (26 * C_G * C_A * criticalA r) *
                ((r : ℝ) ^ pPlus * (k : ℝ) ^ (2 - pPlus)) := by
              rw [Real.div_rpow hr_pos.le hk_pos.le, div_eq_mul_inv ((r : ℝ) ^ pPlus),
                ← Real.rpow_neg hk_pos.le]
              have hk2 : (k : ℝ) ^ (2 : ℕ) * (k : ℝ) ^ (-pPlus) = (k : ℝ) ^ (2 - pPlus) := by
                rw [← Real.rpow_natCast, ← Real.rpow_add hk_pos]; congr 1
              calc (26 * (k : ℝ) ^ 2) * ((D_dens / (L * (r : ℝ)) ^ 3) *
                      (C_G * C_A * ((r : ℝ) ^ pPlus * (k : ℝ) ^ (-pPlus)) * criticalA r))
                  = (D_dens / (L * (r : ℝ)) ^ 3) * (26 * C_G * C_A * criticalA r) *
                      ((r : ℝ) ^ pPlus * ((k : ℝ) ^ (2 : ℕ) * (k : ℝ) ^ (-pPlus))) := by ring
                _ = _ := by rw [hk2]
          _ ≤ (D_dens / (L * (r : ℝ)) ^ 3) * (26 * C_G * C_A * criticalA r) *
                ((r : ℝ) ^ pPlus * (r : ℝ) ^ (2 - pPlus)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow hk_pos.le (Nat.cast_le.mpr hkr.le) (by linarith))
                  (by positivity))
                (by positivity)
          _ = (D_dens / (L * (r : ℝ)) ^ 3) * (26 * C_G * C_A * (r : ℝ) ^ 2 * criticalA r) := by
              rw [← Real.rpow_add hr_pos, show pPlus + (2 - pPlus) = ((2 : ℕ) : ℝ) by push_cast; ring,
                Real.rpow_natCast]; ring
      calc ∑ k ∈ Finset.Ico 1 r, ∑ y ∈ S1.filter (fun y => supDist y x = k), V y * truncPair β x y
          ≤ ∑ _k ∈ Finset.Ico 1 r,
              (D_dens / (L * (r : ℝ)) ^ 3) * (26 * C_G * C_A * (r : ℝ) ^ 2 * criticalA r) :=
            Finset.sum_le_sum hshell1
        _ ≤ (r : ℝ) * ((D_dens / (L * (r : ℝ)) ^ 3) * (26 * C_G * C_A * (r : ℝ) ^ 2 * criticalA r)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le r 1
        _ = (26 * C_G * C_A * D_dens) * criticalA r / L ^ 3 := by field_simp [hr_pos.ne', hL_pos.ne']
        _ ≤ (26 * C_G * C_A * D_dens) * criticalA r / L :=
            div_le_div_of_nonneg_left (by positivity) hL_pos hL3_ge_L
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
            (closedCube x k).filter (fun y => supDist y x = k) := fun y hy =>
          Finset.mem_filter.mpr
            ⟨(mem_closedCube_iff_supDist x y k).mpr (Finset.mem_filter.mp hy).2.le,
              (Finset.mem_filter.mp hy).2⟩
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
          _ ≤ (26 * (k : ℝ) ^ 2) *
                ((D_dens / (L * (r : ℝ)) ^ 3) * (C_LT * (r : ℝ) * criticalA r / (k : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right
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
        rw [Nat.card_Icc]; exact_mod_cast (by omega : M + 1 - r ≤ M)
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
            field_simp [hr_pos.ne', hL_pos.ne']; norm_num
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
                fun y _ _ => hV_nn y).trans_eq hV_sum) (by positivity)
        _ = C_LT * criticalA r / L := one_mul _
    calc ∑ y ∈ S, V y * truncPair β x y
        ≤ (D_dens * (C_A / criticalA 1)) * criticalA r / L +
          (26 * C_G * C_A * D_dens) * criticalA r / L +
          (104 * C_LT * D_dens) * criticalA r / L +
          C_LT * criticalA r / L := by linarith [hsplit_S, hS0_le, hS1_le, hS2_le, hS3_le]
      _ = C_D * criticalA r / L := by dsimp [C_D]; ring
  refine ⟨hone_x, ?_⟩
  calc ∑ x ∈ S, ∑ y ∈ S, V x * V y * truncPair β x y
      = ∑ x ∈ S, V x * (∑ y ∈ S, V y * truncPair β x y) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    _ ≤ ∑ x ∈ S, V x * (C_D * criticalA r / L) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hone_x x) (hV_nn x)
    _ = (∑ x ∈ S, V x) * (C_D * criticalA r / L) := (Finset.sum_mul _ _ _).symm
    _ = C_D * criticalA r / L := by rw [hV_sum, one_mul]

/-! #### 2.2 Finite-Box Laws, Critical Pair Translation Invariance, and Ghost Graphs -/

lemma integral_couplingLaw_eq (J_c : Site → Site → ℝ) (Λ : Finset Site) (g : Site → ℝ)
    (G : (Site → Bool) → ℝ) :
    (∫ σ, G σ ∂(couplingLaw J_c Λ g : Measure (Site → Bool))) =
      gibbsMean (fun u v : Λ => J_c u.1 v.1) (fun u : Λ => g u.1) (fun σ => G (extend Λ σ)) := by
  change ∫ σ, G σ ∂(∑ τ : Λ → Bool,
    ENNReal.ofReal (weight (fun u v : Λ => J_c u v) (fun u : Λ => g u) τ /
      partitionFn (fun u v : Λ => J_c u v) (fun u : Λ => g u)) •
    Measure.dirac (extend Λ τ)) = _
  have hZ := partitionFn_pos (fun u v : Λ => J_c u v) (fun u : Λ => g u)
  rw [integral_finsetSum_measure]
  · simp_rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal
      (div_nonneg (weight_pos _ _ _).le hZ.le), smul_eq_mul, div_mul_eq_mul_div,
      ← Finset.sum_div]
    rfl
  · intro τ _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

lemma integral_boxLaw_eq (β : ℝ) (Λ : Finset Site) (g : Site → ℝ)
    (G : (Site → Bool) → ℝ) :
    (∫ σ, G σ ∂(boxLaw β Λ g : Measure (Site → Bool))) = boxExpect β Λ g G :=
  integral_couplingLaw_eq (coupling β) Λ g G

lemma integral_plusBoxLaw_eq (β : ℝ) (Λ : Finset Site) (G : (Site → Bool) → ℝ) :
    (∫ σ, G σ ∂(plusBoxLaw β Λ 0 : Measure (Site → Bool))) = plusBoxExpect β Λ G := by
  unfold plusBoxLaw plusBoxExpect
  rw [integral_boxLaw_eq]
  have h0 : (fun v : Site => (0 : Site → ℝ) v + boundaryField β Λ (fun _ => 1) v) =
      boundaryField β Λ (fun _ => 1) := funext fun _ => zero_add _
  rw [h0]

lemma continuous_spin_at (y : Site) : Continuous (fun σ : Site → Bool => spin (σ y)) :=
  (continuous_of_discreteTopology (f := spin)).comp (continuous_apply y)

lemma abs_spin_eq_one (b : Bool) : |spin b| = 1 := by
  cases b <;> norm_num [spin]

lemma plusExpect_spin_eq_spontMag {β : ℝ}
    (htrans : ∀ z : Site,
      (plusState β : Measure (Site → Bool)).map (fun σ y => σ (y + z)) =
        (plusState β : Measure (Site → Bool)))
    (x : Site) :
    plusExpect β (fun σ => spin (σ x)) = spontMag β := by
  unfold plusExpect spontMag
  dsimp [plusExpect]
  conv_rhs => rw [← htrans x]
  have hcont_shift : Continuous (fun (σ : Site → Bool) (y : Site) => σ (y + x)) :=
    continuous_pi fun y => continuous_apply (y + x)
  rw [integral_map hcont_shift.aemeasurable (continuous_spin_at 0).aestronglyMeasurable]
  simp only [zero_add]

/-- Antitonicity of plus-boundary pair and single-spin expectations under `U ⊆ Λ` when all
neighbors of `U` lie inside `Λ`. -/
theorem plusBox_pair_and_mean_antitone
    {β : ℝ} (hβ : 0 ≤ β) {U Λ : Finset Site} (hUΛ : U ⊆ Λ)
    (hnb : ∀ q ∈ U, neighbours q ⊆ Λ) :
    (∀ x ∈ U, ∀ y ∈ U,
      plusBoxExpect β Λ (fun τ => spin (τ x) * spin (τ y)) ≤
        plusBoxExpect β U (fun τ => spin (τ x) * spin (τ y))) ∧
    (∀ w ∈ U,
      0 ≤ boxMean β Λ (boundaryField β Λ (fun _ => 1)) w ∧
      boxMean β Λ (boundaryField β Λ (fun _ => 1)) w ≤
        boxMean β U (boundaryField β U (fun _ => 1)) w) := by
  classical
  let emb : U ≃ {a : Λ // a.1 ∈ U} :=
    { toFun := fun q => ⟨⟨q.1, hUΛ q.2⟩, q.2⟩
      invFun := fun a => ⟨a.1.1, a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hJ_symm : ∀ a b : Λ, coupling β a.1 b.1 = coupling β b.1 a.1 := fun a b => by
    have hadj : Adjacent a.1 b.1 ↔ Adjacent b.1 a.1 := by
      unfold Adjacent
      have : (∑ i : Fin 3, |a.1 i - b.1 i|) = ∑ i : Fin 3, |b.1 i - a.1 i| :=
        Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
      rw [this]
    unfold coupling
    by_cases h : Adjacent a.1 b.1
    · have h' : Adjacent b.1 a.1 := hadj.mp h
      simp only [h, h', ↓reduceIte]
    · have h' : ¬ Adjacent b.1 a.1 := fun hb => h (hadj.mpr hb)
      simp only [h, h', ↓reduceIte]
  have hJ_in_nn : ∀ u1 u2 : {a : Λ // a.1 ∈ U}, 0 ≤ coupling β u1.1.1 u2.1.1 := fun u1 u2 => by
    unfold coupling; split_ifs; exact hβ; exact le_rfl
  let g_plus_U : {a : Λ // a.1 ∈ U} → ℝ := fun a => boundaryField β U (fun _ => 1) a.1.1
  have hind_abs : ∀ (η : {a : Λ // ¬ (a.1 ∈ U)} → Bool) (a : {a : Λ // a.1 ∈ U}),
      |inducedField (fun q : Λ => q.1 ∈ U) (fun u1 u2 : Λ => coupling β u1.1 u2.1)
        (fun u1 : Λ => boundaryField β Λ (fun _ => 1) u1.1) η a| ≤ g_plus_U a := by
    intro η a
    have hbf0 : boundaryField β Λ (fun _ => 1) a.1.1 = 0 := by
      unfold boundaryField
      have hempty : neighbours a.1.1 \ Λ = ∅ :=
        Finset.sdiff_eq_empty_iff_subset.mpr (hnb a.1.1 a.2)
      rw [hempty, Finset.sum_empty, mul_zero]
    unfold inducedField
    dsimp only
    rw [hbf0, zero_add]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    dsimp [g_plus_U]
    unfold boundaryField
    rw [Finset.mul_sum]
    have h1 : (∑ q : {q : Λ // ¬ (q.1 ∈ U)}, |coupling β a.1.1 q.1.1 * spin (η q)|) =
        ∑ q ∈ Finset.univ.filter (fun q : {q : Λ // ¬ (q.1 ∈ U)} => Adjacent a.1.1 q.1.1),
          β * 1 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hs1 : |spin (η q)| = 1 := abs_spin_eq_one (η q)
      rw [abs_mul, hs1, mul_one]
      unfold coupling
      split_ifs
      · rw [abs_of_nonneg hβ, mul_one]
      · simp
    rw [h1]
    refine le_of_eq (Finset.sum_bij
      (fun (q : {q : Λ // ¬ (q.1 ∈ U)}) _ => q.1.1)
      (fun q hq => Finset.mem_sdiff.mpr
        ⟨(AppA1Local261GProof.mem_neighbours_iff_adjacent _ _).mpr
          (Finset.mem_filter.mp hq).2, q.2⟩)
      (fun q₁ _ q₂ _ heq => Subtype.ext (Subtype.ext heq))
      (fun y' hy' => by
        obtain ⟨hy'_nb, hy'_notU⟩ := Finset.mem_sdiff.mp hy'
        have hadj := (AppA1Local261GProof.mem_neighbours_iff_adjacent _ _).mp hy'_nb
        have hy'_Λ : y' ∈ Λ := hnb a.1.1 a.2 hy'_nb
        exact ⟨⟨⟨y', hy'_Λ⟩, hy'_notU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩)
      (fun _ _ => rfl))
  constructor
  · intro x hxU y hyU
    have hxΛ : x ∈ Λ := hUΛ hxU
    have hyΛ : y ∈ Λ := hUΛ hyU
    unfold plusBoxExpect boxExpect
    have hrew :
        (fun σ : Λ → Bool => spin (extend Λ σ x) * spin (extend Λ σ y)) =
        (fun σ => (fun ξ : {a : Λ // a.1 ∈ U} → Bool =>
          spin (ξ (emb ⟨x, hxU⟩)) * spin (ξ (emb ⟨y, hyU⟩))) (fun a => σ a.1)) := by
      funext σ; dsimp [emb]; simp [extend, hxΛ, hyΛ]
    rw [hrew]
    refine gibbsMean_le_of_conditional (fun q : Λ => q.1 ∈ U)
      (fun u1 u2 : Λ => coupling β u1.1 u2.1) hJ_symm
      (fun u1 : Λ => boundaryField β Λ (fun _ => 1) u1.1)
      (fun ξ : {a : Λ // a.1 ∈ U} → Bool =>
        spin (ξ (emb ⟨x, hxU⟩)) * spin (ξ (emb ⟨y, hyU⟩)))
      (gibbsMean (fun u v : U => coupling β u.1 v.1)
        (fun u : U => boundaryField β U (fun _ => 1) u.1)
        (fun σ => spin (extend U σ x) * spin (extend U σ y))) fun η => ?_
    have hgin := (ginibre_abs_one_two_three_le _ hJ_in_nn g_plus_U _ (hind_abs η)
      (emb ⟨x, hxU⟩) (emb ⟨y, hyU⟩) (emb ⟨x, hxU⟩)).2.1
    have hrel := gibbsMean_relabel emb
      (fun a b : U => coupling β a.1 b.1)
      (fun u1 u2 : {a : Λ // a.1 ∈ U} => coupling β u1.1.1 u2.1.1)
      (fun a : U => boundaryField β U (fun _ => 1) a.1)
      g_plus_U (fun _ _ => rfl) (fun _ => rfl)
      (fun ξ : {a : Λ // a.1 ∈ U} → Bool =>
        spin (ξ (emb ⟨x, hxU⟩)) * spin (ξ (emb ⟨y, hyU⟩)))
    have hobs_U :
        gibbsMean (fun a b : U => coupling β a.1 b.1)
          (fun a : U => boundaryField β U (fun _ => 1) a.1)
          (fun σ => spin (extend U σ x) * spin (extend U σ y)) =
        gibbsMean (fun a b : U => coupling β a.1 b.1)
          (fun a : U => boundaryField β U (fun _ => 1) a.1)
          (fun σ => spin (σ ⟨x, hxU⟩) * spin (σ ⟨y, hyU⟩)) := by
      congr 1; funext σ; simp [extend, hxU, hyU]
    rw [hobs_U]
    have hrel' :
        gibbsMean (fun a b : U => coupling β a.1 b.1)
          (fun a : U => boundaryField β U (fun _ => 1) a.1)
          (fun σ => spin (σ ⟨x, hxU⟩) * spin (σ ⟨y, hyU⟩)) =
        gibbsMean (fun u1 u2 : {a : Λ // a.1 ∈ U} => coupling β u1.1.1 u2.1.1)
          g_plus_U
          (fun ξ => spin (ξ (emb ⟨x, hxU⟩)) * spin (ξ (emb ⟨y, hyU⟩))) := by
      simpa only [Equiv.symm_apply_apply] using hrel
    rw [hrel']
    exact (le_abs_self _).trans hgin
  · intro w hwU
    have hwΛ : w ∈ Λ := hUΛ hwU
    constructor
    · unfold boxMean boxExpect
      have hsp : (spinProd (Pi.single ⟨w, hwΛ⟩ 1) : (Λ → Bool) → ℝ) =
          (fun σ => spin (extend Λ σ w)) := by
        funext σ; rw [spinProd_single]; simp [extend, hwΛ]
      rw [← hsp]
      exact gibbsMean_spinProd_nonneg
        (fun a b : Λ => coupling β a.1 b.1)
        (fun a b => by unfold coupling; split_ifs; exact hβ; exact le_rfl)
        (fun a : Λ => boundaryField β Λ (fun _ => 1) a.1)
        (fun a => by
          unfold boundaryField
          exact mul_nonneg hβ (Finset.sum_nonneg fun _ _ => zero_le_one))
        _
    · unfold boxMean boxExpect
      have hrew :
          (fun σ : Λ → Bool => spin (extend Λ σ w)) =
          (fun σ => (fun ξ : {a : Λ // a.1 ∈ U} → Bool =>
            spin (ξ (emb ⟨w, hwU⟩))) (fun a => σ a.1)) := by
        funext σ; dsimp [emb]; simp [extend, hwΛ]
      rw [hrew]
      refine gibbsMean_le_of_conditional (fun q : Λ => q.1 ∈ U)
        (fun u1 u2 : Λ => coupling β u1.1 u2.1) hJ_symm
        (fun u1 : Λ => boundaryField β Λ (fun _ => 1) u1.1)
        (fun ξ : {a : Λ // a.1 ∈ U} → Bool => spin (ξ (emb ⟨w, hwU⟩)))
        (gibbsMean (fun u v : U => coupling β u.1 v.1)
          (fun u : U => boundaryField β U (fun _ => 1) u.1)
          (fun σ => spin (extend U σ w))) fun η => ?_
      have hind_le : ∀ a : {a : Λ // a.1 ∈ U},
          inducedField (fun q : Λ => q.1 ∈ U) (fun u1 u2 : Λ => coupling β u1.1 u2.1)
            (fun u1 : Λ => boundaryField β Λ (fun _ => 1) u1.1) η a ≤ g_plus_U a :=
        fun a => (le_abs_self _).trans (hind_abs η a)
      have hmono := spinMean_mono _ hJ_in_nn hind_le (emb ⟨w, hwU⟩)
      have hrel := spinMean_relabel emb
        (fun u1 u2 : U => coupling β u1.1 u2.1)
        (fun u1 u2 : {a : Λ // a.1 ∈ U} => coupling β u1.1.1 u2.1.1)
        (fun u1 : U => boundaryField β U (fun _ => 1) u1.1)
        g_plus_U (fun _ _ => rfl) (fun _ => rfl) ⟨w, hwU⟩
      have hbm_U :
          gibbsMean (fun u1 u2 : U => coupling β u1.1 u2.1)
            (fun u1 : U => boundaryField β U (fun _ => 1) u1.1)
            (fun σ => spin (extend U σ w)) =
          spinMean (fun u1 u2 : U => coupling β u1.1 u2.1)
            (fun u1 : U => boundaryField β U (fun _ => 1) u1.1) ⟨w, hwU⟩ := by
        unfold spinMean; congr 1; funext σ; simp [extend, hwU]
      rw [hbm_U, hrel]
      exact hmono

/-- **Griffiths' second inequality** (`Cov(σ^e₁, σ^e₂) ≥ 0` under nonnegative couplings and fields). -/
lemma gibbsCov_spinProd_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (g : V → ℝ) (hg : ∀ v, 0 ≤ g v)
    (e₁ e₂ : V → ℕ) :
    0 ≤ gibbsCov J g (spinProd e₁) (spinProd e₂) := by
  have habs : ∀ a b : Bool, |spin a * spin b| ≤ 1 := fun a b => by
    cases a <;> cases b <;> norm_num [spin]
  have hpart : ∀ x s : ℝ, 0 ≤ x → |s| ≤ 1 → 0 ≤ x + x * s := fun x s hx hs => by
    have := (abs_le.mp hs).1
    nlinarith
  have hinv : ∀ σ : V → Bool, Function.Involutive (fun (τ : V → Bool) v => σ v == τ v) := by
    intro σ τ; funext v; change (σ v == (σ v == τ v)) = τ v; cases σ v <;> cases τ v <;> rfl
  have hkey : 0 ≤ ∑ σ, ∑ ρ, weight J g σ * weight J g ρ *
      (spinProd e₁ σ * (spinProd e₂ σ - spinProd e₂ ρ)) := by
    have hchange : ∀ σ : V → Bool,
        ∑ ρ, weight J g σ * weight J g ρ * (spinProd e₁ σ * (spinProd e₂ σ - spinProd e₂ ρ)) =
          ∑ τ, (1 - spinProd e₂ τ) *
            (weight (fun u v => J u v + J u v * (spin (τ u) * spin (τ v)))
              (fun v => g v + g v * spin (τ v)) σ * spinProd (e₁ + e₂) σ) := by
      intro σ
      rw [← Equiv.sum_comp (hinv σ).toPerm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      change weight J g σ * weight J g (fun v => σ v == τ v) *
        (spinProd e₁ σ * (spinProd e₂ σ - spinProd e₂ (fun v => σ v == τ v))) = _
      rw [weight_mul_weight_beq, spinProd_beq, spinProd_add]
      ring
    simp only [hchange]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun τ _ => ?_
    rw [← Finset.mul_sum]
    refine mul_nonneg (sub_nonneg.mpr (spinProd_le_one e₂ τ))
      (sum_weight_mul_spinProd_nonneg _ (fun u v => hpart _ _ (hJ u v) (habs _ _)) _
        (fun v => hpart _ _ (hg v) (by cases τ v <;> norm_num [spin])) (e₁ + e₂))
  have hexpand : ∑ σ, ∑ ρ, weight J g σ * weight J g ρ *
      (spinProd e₁ σ * (spinProd e₂ σ - spinProd e₂ ρ)) =
      (∑ σ, weight J g σ * (spinProd e₁ σ * spinProd e₂ σ)) * partitionFn J g -
      (∑ σ, weight J g σ * spinProd e₁ σ) * (∑ ρ, weight J g ρ * spinProd e₂ ρ) := by
    have h1 : (∑ σ, weight J g σ * (spinProd e₁ σ * spinProd e₂ σ)) * partitionFn J g =
        ∑ σ, ∑ ρ, weight J g σ * (spinProd e₁ σ * spinProd e₂ σ) * weight J g ρ := by
      rw [partitionFn, Finset.sum_mul_sum]
    have h2 : (∑ σ, weight J g σ * spinProd e₁ σ) * (∑ ρ, weight J g ρ * spinProd e₂ ρ) =
        ∑ σ, ∑ ρ, (weight J g σ * spinProd e₁ σ) * (weight J g ρ * spinProd e₂ ρ) :=
      Finset.sum_mul_sum _ _ _ _
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  rw [hexpand] at hkey
  unfold gibbsCov gibbsMean
  have hZ := partitionFn_pos J g
  rw [div_mul_div_comm, sub_nonneg,
    ← mul_div_mul_right (∑ σ, weight J g σ * (spinProd e₁ σ * spinProd e₂ σ)) (partitionFn J g) hZ.ne']
  exact div_le_div_of_nonneg_right (sub_nonneg.mp hkey) (mul_nonneg hZ.le hZ.le)

/-- Spin-flip identity for `gibbsMean` over an abstract finite vertex type `V`. -/
lemma gibbsMean_neg_field_flip {V : Type*} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (g : V → ℝ) (F : (V → Bool) → ℝ) :
    gibbsMean J (fun v => -g v) F = gibbsMean J g (fun σ => F (fun v => !σ v)) := by
  have hflip : Function.Involutive (fun (σ : V → Bool) v => !σ v) := fun σ => by
    funext v; simp
  have hnum : ∑ σ : V → Bool, weight J (fun v => -g v) σ * F σ =
      ∑ σ : V → Bool, weight J g σ * F (fun v => !σ v) := by
    rw [← Equiv.sum_comp hflip.toPerm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change weight J (fun v => -g v) (fun v => !σ v) * F (fun v => !σ v) = _
    rw [weight_flip]
  have hden : partitionFn J (fun v => -g v) = partitionFn J g := by
    unfold partitionFn
    rw [← Equiv.sum_comp hflip.toPerm]
    exact Finset.sum_congr rfl fun σ _ => weight_flip J g σ
  unfold gibbsMean
  rw [hnum, hden]

lemma gibbsMean_zero_field_flip {V : Type*} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (F : (V → Bool) → ℝ) :
    gibbsMean J (fun _ => 0) (fun σ => F (fun v => !σ v)) = gibbsMean J (fun _ => 0) F := by
  have h := (gibbsMean_neg_field_flip J (fun _ => (0 : ℝ)) F).symm
  simpa only [neg_zero] using h

lemma gibbsMean_zero_field_odd {V : Type*} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (F : (V → Bool) → ℝ) (hodd : ∀ σ, F (fun v => !σ v) = -F σ) :
    gibbsMean J (fun _ => 0) F = 0 := by
  have h1 := gibbsMean_zero_field_flip J F
  simp_rw [hodd] at h1
  have hneg : gibbsMean J (fun _ => 0) (fun σ => -F σ) = -gibbsMean J (fun _ => 0) F := by
    have := gibbsMean_const_mul J (fun _ => 0) (-1) F
    simpa using this
  linarith

/-- Zero-field free-box pair correlation is monotone under `U ⊆ Λ` for `0 ≤ β` (Griffiths II). -/
lemma freeBox_pair_mono {β : ℝ} (hβ : 0 ≤ β) {U Λ : Finset Site} (hUΛ : U ⊆ Λ)
    {x y : Site} (hx : x ∈ U) (hy : y ∈ U) :
    boxExpect β U 0 (fun σ => spin (σ x) * spin (σ y)) ≤
      boxExpect β Λ 0 (fun σ => spin (σ x) * spin (σ y)) := by
  classical
  have hxΛ : x ∈ Λ := hUΛ hx
  have hyΛ : y ∈ Λ := hUΛ hy
  let J_U : Λ → Λ → ℝ := fun a b => if a.1 ∈ U ∧ b.1 ∈ U then coupling β a.1 b.1 else 0
  let J_Λ : Λ → Λ → ℝ := fun a b => coupling β a.1 b.1
  have hJU_nn : ∀ a b : Λ, 0 ≤ J_U a b := fun a b => by
    dsimp [J_U]; split_ifs
    · unfold coupling; split_ifs; exact hβ; exact le_rfl
    · exact le_rfl
  have hJU_le : ∀ a b : Λ, J_U a b ≤ J_Λ a b := fun a b => by
    dsimp [J_U, J_Λ]; split_ifs
    · exact le_rfl
    · unfold coupling; split_ifs; exact hβ; exact le_rfl
  have hmono := gibbsMean_spinProd_mono J_U J_Λ hJU_nn hJU_le
    (fun _ : Λ => (0 : ℝ)) (fun _ : Λ => (0 : ℝ))
    (fun _ => le_rfl) (fun _ => le_rfl)
    (Pi.single ⟨x, hxΛ⟩ 1 + Pi.single ⟨y, hyΛ⟩ 1)
  have hsp : (spinProd (Pi.single ⟨x, hxΛ⟩ 1 + Pi.single ⟨y, hyΛ⟩ 1) : (Λ → Bool) → ℝ) =
      (fun σ => spin (σ ⟨x, hxΛ⟩) * spin (σ ⟨y, hyΛ⟩)) := by
    funext σ; rw [spinProd_add, spinProd_single, spinProd_single]
  rw [hsp] at hmono
  have hrhs : gibbsMean J_Λ (fun _ => 0) (fun σ => spin (σ ⟨x, hxΛ⟩) * spin (σ ⟨y, hyΛ⟩)) =
      boxExpect β Λ 0 (fun σ => spin (σ x) * spin (σ y)) := by
    unfold boxExpect
    congr 1
    funext σ; simp [extend, hxΛ, hyΛ]
  have hlhs : gibbsMean J_U (fun _ => 0) (fun σ => spin (σ ⟨x, hxΛ⟩) * spin (σ ⟨y, hyΛ⟩)) =
      boxExpect β U 0 (fun σ => spin (σ x) * spin (σ y)) := by
    let p : Λ → Prop := fun a => a.1 ∈ U
    let emb : U ≃ {a : Λ // p a} :=
      { toFun := fun q => ⟨⟨q.1, hUΛ q.2⟩, q.2⟩
        invFun := fun a => ⟨a.1.1, a.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let join : ({a : Λ // p a} → Bool) × ({a : Λ // ¬ p a} → Bool) ≃ (Λ → Bool) :=
      { toFun := fun ⟨ξ, η⟩ a => if ha : p a then ξ ⟨a, ha⟩ else η ⟨a, ha⟩
        invFun := fun σ => (fun a => σ a.1, fun a => σ a.1)
        left_inv := fun ⟨ξ, η⟩ => by
          ext a
          · dsimp only; simp [a.2]
          · dsimp only; simp [a.2]
        right_inv := fun σ => by
          funext a; dsimp only; split_ifs <;> rfl }
    have hw_join : ∀ (ξ : {a : Λ // p a} → Bool) (η : {a : Λ // ¬ p a} → Bool),
        weight J_U (fun _ => 0) (join (ξ, η)) =
        weight (fun a b : {a : Λ // p a} => coupling β a.1.1 b.1.1) (fun _ => 0) ξ := by
      intro ξ η
      rw [weight, weight]
      congr 1
      unfold interaction
      simp only [zero_mul, Finset.sum_const_zero, add_zero]
      congr 1
      have hsplit : ∀ f : Λ → ℝ,
          ∑ a : Λ, f a = (∑ a : {a : Λ // p a}, f a.1) + (∑ a : {a : Λ // ¬ p a}, f a.1) :=
        fun f => (Fintype.sum_subtype_add_sum_subtype p f).symm
      rw [hsplit]
      have hnot_outer : (∑ a : {a : Λ // ¬ p a}, ∑ b : Λ,
          J_U a.1 b * (spin (join (ξ, η) a.1) * spin (join (ξ, η) b))) = 0 :=
        Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
          have : ¬ (a.1.1 ∈ U ∧ b.1 ∈ U) := fun h => a.2 h.1
          simp [J_U, this]
      rw [hnot_outer, add_zero]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hsplit]
      have hnot_inner : (∑ b : {b : Λ // ¬ p b},
          J_U a.1 b.1 * (spin (join (ξ, η) a.1) * spin (join (ξ, η) b.1))) = 0 :=
        Finset.sum_eq_zero fun b _ => by
          have : ¬ (a.1.1 ∈ U ∧ b.1.1 ∈ U) := fun h => b.2 h.2
          simp [J_U, this]
      rw [hnot_inner, add_zero]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hab : a.1.1 ∈ U ∧ b.1.1 ∈ U := ⟨a.2, b.2⟩
      dsimp [J_U, join]
      simp [hab, a.2, b.2]
    have hcard_pos : (0 : ℝ) < (Fintype.card ({a : Λ // ¬ p a} → Bool) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hgm :
        gibbsMean J_U (fun _ => 0) (fun σ => spin (σ ⟨x, hxΛ⟩) * spin (σ ⟨y, hyΛ⟩)) =
        gibbsMean (fun a b : {a : Λ // p a} => coupling β a.1.1 b.1.1) (fun _ => 0)
          (fun ξ => spin (ξ ⟨⟨x, hxΛ⟩, hx⟩) * spin (ξ ⟨⟨y, hyΛ⟩, hy⟩)) := by
      unfold gibbsMean partitionFn
      rw [← Equiv.sum_comp join, ← Equiv.sum_comp join,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hobs_join : ∀ (ξ : {a : Λ // p a} → Bool) (η : {a : Λ // ¬ p a} → Bool),
          spin (join (ξ, η) ⟨x, hxΛ⟩) * spin (join (ξ, η) ⟨y, hyΛ⟩) =
          spin (ξ ⟨⟨x, hxΛ⟩, hx⟩) * spin (ξ ⟨⟨y, hyΛ⟩, hy⟩) := fun ξ η => by
        dsimp [join, p]; simp only [hx, hy, ↓reduceDIte]
      simp_rw [hw_join, hobs_join, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum]
      exact mul_div_mul_left _ _ hcard_pos.ne'
    rw [hgm]
    have hrel := gibbsMean_relabel emb
      (fun a b : U => coupling β a.1 b.1)
      (fun a b : {a : Λ // p a} => coupling β a.1.1 b.1.1)
      (fun _ : U => (0 : ℝ)) (fun _ : {a : Λ // p a} => (0 : ℝ))
      (fun _ _ => rfl) (fun _ => rfl)
      (fun ξ => spin (ξ (emb ⟨x, hx⟩)) * spin (ξ (emb ⟨y, hy⟩)))
    have hrel' :
        gibbsMean (fun a b : U => coupling β a.1 b.1) (fun _ => 0)
          (fun σ => spin (σ ⟨x, hx⟩) * spin (σ ⟨y, hy⟩)) =
        gibbsMean (fun a b : {a : Λ // p a} => coupling β a.1.1 b.1.1) (fun _ => 0)
          (fun ξ => spin (ξ (emb ⟨x, hx⟩)) * spin (ξ (emb ⟨y, hy⟩))) := by
      simpa only [Equiv.symm_apply_apply] using hrel
    dsimp [emb] at hrel'
    rw [← hrel']
    unfold boxExpect
    congr 1
    funext σ; simp [extend, hx, hy]
  rw [← hlhs, ← hrhs]
  exact hmono

/-- Translation invariance of zero-field free-box pair expectations between `cube m` and
`closedCube x m`. -/
lemma freeBox_pair_translate (β : ℝ) (x y : Site) (m : ℕ)
    (hyx : y - x ∈ cube m) :
    boxExpect β (closedCube x m) 0 (fun σ => spin (σ x) * spin (σ y)) =
      boxExpect β (cube m) 0 (fun σ => spin (σ 0) * spin (σ (y - x))) := by
  have h0 : (0 : Site) ∈ cube m := by
    simp [cube, Fintype.mem_piFinset, Finset.mem_Icc]
  have hmem_iff : ∀ u : Site, u ∈ cube m ↔ u + x ∈ closedCube x m := fun u => by
    simp only [cube, closedCube, Fintype.mem_piFinset, Finset.mem_Icc, Pi.add_apply]
    exact ⟨fun h i => ⟨by linarith [(h i).1], by linarith [(h i).2]⟩,
      fun h i => ⟨by linarith [(h i).1], by linarith [(h i).2]⟩⟩
  have hmem_sub : ∀ w : Site, w ∈ closedCube x m → w - x ∈ cube m := fun w hw => by
    refine (hmem_iff (w - x)).mpr ?_
    simpa only [sub_add_cancel] using hw
  let sh : cube m ≃ closedCube x m :=
    { toFun := fun u => ⟨u.1 + x, (hmem_iff u.1).mp u.2⟩
      invFun := fun w => ⟨w.1 - x, hmem_sub w.1 w.2⟩
      left_inv := fun u => Subtype.ext (add_sub_cancel_right u.1 x)
      right_inv := fun w => Subtype.ext (sub_add_cancel w.1 x) }
  have hx_in : x ∈ closedCube x m := by
    have := (hmem_iff 0).mp h0; simpa only [zero_add] using this
  have hy_in : y ∈ closedCube x m := by
    have := (hmem_iff (y - x)).mp hyx; simpa only [sub_add_cancel] using this
  have hJ_sh : ∀ u v : cube m,
      coupling β u.1 v.1 = coupling β (sh u).1 (sh v).1 := fun u v => by
    dsimp [sh]; unfold coupling Adjacent
    have hdiff : ∀ i : Fin 3, |(u.1 + x) i - (v.1 + x) i| = |u.1 i - v.1 i| := fun i => by
      simp only [Pi.add_apply]; ring_nf
    simp_rw [hdiff]; rfl
  have hrel := gibbsMean_relabel sh
    (fun u v : cube m => coupling β u.1 v.1)
    (fun a b : closedCube x m => coupling β a.1 b.1)
    (fun _ : cube m => (0 : ℝ)) (fun _ : closedCube x m => (0 : ℝ))
    hJ_sh (fun _ => rfl)
    (fun ξ => spin (ξ ⟨x, hx_in⟩) * spin (ξ ⟨y, hy_in⟩))
  unfold boxExpect
  have hlhs :
      gibbsMean (fun a b : closedCube x m => coupling β a.1 b.1) (fun _ => 0)
        (fun ξ => spin (extend (closedCube x m) ξ x) * spin (extend (closedCube x m) ξ y)) =
      gibbsMean (fun a b : closedCube x m => coupling β a.1 b.1) (fun _ => 0)
        (fun ξ => spin (ξ ⟨x, hx_in⟩) * spin (ξ ⟨y, hy_in⟩)) := by
    congr 1; funext ξ; simp [extend, hx_in, hy_in]
  have hrhs :
      gibbsMean (fun u v : cube m => coupling β u.1 v.1) (fun _ => 0)
        (fun σ => spin (extend (cube m) σ 0) * spin (extend (cube m) σ (y - x))) =
      gibbsMean (fun u v : cube m => coupling β u.1 v.1) (fun _ => 0)
        (fun σ => spin (σ (sh.symm ⟨x, hx_in⟩)) * spin (σ (sh.symm ⟨y, hy_in⟩))) := by
    congr 1; funext σ
    have hs0 : sh.symm ⟨x, hx_in⟩ = ⟨0, h0⟩ := Subtype.ext (sub_self x)
    have hsy : sh.symm ⟨y, hy_in⟩ = ⟨y - x, hyx⟩ := rfl
    rw [hs0, hsy]; simp [extend, h0, hyx]
  change gibbsMean (fun a b : closedCube x m => coupling β a.1 b.1) (fun _ => 0)
      (fun ξ => spin (extend (closedCube x m) ξ x) * spin (extend (closedCube x m) ξ y)) =
    gibbsMean (fun u v : cube m => coupling β u.1 v.1) (fun _ => 0)
      (fun σ => spin (extend (cube m) σ 0) * spin (extend (cube m) σ (y - x)))
  rw [hlhs, hrhs, hrel]

/-- `criticalPair x x = 1` for every site `x : Site`. -/
theorem criticalPair_self_eq_one (x : Site) : criticalPair x x = 1 := by
  unfold criticalPair criticalCorr stateCorr
  have h1 : (fun n : ℕ => boxExpect criticalCoupling (cube n) 0
      (fun σ => ∏ i : Fin 2, spin (σ (![x, x] i)))) = fun _ => (1 : ℝ) := by
    funext n
    have hprod : (fun σ : Site → Bool => ∏ i : Fin 2, spin (σ (![x, x] i))) = fun _ => 1 := by
      funext σ
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact spin_mul_self (σ x)
    rw [hprod]
    exact gibbsMean_const _ _ 1
  rw [h1]
  exact tendsto_const_nhds.limUnder_eq

/-- Convergence, nonnegativity, and translation invariance of `criticalPair`:
`0 ≤ criticalPair x y` and `criticalPair x y = criticalPair 0 (y - x)`. -/
theorem criticalPair_eq_sub {Δ E : ℝ} (hcrit : CriticalTheoryInputs Δ E) (x y : Site) :
    0 ≤ criticalPair x y ∧ criticalPair x y = criticalPair 0 (y - x) := by
  have hβc_nn : 0 ≤ criticalCoupling := criticalCoupling_nonneg
  have htend : ∀ a b : Site,
      Tendsto (fun n : ℕ => boxExpect criticalCoupling (cube n) 0
        (fun σ => spin (σ a) * spin (σ b))) atTop (𝓝 (criticalPair a b)) := by
    intro a b
    have hcont : Continuous (fun σ : Site → Bool => spin (σ a) * spin (σ b)) :=
      (continuous_spin_at a).mul (continuous_spin_at b)
    have hbdd : ∀ σ : Site → Bool, |spin (σ a) * spin (σ b)| ≤ 1 := fun σ => by
      rw [abs_mul, abs_spin_eq_one, abs_spin_eq_one, mul_one]
    have ht := tendsto_integral_of_bounded hcrit.critical_state_exists hcont hbdd
    simp_rw [integral_boxLaw_eq] at ht
    have hprod : (fun σ : Site → Bool => ∏ i : Fin 2, spin (σ (![a, b] i))) =
        (fun σ : Site → Bool => spin (σ a) * spin (σ b)) := by
      funext σ; simp [Fin.prod_univ_two]
    have hlim : criticalPair a b =
        ∫ σ, spin (σ a) * spin (σ b) ∂(fieldState criticalCoupling 0 : Measure (Site → Bool)) := by
      unfold criticalPair criticalCorr stateCorr
      simp_rw [hprod]
      exact ht.limUnder_eq
    rwa [hlim]
  have hnn : 0 ≤ criticalPair x y := by
    have hmem_ev : ∀ᶠ n : ℕ in atTop, x ∈ cube n ∧ y ∈ cube n := by
      let N₀ := max (supNorm x) (supNorm y)
      refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn => ?_⟩
      have hcube_eq : cube n = closedCube 0 n := by unfold cube closedCube; simp
      rw [hcube_eq]
      exact ⟨(mem_closedCube_iff_supDist 0 x n).mpr
          (by simpa [supDist] using (le_max_left _ _).trans hn),
        (mem_closedCube_iff_supDist 0 y n).mpr
          (by simpa [supDist] using (le_max_right _ _).trans hn)⟩
    refine ge_of_tendsto (htend x y) ?_
    filter_upwards [hmem_ev] with n ⟨hx, hy⟩
    unfold boxExpect
    have hsp : (spinProd (Pi.single ⟨x, hx⟩ 1 + Pi.single ⟨y, hy⟩ 1) : (cube n → Bool) → ℝ) =
        (fun σ => spin (extend (cube n) σ x) * spin (extend (cube n) σ y)) := by
      funext σ; rw [spinProd_add, spinProd_single, spinProd_single]; simp [extend, hx, hy]
    rw [← hsp]
    exact gibbsMean_spinProd_nonneg
      (fun u v : cube n => coupling criticalCoupling u.1 v.1)
      (fun u v => by unfold coupling; split_ifs; exact hβc_nn; exact le_rfl)
      (fun _ => 0) (fun _ => le_rfl) _
  refine ⟨hnn, ?_⟩
  let k : ℕ := supNorm x
  let N₁ : ℕ := max (supNorm (y - x)) (max (supNorm x) (supNorm y))
  have hcube_eq : ∀ m : ℕ, cube m = closedCube 0 m := fun m => by unfold cube closedCube; simp
  have hsub1 : ∀ n : ℕ, cube n ⊆ closedCube x (n + k) := fun n u hu => by
    rw [hcube_eq] at hu
    have hu0 : supNorm u ≤ n := by simpa [supDist] using (mem_closedCube_iff_supDist 0 u n).mp hu
    refine (mem_closedCube_iff_supDist x u (n + k)).mpr ?_
    unfold supDist supNorm
    refine Finset.sup_le fun i _ => ?_
    have h1 : (u i).natAbs ≤ n :=
      (Finset.le_sup (f := fun j : Fin 3 => (u j).natAbs) (Finset.mem_univ i)).trans hu0
    have h2 : (x i).natAbs ≤ k :=
      Finset.le_sup (f := fun j : Fin 3 => (x j).natAbs) (Finset.mem_univ i)
    have htri : ((u - x) i).natAbs ≤ (u i).natAbs + (x i).natAbs := by
      have : (u - x) i = u i + (-x i) := sub_eq_add_neg _ _
      rw [this]
      exact (Int.natAbs_add_le _ _).trans (by simp)
    omega
  have hsub2 : ∀ m : ℕ, closedCube x m ⊆ cube (m + k) := fun m u hu => by
    rw [hcube_eq]
    have hux : supDist u x ≤ m := (mem_closedCube_iff_supDist x u m).mp hu
    refine (mem_closedCube_iff_supDist 0 u (m + k)).mpr ?_
    unfold supDist supNorm
    refine Finset.sup_le fun i _ => ?_
    have h1 : ((u - x) i).natAbs ≤ m :=
      (Finset.le_sup (f := fun j : Fin 3 => ((u - x) j).natAbs) (Finset.mem_univ i)).trans hux
    have h2 : (x i).natAbs ≤ k :=
      Finset.le_sup (f := fun j : Fin 3 => (x j).natAbs) (Finset.mem_univ i)
    have htri : ((u - 0) i).natAbs ≤ ((u - x) i).natAbs + (x i).natAbs := by
      have : (u - 0) i = (u - x) i + x i := by simp
      rw [this]; exact Int.natAbs_add_le _ _
    omega
  have ht_xy_shift1 : Tendsto (fun n : ℕ => boxExpect criticalCoupling (cube (n + 2 * k)) 0
      (fun σ => spin (σ x) * spin (σ y))) atTop (𝓝 (criticalPair x y)) :=
    (htend x y).comp (tendsto_add_atTop_nat (2 * k))
  have ht_0_shift1 : Tendsto (fun n : ℕ => boxExpect criticalCoupling (cube (n + k)) 0
      (fun σ => spin (σ 0) * spin (σ (y - x)))) atTop (𝓝 (criticalPair 0 (y - x))) :=
    (htend 0 (y - x)).comp (tendsto_add_atTop_nat k)
  have ht_0_shift2 : Tendsto (fun n : ℕ => boxExpect criticalCoupling (cube (n + 2 * k)) 0
      (fun σ => spin (σ 0) * spin (σ (y - x)))) atTop (𝓝 (criticalPair 0 (y - x))) :=
    (htend 0 (y - x)).comp (tendsto_add_atTop_nat (2 * k))
  have hle1 : criticalPair 0 (y - x) ≤ criticalPair x y := by
    refine le_of_tendsto_of_tendsto ht_0_shift1 ht_xy_shift1 ?_
    refine Filter.eventually_atTop.mpr ⟨N₁, fun n hn => ?_⟩
    dsimp only
    have hyx_in : y - x ∈ cube (n + k) := by
      rw [hcube_eq]
      exact (mem_closedCube_iff_supDist 0 (y - x) (n + k)).mpr
        (by simpa [supDist] using ((le_max_left _ _).trans hn).trans (Nat.le_add_right n k))
    have hx_in : x ∈ closedCube x (n + k) :=
      (mem_closedCube_iff_supDist x x (n + k)).mpr (by simp [supDist, supNorm])
    have hy_in : y ∈ closedCube x (n + k) := by
      refine (mem_closedCube_iff_supDist x y (n + k)).mpr ?_
      change supNorm (y - x) ≤ n + k
      exact ((le_max_left _ _).trans hn).trans (Nat.le_add_right n k)
    rw [← freeBox_pair_translate criticalCoupling x y (n + k) hyx_in]
    have hsub := hsub2 (n + k)
    rw [show n + k + k = n + 2 * k by omega] at hsub
    exact freeBox_pair_mono hβc_nn hsub hx_in hy_in
  have hle2 : criticalPair x y ≤ criticalPair 0 (y - x) := by
    refine le_of_tendsto_of_tendsto (htend x y) ht_0_shift2 ?_
    refine Filter.eventually_atTop.mpr ⟨N₁, fun n hn => ?_⟩
    dsimp only
    have hx_in : x ∈ cube n := by
      rw [hcube_eq]
      exact (mem_closedCube_iff_supDist 0 x n).mpr
        (by simpa [supDist] using (le_max_left _ _).trans ((le_max_right _ _).trans hn))
    have hy_in : y ∈ cube n := by
      rw [hcube_eq]
      exact (mem_closedCube_iff_supDist 0 y n).mpr
        (by simpa [supDist] using (le_max_right _ _).trans ((le_max_right _ _).trans hn))
    have hyx_in : y - x ∈ cube (n + k) := by
      rw [hcube_eq]
      exact (mem_closedCube_iff_supDist 0 (y - x) (n + k)).mpr
        (by simpa [supDist] using ((le_max_left _ _).trans hn).trans (Nat.le_add_right n k))
    have h0_in : (0 : Site) ∈ cube (n + k) := by
      rw [hcube_eq]; exact (mem_closedCube_iff_supDist 0 0 (n + k)).mpr (by simp [supDist, supNorm])
    calc boxExpect criticalCoupling (cube n) 0 (fun σ => spin (σ x) * spin (σ y))
        ≤ boxExpect criticalCoupling (closedCube x (n + k)) 0 (fun σ => spin (σ x) * spin (σ y)) :=
          freeBox_pair_mono hβc_nn (hsub1 n) hx_in hy_in
      _ = boxExpect criticalCoupling (cube (n + k)) 0 (fun σ => spin (σ 0) * spin (σ (y - x))) :=
          freeBox_pair_translate criticalCoupling x y (n + k) hyx_in
      _ ≤ boxExpect criticalCoupling (cube (n + 2 * k)) 0 (fun σ => spin (σ 0) * spin (σ (y - x))) := by
          have hcube_mono : cube (n + k) ⊆ cube (n + 2 * k) := by
            rw [hcube_eq, hcube_eq]
            exact AppA1Local261GProof.closedCube_mono 0 (by omega)
          exact freeBox_pair_mono hβc_nn hcube_mono h0_in hyx_in
  exact le_antisymm hle2 hle1

lemma embeddedWeight_nonneg {V : Type*} [DecidableEq V]
    (ι : Site → Option V) (Q : Finset Site) (w : Site → ℝ)
    (hw : ∀ x ∈ Q, 0 ≤ w x) (v : V) :
    0 ≤ embeddedWeight ι Q w v :=
  Finset.sum_nonneg fun x hx => by
    split_ifs
    · exact hw x hx
    · exact le_rfl

lemma embeddedUniform_nonneg {V : Type*} [DecidableEq V]
    (ι : Site → Option V) (Q : Finset Site) (v : V) :
    0 ≤ embeddedUniform ι Q v :=
  embeddedWeight_nonneg ι Q (uniformWeight Q)
    (fun x hx => by
      simp only [uniformWeight, hx, ↓reduceIte]
      exact inv_nonneg.mpr (Nat.cast_nonneg _)) v

lemma embeddedUniform_sum_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (ι : Site → Option V) (Q : Finset Site) (hQ : Q.Nonempty)
    (hemb : ∀ x ∈ Q, (ι x).isSome) :
    ∑ v : V, embeddedUniform ι Q v = 1 := by
  unfold embeddedUniform embeddedWeight
  rw [Finset.sum_comm]
  have hpt : ∀ x ∈ Q, (∑ v : V, if ι x = some v then uniformWeight Q x else 0) = (Q.card : ℝ)⁻¹ := by
    intro x hx
    let vx : V := (ι x).get (hemb x hx)
    have hιx : ι x = some vx := (Option.some_get (hemb x hx)).symm
    rw [Finset.sum_eq_single vx
      (fun v _ hv => by
        have hne : ι x ≠ some v := fun hEq => hv (Option.some.inj (hEq.symm.trans hιx))
        simp only [hne, ↓reduceIte])
      (fun h0 => absurd (Finset.mem_univ _) h0)]
    simp only [hιx, uniformWeight, hx, ↓reduceIte]
  rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
  have hcard_pos : (0 : ℝ) < (Q.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hQ)
  exact mul_inv_cancel₀ hcard_pos.ne'

/-- Monotonicity of `IsHomogeneousInCube`: if `F` is homogeneous in `closedCube z R` and
`closedCube z' R' ⊆ closedCube z R` (with `1 ≤ R'`), then `F` is homogeneous in `closedCube z' R'`. -/
theorem isHomogeneousInCube_mono {V : Type*} [Fintype V] [DecidableEq V]
    {F : FiniteGraph V} {ι : Site → Option V} {β : ℝ} {z z' : Site} {R R' : ℕ}
    (hR' : 1 ≤ R')
    (hsub : closedCube z' R' ⊆ closedCube z R)
    (hHom : IsHomogeneousInCube F ι β z R) :
    IsHomogeneousInCube F ι β z' R' where
  emb_some x hx := hHom.emb_some x (hsub hx)
  emb_inj x hx y hy hEq := hHom.emb_inj x (hsub hx) y (hsub hy) hEq
  interior_bonds x hlt vx hιx w := by
    have hx_pred : x ∈ closedCube z' (R' - 1) :=
      (mem_closedCube_iff_supDist z' x (R' - 1)).mpr (by omega)
    have hlt_R : supDist x z < R := by
      have hcoord : ∀ i : Fin 3, ((x - z) i).natAbs < R := by
        intro i
        let y_plus : Site := x + Pi.single i 1
        let y_minus : Site := x + Pi.single i (-1)
        have hadj_p : Adjacent x y_plus := by
          unfold Adjacent
          rw [Finset.sum_eq_single i
            (fun j _ hj => by simp [y_plus, hj])
            (fun h0 => absurd (Finset.mem_univ _) h0)]
          simp [y_plus]
        have hadj_m : Adjacent x y_minus := by
          unfold Adjacent
          rw [Finset.sum_eq_single i
            (fun j _ hj => by simp [y_minus, hj])
            (fun h0 => absurd (Finset.mem_univ _) h0)]
          simp [y_minus]
        have hyp : y_plus ∈ closedCube z R :=
          hsub (AppA1Local261GProof.adjacent_mem_closedCube_of_pred hR' hx_pred hadj_p)
        have hym : y_minus ∈ closedCube z R :=
          hsub (AppA1Local261GProof.adjacent_mem_closedCube_of_pred hR' hx_pred hadj_m)
        simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hyp hym
        have hp_i := hyp i
        have hm_i := hym i
        simp only [y_plus, y_minus, Pi.add_apply, Pi.single_eq_same] at hp_i hm_i
        have habs : |x i - z i| ≤ (R : ℤ) - 1 := abs_le.mpr ⟨by omega, by omega⟩
        have hR_pos : 1 ≤ R := by omega
        have hnat : ((x - z) i).natAbs ≤ R - 1 :=
          Int.ofNat_le.mp ((Int.abs_eq_natAbs (x i - z i)).symm.trans_le
            (habs.trans (by omega : (R : ℤ) - 1 ≤ ((R - 1 : ℕ) : ℤ))))
        omega
      have hR_pos : 1 ≤ R := by
        have := hcoord 0; omega
      have hsup : supDist x z ≤ R - 1 := by
        unfold supDist supNorm
        exact Finset.sup_le fun i _ => Nat.le_sub_one_of_lt (hcoord i)
      omega
    rw [hHom.interior_bonds x hlt_R vx hιx w]
    have hiff : (∃ y ∈ closedCube z R, ι y = some w ∧ Adjacent x y) ↔
        (∃ y ∈ closedCube z' R', ι y = some w ∧ Adjacent x y) := by
      refine ⟨fun ⟨y, _, hιy, hadj⟩ =>
        ⟨y, AppA1Local261GProof.adjacent_mem_closedCube_of_pred hR' hx_pred hadj, hιy, hadj⟩,
        fun ⟨y, hy', hιy, hadj⟩ => ⟨y, hsub hy', hιy, hadj⟩⟩
    by_cases h : ∃ y ∈ closedCube z' R', ι y = some w ∧ Adjacent x y
    · have h1 : ∃ y ∈ closedCube z R, ι y = some w ∧ Adjacent x y := hiff.mpr h
      simp only [h, h1, ↓reduceIte]
    · have h1 : ¬ ∃ y ∈ closedCube z R, ι y = some w ∧ Adjacent x y := fun hc => h (hiff.mp hc)
      simp only [h, h1, ↓reduceIte]

/-- Finite ferromagnetic ghost graph `plusBoxGhostGraph β hβ Λ` on `Option Λ` (`none` = ghost `g`,
`some u` = site `u ∈ Λ`) realizing plus-boundary boxes without external fields. -/
noncomputable def plusBoxGhostGraph (β : ℝ) (hβ : 0 ≤ β) (Λ : Finset Site) :
    FiniteGraph (Option Λ) where
  J a b :=
    match a, b with
    | some u, some w => coupling β u.1 w.1
    | some u, none => boundaryField β Λ (fun _ => 1) u.1
    | none, some w => boundaryField β Λ (fun _ => 1) w.1
    | none, none => 0
  symm a b := by
    cases a <;> cases b
    · rfl
    · rfl
    · rfl
    · rename_i u w
      have hadj : Adjacent u.1 w.1 ↔ Adjacent w.1 u.1 := by
        unfold Adjacent
        have : (∑ i : Fin 3, |u.1 i - w.1 i|) = ∑ i : Fin 3, |w.1 i - u.1 i| :=
          Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
        rw [this]
      unfold coupling
      by_cases h : Adjacent u.1 w.1
      · have h' : Adjacent w.1 u.1 := hadj.mp h
        simp only [h, h', ↓reduceIte]
      · have h' : ¬ Adjacent w.1 u.1 := fun hw => h (hadj.mpr hw)
        simp only [h, h', ↓reduceIte]
  nonneg a b := by
    cases a <;> cases b
    · exact le_rfl
    · dsimp only; unfold boundaryField; exact mul_nonneg hβ (Finset.sum_nonneg fun _ _ => zero_le_one)
    · dsimp only; unfold boundaryField; exact mul_nonneg hβ (Finset.sum_nonneg fun _ _ => zero_le_one)
    · dsimp only; unfold coupling; split_ifs; exact hβ; exact le_rfl
  diag a := by
    cases a
    · rfl
    · unfold coupling Adjacent; simp

theorem plusBoxGhostGraph_properties (β : ℝ) (hβ : 0 ≤ β) (Λ : Finset Site) :
    let F := plusBoxGhostGraph β hβ Λ
    (∀ Φ : (Λ → Bool) → ℝ,
      F.expect (fun σ => Φ (fun u => σ (some u) == σ none)) =
        gibbsMean (fun u w : Λ => coupling β u.1 w.1)
          (fun u : Λ => boundaryField β Λ (fun _ => 1) u.1) Φ) ∧
    (∀ u : Λ, F.pair (some u) none = plusBoxExpect β Λ (fun τ => spin (τ u.1))) ∧
    (∀ u w : Λ, F.pair (some u) (some w) =
      plusBoxExpect β Λ (fun τ => spin (τ u.1) * spin (τ w.1))) ∧
    (∀ {z : Site} {R : ℕ}, 1 ≤ R → closedCube z R ⊆ Λ →
      (∀ x ∈ closedCube z (R - 1), neighbours x ⊆ Λ) →
      IsHomogeneousInCube F (fun x => if hx : x ∈ Λ then some (some ⟨x, hx⟩) else none) β z R) := by
  intro F
  let decEquiv : Bool × (Λ → Bool) ≃ (Option Λ → Bool) :=
    { toFun := fun ⟨b, ξ⟩ o =>
        match o with
        | none => b
        | some u => if b then ξ u else !ξ u
      invFun := fun σ => (σ none, fun u => σ (some u) == σ none)
      left_inv := fun ⟨b, ξ⟩ => by
        ext
        · rfl
        · rename_i u; dsimp only; cases b <;> cases ξ u <;> rfl
      right_inv := fun σ => by
        ext o
        cases o
        · rfl
        · rename_i u; dsimp only; cases σ none <;> cases σ (some u) <;> rfl }
  have hw_dec : ∀ (b : Bool) (ξ : Λ → Bool),
      weight F.J (fun _ => 0) (decEquiv (b, ξ)) =
      weight (fun u w : Λ => coupling β u.1 w.1)
        (fun u : Λ => boundaryField β Λ (fun _ => 1) u.1) ξ := by
    intro b ξ
    rw [weight, weight]
    congr 1
    unfold interaction
    simp only [zero_mul, Finset.sum_const_zero, add_zero, Fintype.sum_option]
    dsimp [F, plusBoxGhostGraph, decEquiv]
    have h1 : ∀ u w : Λ,
        spin (if b = true then ξ u else !ξ u) * spin (if b = true then ξ w else !ξ w) =
        spin (ξ u) * spin (ξ w) := fun u w => by
      cases b <;> simp [spin_not]
    have h2 : ∀ u : Λ,
        spin b * spin (if b = true then ξ u else !ξ u) = spin (ξ u) := fun u => by
      cases b <;> cases ξ u <;> norm_num [spin]
    have h3 : ∀ u : Λ,
        spin (if b = true then ξ u else !ξ u) * spin b = spin (ξ u) := fun u => by
      cases b <;> cases ξ u <;> norm_num [spin]
    simp_rw [h1, h2, h3, zero_mul, zero_add, Finset.sum_add_distrib, ← mul_assoc]
    ring
  have hpart1 : ∀ Φ : (Λ → Bool) → ℝ,
      F.expect (fun σ => Φ (fun u => σ (some u) == σ none)) =
        gibbsMean (fun u w : Λ => coupling β u.1 w.1)
          (fun u : Λ => boundaryField β Λ (fun _ => 1) u.1) Φ := by
    intro Φ
    unfold FiniteGraph.expect gibbsMean partitionFn
    rw [← Equiv.sum_comp decEquiv, ← Equiv.sum_comp decEquiv,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hobs_dec : ∀ (b : Bool) (ξ : Λ → Bool),
        (fun u : Λ => decEquiv (b, ξ) (some u) == decEquiv (b, ξ) none) = ξ := by
      intro b ξ; funext u; dsimp [decEquiv]; cases b <;> cases ξ u <;> rfl
    simp_rw [hw_dec, hobs_dec, Fintype.sum_bool, ← two_mul]
    exact mul_div_mul_left _ _ two_ne_zero
  have hspin_beq : ∀ a b : Bool, spin (a == b) = spin a * spin b := by
    intro a b; cases a <;> cases b <;> norm_num [spin]
  have hpart2 : ∀ u : Λ, F.pair (some u) none = plusBoxExpect β Λ (fun τ => spin (τ u.1)) := by
    intro u
    unfold FiniteGraph.pair
    have h1 := hpart1 (fun ξ => spin (ξ u))
    dsimp only at h1
    simp_rw [hspin_beq] at h1
    rw [h1]
    unfold plusBoxExpect boxExpect
    congr 1; funext ξ; simp [extend, u.2]
  have hpart3 : ∀ u w : Λ, F.pair (some u) (some w) =
      plusBoxExpect β Λ (fun τ => spin (τ u.1) * spin (τ w.1)) := by
    intro u w
    unfold FiniteGraph.pair
    have h1 := hpart1 (fun ξ => spin (ξ u) * spin (ξ w))
    dsimp only at h1
    have h2 : ∀ σ : Option Λ → Bool,
        spin (σ (some u) == σ none) * spin (σ (some w) == σ none) =
        spin (σ (some u)) * spin (σ (some w)) := fun σ => by
      rw [hspin_beq, hspin_beq]
      have hsq : spin (σ none) * spin (σ none) = 1 := spin_mul_self (σ none)
      calc (spin (σ (some u)) * spin (σ none)) * (spin (σ (some w)) * spin (σ none))
          = spin (σ (some u)) * spin (σ (some w)) * (spin (σ none) * spin (σ none)) := by ring
        _ = spin (σ (some u)) * spin (σ (some w)) := by rw [hsq, mul_one]
    simp_rw [h2] at h1
    rw [h1]
    unfold plusBoxExpect boxExpect
    congr 1; funext ξ; simp [extend, u.2, w.2]
  refine ⟨hpart1, hpart2, hpart3, ?_⟩
  intro z R hR hsub hnb
  let ι_Λ : Site → Option (Option Λ) :=
    fun x => if hx : x ∈ Λ then some (some ⟨x, hx⟩) else none
  change IsHomogeneousInCube F ι_Λ β z R
  refine
    { emb_some := fun x hx => by dsimp [ι_Λ]; simp [hsub hx]
      emb_inj := fun x hx y hy hEq => by
        dsimp [ι_Λ] at hEq
        simp only [hsub hx, hsub hy, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at hEq
        exact hEq
      interior_bonds := fun x hlt vx hιx w => by
        have hxR1 : x ∈ closedCube z (R - 1) :=
          (mem_closedCube_iff_supDist z x (R - 1)).mpr (by omega)
        have hxΛ : x ∈ Λ := hsub (AppA1Local261GProof.closedCube_mono z (Nat.sub_le R 1) hxR1)
        have hvx : vx = some ⟨x, hxΛ⟩ := by
          dsimp [ι_Λ] at hιx
          simp only [hxΛ, ↓reduceDIte, Option.some.injEq] at hιx
          exact hιx.symm
        subst hvx
        cases w with
        | none =>
          have hbf0 : boundaryField β Λ (fun _ => 1) x = 0 := by
            unfold boundaryField
            rw [Finset.sdiff_eq_empty_iff_subset.mpr (hnb x hxR1), Finset.sum_empty, mul_zero]
          have hno : ¬ ∃ y ∈ closedCube z R, ι_Λ y = some none ∧ Adjacent x y := by
            rintro ⟨y, _, hιy, _⟩
            dsimp [ι_Λ] at hιy
            split_ifs at hιy
            cases hιy
          dsimp only [F, plusBoxGhostGraph]
          rw [hbf0]
          simp only [hno, ↓reduceIte]
        | some u' =>
          dsimp only [F, plusBoxGhostGraph, coupling]
          have hiff : (∃ y ∈ closedCube z R, ι_Λ y = some (some u') ∧ Adjacent x y) ↔
              Adjacent x u'.1 := by
            refine ⟨fun ⟨y, _, hιy, hadj⟩ => ?_, fun hadj => ?_⟩
            · dsimp [ι_Λ] at hιy
              split_ifs at hιy with hyΛ
              have hy_eq : y = u'.1 := congrArg Subtype.val (Option.some.inj (Option.some.inj hιy))
              rwa [hy_eq] at hadj
            · exact ⟨u'.1,
                AppA1Local261GProof.adjacent_mem_closedCube_of_pred hR hxR1 hadj,
                by dsimp [ι_Λ]; simp [u'.2], hadj⟩
          by_cases hadj : Adjacent x u'.1
          · have hadj' := hiff.mpr hadj
            simp only [hadj, hadj', ↓reduceIte]
          · have hadj' : ¬ (∃ y ∈ closedCube z R, ι_Λ y = some (some u') ∧ Adjacent x y) :=
              fun hc => hadj (hiff.mp hc)
            simp only [hadj, hadj', ↓reduceIte] }

/-- Concrete two-ghost finite ferromagnetic graph on `Option (Option Λ)` (`none` = ghost `s`,
`some none` = ghost `g`, `some (some u)` = site `u ∈ Λ`) for Proposition A.12 Step 3. -/
noncomputable def tiltedTwoGhostGraph (β' : ℝ) (hβ' : 0 ≤ β') (Λ : Finset Site)
    (g_field s_field : Λ → ℝ) (hg : ∀ u, 0 ≤ g_field u) (hs : ∀ u, 0 ≤ s_field u) :
    FiniteGraph (Option (Option Λ)) where
  J a b :=
    match a, b with
    | some (some u), some (some w) => coupling β' u.1 w.1
    | some (some u), some none => g_field u
    | some none, some (some w) => g_field w
    | some (some u), none => s_field u
    | none, some (some w) => s_field w
    | _, _ => 0
  symm a b := by
    cases a with
    | none => cases b with | none => rfl | some o => cases o <;> rfl
    | some o1 =>
      cases o1 with
      | none => cases b with | none => rfl | some o2 => cases o2 <;> rfl
      | some u =>
        cases b with
        | none => rfl
        | some o2 =>
          cases o2 with
          | none => rfl
          | some w =>
            have hadj : Adjacent u.1 w.1 ↔ Adjacent w.1 u.1 := by
              unfold Adjacent
              have : (∑ i : Fin 3, |u.1 i - w.1 i|) = ∑ i : Fin 3, |w.1 i - u.1 i| :=
                Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
              rw [this]
            unfold coupling
            by_cases h : Adjacent u.1 w.1
            · have h' : Adjacent w.1 u.1 := hadj.mp h
              simp only [h, h', ↓reduceIte]
            · have h' : ¬ Adjacent w.1 u.1 := fun hw => h (hadj.mpr hw)
              simp only [h, h', ↓reduceIte]
  nonneg a b := by
    cases a with
    | none =>
      cases b with
      | none => exact le_rfl
      | some o => cases o with | none => exact le_rfl | some w => exact hs w
    | some o1 =>
      cases o1 with
      | none =>
        cases b with
        | none => exact le_rfl
        | some o2 => cases o2 with | none => exact le_rfl | some w => exact hg w
      | some u =>
        cases b with
        | none => exact hs u
        | some o2 =>
          cases o2 with
          | none => exact hg u
          | some w => dsimp only; unfold coupling; split_ifs; exact hβ'; exact le_rfl
  diag a := by
    cases a with
    | none => rfl
    | some o => cases o with | none => rfl | some u => unfold coupling Adjacent; simp

theorem tiltedTwoGhostGraph_properties (β' : ℝ) (hβ' : 0 ≤ β') (Λ : Finset Site)
    (g_field s_field : Λ → ℝ) (hg : ∀ u, 0 ≤ g_field u) (hs : ∀ u, 0 ≤ s_field u) :
    let F := tiltedTwoGhostGraph β' hβ' Λ g_field s_field hg hs
    0 < signMatchProb F none (some none) ∧
    signMatchProb F none (some none) < 1 ∧
    (∀ Φ : (Λ → Bool) → ℝ, (∀ ξ : Λ → Bool, Φ (fun u => !ξ u) = Φ ξ) →
      F.condMeanSign none (some none) true (fun σ => Φ (fun u => σ (some (some u)))) =
        gibbsMean (fun u w : Λ => coupling β' u.1 w.1) (fun u => g_field u + s_field u) Φ ∧
      F.condMeanSign none (some none) false (fun σ => Φ (fun u => σ (some (some u)))) =
        gibbsMean (fun u w : Λ => coupling β' u.1 w.1) (fun u => g_field u - s_field u) Φ) ∧
    (∀ {z : Site} {R : ℕ}, 1 ≤ R → closedCube z R ⊆ Λ →
      (∀ u : Λ, supDist u.1 z < R → g_field u = 0 ∧ s_field u = 0) →
      IsHomogeneousInCube F
        (fun x => if hx : x ∈ Λ then some (some (some ⟨x, hx⟩)) else none) β' z R) := by
  intro F
  let dec2 : (Bool × Bool) × (Λ → Bool) ≃ (Option (Option Λ) → Bool) :=
    { toFun := fun ⟨⟨bs, bg⟩, ξ⟩ o =>
        match o with
        | none => bs
        | some none => bg
        | some (some u) => if bg then ξ u else !ξ u
      invFun := fun σ => ((σ none, σ (some none)), fun u => σ (some (some u)) == σ (some none))
      left_inv := fun ⟨⟨bs, bg⟩, ξ⟩ => by
        ext
        · rfl
        · rfl
        · rename_i u; dsimp only; cases bg <;> cases ξ u <;> rfl
      right_inv := fun σ => by
        ext o
        cases o with
        | none => rfl
        | some o2 =>
          cases o2 with
          | none => rfl
          | some u => dsimp only; cases σ (some none) <;> cases σ (some (some u)) <;> rfl }
  have hw_dec2 : ∀ (bs bg : Bool) (ξ : Λ → Bool),
      weight F.J (fun _ => 0) (dec2 ((bs, bg), ξ)) =
      weight (fun u w : Λ => coupling β' u.1 w.1)
        (fun u : Λ => g_field u + (if bs == bg then 1 else -1) * s_field u) ξ := by
    intro bs bg ξ
    rw [weight, weight]
    congr 1
    unfold interaction
    simp only [zero_mul, Finset.sum_const_zero, add_zero, Fintype.sum_option]
    dsimp [F, tiltedTwoGhostGraph, dec2]
    have h1 : ∀ u w : Λ,
        spin (if bg = true then ξ u else !ξ u) * spin (if bg = true then ξ w else !ξ w) =
        spin (ξ u) * spin (ξ w) := fun u w => by
      cases bg <;> simp [spin_not]
    have hg1 : ∀ u : Λ,
        spin bg * spin (if bg = true then ξ u else !ξ u) = spin (ξ u) := fun u => by
      cases bg <;> cases ξ u <;> norm_num [spin]
    have hg2 : ∀ u : Λ,
        spin (if bg = true then ξ u else !ξ u) * spin bg = spin (ξ u) := fun u => by
      cases bg <;> cases ξ u <;> norm_num [spin]
    have hs1 : ∀ u : Λ,
        spin bs * spin (if bg = true then ξ u else !ξ u) =
        (if (bs == bg) = true then 1 else -1) * spin (ξ u) := fun u => by
      cases bs <;> cases bg <;> cases ξ u <;> norm_num [spin]
    have hs2 : ∀ u : Λ,
        spin (if bg = true then ξ u else !ξ u) * spin bs =
        (if (bs == bg) = true then 1 else -1) * spin (ξ u) := fun u => by
      cases bs <;> cases bg <;> cases ξ u <;> norm_num [spin]
    have hcomm_s : ∀ u : Λ,
        s_field u * ((if (bs == bg) = true then (1 : ℝ) else -1) * spin (ξ u)) =
        (if (bs == bg) = true then 1 else -1) * s_field u * spin (ξ u) := fun _ => by ring
    simp_rw [h1, hg1, hg2, hs1, hs2, zero_mul, zero_add, add_mul, hcomm_s,
      Finset.sum_add_distrib, ← mul_assoc]
    ring
  let Z_plus := partitionFn (fun u w : Λ => coupling β' u.1 w.1) (fun u => g_field u + s_field u)
  let Z_minus := partitionFn (fun u w : Λ => coupling β' u.1 w.1) (fun u => g_field u - s_field u)
  have hZp_pos : 0 < Z_plus := partitionFn_pos _ _
  have hZm_pos : 0 < Z_minus := partitionFn_pos _ _
  have hfield_t : (fun u : Λ => g_field u + (1 : ℝ) * s_field u) = (fun u => g_field u + s_field u) :=
    funext fun u => by ring
  have hfield_f : (fun u : Λ => g_field u + (-1 : ℝ) * s_field u) = (fun u => g_field u - s_field u) :=
    funext fun u => by ring
  have hsum_sign : ∀ (b_eq : Bool) (G : (Λ → Bool) → ℝ),
      (∀ ξ : Λ → Bool, G (fun u => !ξ u) = G ξ) →
      (∑ σ : Option (Option Λ) → Bool,
        if (σ none == σ (some none)) = b_eq then
          weight F.J 0 σ * G (fun u => σ (some (some u))) else 0) =
      2 * ∑ ξ : Λ → Bool,
        weight (fun u w : Λ => coupling β' u.1 w.1)
          (fun u => if b_eq then g_field u + s_field u else g_field u - s_field u) ξ * G ξ := by
    intro b_eq G hG_even
    have hw0 : (0 : Option (Option Λ) → ℝ) = (fun _ => 0) := rfl
    rw [hw0, ← Equiv.sum_comp dec2, Fintype.sum_prod_type]
    have hG_dec : ∀ (bs bg : Bool) (ξ : Λ → Bool),
        G (fun u => dec2 ((bs, bg), ξ) (some (some u))) = G ξ := by
      intro bs bg ξ
      dsimp [dec2]
      cases bg
      · exact hG_even ξ
      · rfl
    simp_rw [hw_dec2, hG_dec]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    have hdec_none : ∀ bs bg ξ, dec2 ((bs, bg), ξ) none = bs := fun _ _ _ => rfl
    have hdec_snone : ∀ bs bg ξ, dec2 ((bs, bg), ξ) (some none) = bg := fun _ _ _ => rfl
    simp_rw [hdec_none, hdec_snone]
    have hbt : (true == true) = true := rfl
    have hbf : (false == false) = true := rfl
    have hb1 : (true == false) = false := rfl
    have hb2 : (false == true) = false := rfl
    cases b_eq
    · simp only [hbt, hbf, hb1, hb2, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte,
        hfield_f, Finset.sum_const_zero]
      ring
    · simp only [hbt, hbf, hb1, hb2, Bool.false_eq_true, ↓reduceIte,
        hfield_t, Finset.sum_const_zero]
      ring
  have hZ_tot : partitionFn F.J (fun _ => 0) = 2 * Z_plus + 2 * Z_minus := by
    have h1 := hsum_sign true (fun _ => 1) (fun _ => rfl)
    have h2 := hsum_sign false (fun _ => 1) (fun _ => rfl)
    simp only [mul_one, ↓reduceIte] at h1 h2
    dsimp [Z_plus, Z_minus, partitionFn] at h1 h2 ⊢
    rw [← h1, ← h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hw0 : (0 : Option (Option Λ) → ℝ) = (fun _ => 0) := rfl
    cases (σ none == σ (some none)) <;> simp [hw0]
  have hp_val : signMatchProb F none (some none) = (2 * Z_plus) / (2 * Z_plus + 2 * Z_minus) := by
    unfold signMatchProb FiniteGraph.expect gibbsMean
    rw [hZ_tot]
    congr 1
    have h1 := hsum_sign true (fun _ => 1) (fun _ => rfl)
    simp only [mul_one, ↓reduceIte] at h1
    dsimp only [Z_plus, partitionFn]
    rw [← h1]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hw0 : (0 : Option (Option Λ) → ℝ) = (fun _ => 0) := rfl
    cases (σ none == σ (some none)) <;> simp [hw0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hp_val]; positivity
  · rw [hp_val, div_lt_one (by positivity)]; linarith
  · intro Φ hΦ_even
    constructor
    · unfold FiniteGraph.condMeanSign gibbsMean partitionFn
      have hnum := hsum_sign true Φ hΦ_even
      have hden := hsum_sign true (fun _ => 1) (fun _ => rfl)
      simp only [↓reduceIte, mul_one] at hnum hden
      rw [hnum, hden, mul_div_mul_left _ _ two_ne_zero]
    · unfold FiniteGraph.condMeanSign gibbsMean partitionFn
      have hnum := hsum_sign false Φ hΦ_even
      have hden := hsum_sign false (fun _ => 1) (fun _ => rfl)
      simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at hnum hden
      rw [hnum, hden, mul_div_mul_left _ _ two_ne_zero]
  · intro z R hR hsub hzero
    let ι_2 : Site → Option (Option (Option Λ)) :=
      fun x => if hx : x ∈ Λ then some (some (some ⟨x, hx⟩)) else none
    change IsHomogeneousInCube F ι_2 β' z R
    refine
      { emb_some := fun x hx => by dsimp [ι_2]; simp [hsub hx]
        emb_inj := fun x hx y hy hEq => by
          dsimp [ι_2] at hEq
          simp only [hsub hx, hsub hy, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at hEq
          exact hEq
        interior_bonds := fun x hlt vx hιx w => by
          have hxR1 : x ∈ closedCube z (R - 1) :=
            (mem_closedCube_iff_supDist z x (R - 1)).mpr (by omega)
          have hxΛ : x ∈ Λ := hsub (AppA1Local261GProof.closedCube_mono z (Nat.sub_le R 1) hxR1)
          have hvx : vx = some (some ⟨x, hxΛ⟩) := by
            dsimp [ι_2] at hιx
            simp only [hxΛ, ↓reduceDIte, Option.some.injEq] at hιx
            exact hιx.symm
          subst hvx
          obtain ⟨hg0, hs0⟩ := hzero ⟨x, hxΛ⟩ hlt
          cases w with
          | none =>
            have hno : ¬ ∃ y ∈ closedCube z R, ι_2 y = some none ∧ Adjacent x y := by
              rintro ⟨y, _, hιy, _⟩; dsimp [ι_2] at hιy; split_ifs at hιy; cases hιy
            dsimp only [F, tiltedTwoGhostGraph]
            rw [hs0]
            simp only [hno, ↓reduceIte]
          | some o2 =>
            cases o2 with
            | none =>
              have hno : ¬ ∃ y ∈ closedCube z R, ι_2 y = some (some none) ∧ Adjacent x y := by
                rintro ⟨y, _, hιy, _⟩; dsimp [ι_2] at hιy; split_ifs at hιy; cases hιy
              dsimp only [F, tiltedTwoGhostGraph]
              rw [hg0]
              simp only [hno, ↓reduceIte]
            | some u' =>
              dsimp only [F, tiltedTwoGhostGraph, coupling]
              have hiff : (∃ y ∈ closedCube z R, ι_2 y = some (some (some u')) ∧ Adjacent x y) ↔
                  Adjacent x u'.1 := by
                refine ⟨fun ⟨y, _, hιy, hadj⟩ => ?_, fun hadj => ?_⟩
                · dsimp [ι_2] at hιy
                  split_ifs at hιy with hyΛ
                  have hy_eq : y = u'.1 :=
                    congrArg Subtype.val (Option.some.inj (Option.some.inj (Option.some.inj hιy)))
                  rwa [hy_eq] at hadj
                · exact ⟨u'.1,
                    AppA1Local261GProof.adjacent_mem_closedCube_of_pred hR hxR1 hadj,
                    by dsimp [ι_2]; simp [u'.2], hadj⟩
              by_cases hadj : Adjacent x u'.1
              · have hadj' := hiff.mpr hadj
                simp only [hadj, hadj', ↓reduceIte]
              · have hadj' : ¬ (∃ y ∈ closedCube z R, ι_2 y = some (some (some u')) ∧ Adjacent x y) :=
                  fun hc => hadj (hiff.mp hc)
                simp only [hadj, hadj', ↓reduceIte] }

def embeddedFinset {V : Type*} [DecidableEq V] (ι : Site → Option V) (Q : Finset Site) : Finset V :=
  Q.biUnion fun x => match ι x with | some v => {v} | none => ∅

lemma mem_embeddedFinset {V : Type*} [DecidableEq V]
    (ι : Site → Option V) (Q : Finset Site) (v : V) :
    v ∈ embeddedFinset ι Q ↔ ∃ x ∈ Q, ι x = some v := by
  unfold embeddedFinset
  rw [Finset.mem_biUnion]
  refine ⟨fun ⟨x, hx, hv⟩ => ⟨x, hx, ?_⟩, fun ⟨x, hx, hι⟩ => ⟨x, hx, by simp [hι]⟩⟩
  cases h : ι x with
  | none => simp [h] at hv
  | some w =>
    simp only [h, Finset.mem_singleton] at hv
    subst hv; rfl

/-! ### 3. Proposition A.9 (`order:join`, version 3 TeX lines 746–765) -/

/-- Critical energy bound for each marginal of `η` in Proposition A.9:
if `w ≥ 0` is a probability weight on `closedCube z R_100` (`2 * R_100 ≤ r`, `1 ≤ r`) with
`w x ≤ C₀_dens / (ϱ_rel * r) ^ 3`, `ϱ_rel = H ^ (-(1 / 200 : ℝ))`, and `H ≥ H_crit`, then
`∑_{x, y ∈ closedCube z R_100} w x * w y * criticalPair x y ≤ H * criticalA r`. -/
lemma criticalPair_marginal_energy_le_H_criticalA {Δ E : ℝ}
    (hcrit : CriticalTheoryInputs Δ E) {C₀_dens : ℝ} (hC₀ : 0 < C₀_dens) :
    ∃ H_crit : ℝ, 2 ≤ H_crit ∧
      ∀ (z : Site) (r R_100 : ℕ) (H : ℝ) (w : Site → ℝ),
        1 ≤ r → 2 * R_100 ≤ r → H_crit ≤ H →
        let ϱ_rel : ℝ := H ^ (-(1 / 200 : ℝ))
        (∀ x, 0 ≤ w x) →
        (∑ x ∈ closedCube z R_100, w x = 1) →
        (∀ x ∈ closedCube z R_100, w x ≤ C₀_dens / (ϱ_rel * (r : ℝ)) ^ 3) →
        (∑ x ∈ closedCube z R_100, ∑ y ∈ closedCube z R_100, w x * w y * criticalPair x y) ≤
          H * criticalA r := by
  let pMinus : ℝ := (1 + 2 * Δ) / 2
  let pPlus : ℝ := (2 * Δ + 3 / 2) / 2
  have hpM1 : 1 < pMinus := by dsimp [pMinus]; linarith [hcrit.delta_gt]
  have hpM2 : pMinus < 2 * Δ := by dsimp [pMinus]; linarith [hcrit.delta_gt]
  have hpP1 : 2 * Δ < pPlus := by dsimp [pPlus]; linarith [hcrit.delta_lt]
  have hpP2 : pPlus < 3 / 2 := by dsimp [pPlus]; linarith [hcrit.delta_lt]
  obtain ⟨_, C_c, _, hC_c, hpair_c, hA_ratio⟩ :=
    hcrit.critical_pair_bounds pMinus pPlus hpM1 hpM2 hpP1 hpP2
  have hA1_pos : 0 < criticalA 1 := hcrit.criticalA_pos 1
  let C_tot : ℝ := C₀_dens * (C_c / criticalA 1) + 26 * C₀_dens * C_c ^ 2
  have hC_tot_pos : 0 < C_tot := by dsimp [C_tot]; positivity
  let H_crit : ℝ := max 2 (C_tot ^ 2)
  refine ⟨H_crit, le_max_left _ _, ?_⟩
  intro z r R_100 H w hr1 h2R hH_ge ϱ_rel hw_nn hw_sum hw_dens
  have hH_ge2 : 2 ≤ H := (le_max_left _ _).trans hH_ge
  have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_two hH_ge2
  have hH_ge1 : 1 ≤ H := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hϱ_pos : 0 < ϱ_rel := Real.rpow_pos_of_pos hH_pos _
  have hϱr_pos : 0 < ϱ_rel * (r : ℝ) := mul_pos hϱ_pos hr_pos
  have hAr_pos : 0 < criticalA r := hcrit.criticalA_pos r
  have hϱ_inv3 : (ϱ_rel ^ 3)⁻¹ = H ^ (3 / 200 : ℝ) := by
    dsimp [ϱ_rel]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le, ← Real.rpow_neg hH_pos.le]
    congr 1; push_cast; norm_num
  have hone_x : ∀ x ∈ closedCube z R_100,
      (∑ y ∈ closedCube z R_100, w y * criticalPair x y) ≤
        C_tot * H ^ (3 / 200 : ℝ) * criticalA r := by
    intro x hx
    let S := closedCube z R_100
    let S0 := S.filter fun y => supDist y x = 0
    let S1 := S.filter fun y => 1 ≤ supDist y x ∧ supDist y x ≤ r
    have hcov : S ⊆ S0 ∪ S1 := by
      intro y hy
      simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
      have hx_d : supDist x z ≤ R_100 := (mem_closedCube_iff_supDist z x R_100).mp hx
      have hy_d : supDist y z ≤ R_100 := (mem_closedCube_iff_supDist z y R_100).mp hy
      have hyx_d : supDist y x ≤ r := by
        have htri : supDist y x ≤ supDist y z + supDist x z := by
          change (Finset.univ.sup fun i : Fin 3 => ((y - x) i).natAbs) ≤ supDist y z + supDist x z
          refine Finset.sup_le fun i _ => ?_
          have h1 : ((y - z) i).natAbs ≤ supDist y z :=
            Finset.le_sup (f := fun j : Fin 3 => ((y - z) j).natAbs) (Finset.mem_univ i)
          have h2 : ((x - z) i).natAbs ≤ supDist x z :=
            Finset.le_sup (f := fun j : Fin 3 => ((x - z) j).natAbs) (Finset.mem_univ i)
          have heq : (y - x) i = (y - z) i + (z - x) i := by simp
          have hneg : ((z - x) i).natAbs = ((x - z) i).natAbs := by
            have : (z - x) i = -((x - z) i) := by simp
            rw [this, Int.natAbs_neg]
          have htri_i : ((y - x) i).natAbs ≤ ((y - z) i).natAbs + ((x - z) i).natAbs := by
            rw [heq, ← hneg]; exact Int.natAbs_add_le _ _
          exact htri_i.trans (Nat.add_le_add h1 h2)
        omega
      by_cases h0 : supDist y x = 0
      · exact Or.inl ⟨hy, h0⟩
      · exact Or.inr ⟨hy, by omega, hyx_d⟩
    have hsplit :
        ∑ y ∈ S, w y * criticalPair x y ≤
          (∑ y ∈ S0, w y * criticalPair x y) + (∑ y ∈ S1, w y * criticalPair x y) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hcov fun y _ _ =>
        mul_nonneg (hw_nn y) (criticalPair_eq_sub hcrit x y).1).trans ?_
      rw [← Finset.sum_union_inter]
      linarith [Finset.sum_nonneg (s := S0 ∩ S1) fun y _ =>
        mul_nonneg (hw_nn y) (criticalPair_eq_sub hcrit x y).1]
    have hS0 : ∑ y ∈ S0, w y * criticalPair x y ≤
        C₀_dens * (C_c / criticalA 1) * H ^ (3 / 200 : ℝ) * criticalA r := by
      have hsub0 : S0 ⊆ {x} := by
        intro y hy
        have hd0 : supDist y x = 0 := (Finset.mem_filter.mp hy).2
        rw [Finset.mem_singleton]; funext i
        have hi : ((y - x) i).natAbs ≤ 0 :=
          (Finset.le_sup (f := fun j : Fin 3 => ((y - x) j).natAbs) (Finset.mem_univ i)).trans hd0.le
        have hsub : y i - x i = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hi)
        omega
      calc ∑ y ∈ S0, w y * criticalPair x y
          ≤ ∑ _y ∈ ({x} : Finset Site), C₀_dens / (ϱ_rel * (r : ℝ)) ^ 3 := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg hsub0 fun y _ _ =>
              mul_nonneg (hw_nn y) (criticalPair_eq_sub hcrit x y).1).trans
              (Finset.sum_le_sum fun y hy => ?_)
            have hyx : y = x := Finset.mem_singleton.mp hy
            subst hyx
            rw [criticalPair_self_eq_one, mul_one]
            exact hw_dens y hx
        _ = (C₀_dens / (r : ℝ) ^ 3) * (ϱ_rel ^ 3)⁻¹ := by
            simp; field_simp [hϱ_pos.ne', hr_pos.ne']
        _ = (C₀_dens / (r : ℝ) ^ 3) * H ^ (3 / 200 : ℝ) := by rw [hϱ_inv3]
        _ ≤ C₀_dens * (C_c / criticalA 1) * H ^ (3 / 200 : ℝ) * criticalA r := by
            have hA1r := (hA_ratio 1 r le_rfl hr1).2
            simp only [Nat.cast_one, div_one] at hA1r
            have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
            have hpow_le : (r : ℝ) ^ pPlus ≤ (r : ℝ) ^ (3 : ℕ) := by
              rw [← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le hr_ge1 (by push_cast; linarith)
            have h1 : criticalA 1 ≤ C_c * (r : ℝ) ^ 3 * criticalA r :=
              ((div_le_iff₀ hAr_pos).mp hA1r).trans
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpow_le hC_c.le) hAr_pos.le)
            have h2 : C₀_dens / (r : ℝ) ^ 3 ≤ C₀_dens * (C_c / criticalA 1) * criticalA r := by
              rw [div_le_iff₀ (pow_pos hr_pos 3)]
              have hm := mul_le_mul_of_nonneg_left h1 (div_nonneg hC₀.le hA1_pos.le)
              have hl : (C₀_dens / criticalA 1) * criticalA 1 = C₀_dens :=
                div_mul_cancel₀ _ hA1_pos.ne'
              have hr_eq : (C₀_dens / criticalA 1) * (C_c * (r : ℝ) ^ 3 * criticalA r) =
                  C₀_dens * (C_c / criticalA 1) * criticalA r * (r : ℝ) ^ 3 := by
                field_simp [hA1_pos.ne']
              linarith
            have hm2 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hH_pos.le (3 / 200 : ℝ))
            linarith [show C₀_dens * (C_c / criticalA 1) * criticalA r * H ^ (3 / 200 : ℝ) =
              C₀_dens * (C_c / criticalA 1) * H ^ (3 / 200 : ℝ) * criticalA r by ring]
    have hS1 : ∑ y ∈ S1, w y * criticalPair x y ≤
        26 * C₀_dens * C_c ^ 2 * H ^ (3 / 200 : ℝ) * criticalA r := by
      have hmaps : ∀ y ∈ S1, supDist y x ∈ Finset.Icc 1 r := fun y hy =>
        Finset.mem_Icc.mpr (Finset.mem_filter.mp hy).2
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hshell : ∀ k ∈ Finset.Icc 1 r,
          (∑ y ∈ S1.filter (fun y => supDist y x = k), w y * criticalPair x y) ≤
          (C₀_dens / (ϱ_rel * (r : ℝ)) ^ 3) * (26 * C_c ^ 2 * (r : ℝ) ^ 2 * criticalA r) := by
        intro k hk
        obtain ⟨hk1, hkr⟩ := Finset.mem_Icc.mp hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hsub_k : S1.filter (fun y => supDist y x = k) ⊆
            (closedCube x k).filter (fun y => supDist y x = k) := fun y hy =>
          Finset.mem_filter.mpr
            ⟨(mem_closedCube_iff_supDist x y k).mpr (Finset.mem_filter.mp hy).2.le,
              (Finset.mem_filter.mp hy).2⟩
        have hterm_k : ∀ y ∈ S1.filter (fun y => supDist y x = k),
            w y * criticalPair x y ≤
              (C₀_dens / (ϱ_rel * (r : ℝ)) ^ 3) *
                (C_c ^ 2 * ((r : ℝ) / (k : ℝ)) ^ pPlus * criticalA r) := by
          intro y hy
          have hyS : y ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
          have hdist : supDist y x = k := (Finset.mem_filter.mp hy).2
          have hyx_ne : y - x ≠ 0 := by
            intro h0
            have : supDist y x = 0 := by
              unfold supDist supNorm; rw [h0]
              exact Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ => by simp)
            omega
          obtain ⟨hc_nn, hc_eq⟩ := criticalPair_eq_sub hcrit x y
          have hc_ub1 : criticalPair x y ≤ C_c * criticalA k := by
            rw [hc_eq]
            have h1 := (hpair_c (y - x) hyx_ne).2
            rwa [show supNorm (y - x) = k from hdist] at h1
          have hA_kr := (div_le_iff₀ hAr_pos).mp (hA_ratio k r hk1 hkr).2
          have hc_ub : criticalPair x y ≤ C_c ^ 2 * ((r : ℝ) / (k : ℝ)) ^ pPlus * criticalA r := by
            calc criticalPair x y ≤ C_c * criticalA k := hc_ub1
              _ ≤ C_c * (C_c * ((r : ℝ) / (k : ℝ)) ^ pPlus * criticalA r) :=
                  mul_le_mul_of_nonneg_left hA_kr hC_c.le
              _ = _ := by ring
          exact mul_le_mul (hw_dens y hyS) hc_ub hc_nn (by positivity)
        calc ∑ y ∈ S1.filter (fun y => supDist y x = k), w y * criticalPair x y
            ≤ ∑ _y ∈ S1.filter (fun y => supDist y x = k),
                (C₀_dens / (ϱ_rel * (r : ℝ)) ^ 3) *
                  (C_c ^ 2 * ((r : ℝ) / (k : ℝ)) ^ pPlus * criticalA r) :=
              Finset.sum_le_sum hterm_k
          _ ≤ (26 * (k : ℝ) ^ 2) *
                ((C₀_dens / (ϱ_rel * (r : ℝ)) ^ 3) *
                  (C_c ^ 2 * ((r : ℝ) / (k : ℝ)) ^ pPlus * criticalA r)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right
                ((Nat.cast_le.mpr (Finset.card_le_card hsub_k)).trans (card_shell_supDist_le x hk1))
                (by positivity)
          _ = (C₀_dens / (ϱ_rel * (r : ℝ)) ^ 3) * (26 * C_c ^ 2 * criticalA r) *
                ((r : ℝ) ^ pPlus * (k : ℝ) ^ (2 - pPlus)) := by
              rw [Real.div_rpow hr_pos.le hk_pos.le, div_eq_mul_inv ((r : ℝ) ^ pPlus),
                ← Real.rpow_neg hk_pos.le]
              have hk2 : (k : ℝ) ^ (2 : ℕ) * (k : ℝ) ^ (-pPlus) = (k : ℝ) ^ (2 - pPlus) := by
                rw [← Real.rpow_natCast, ← Real.rpow_add hk_pos]; congr 1
              calc (26 * (k : ℝ) ^ 2) * ((C₀_dens / (ϱ_rel * (r : ℝ)) ^ 3) *
                      (C_c ^ 2 * ((r : ℝ) ^ pPlus * (k : ℝ) ^ (-pPlus)) * criticalA r))
                  = (C₀_dens / (ϱ_rel * (r : ℝ)) ^ 3) * (26 * C_c ^ 2 * criticalA r) *
                      ((r : ℝ) ^ pPlus * ((k : ℝ) ^ (2 : ℕ) * (k : ℝ) ^ (-pPlus))) := by ring
                _ = _ := by rw [hk2]
          _ ≤ (C₀_dens / (ϱ_rel * (r : ℝ)) ^ 3) * (26 * C_c ^ 2 * criticalA r) *
                ((r : ℝ) ^ pPlus * (r : ℝ) ^ (2 - pPlus)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow hk_pos.le (Nat.cast_le.mpr hkr) (by linarith))
                  (by positivity))
                (by positivity)
          _ = (C₀_dens / (ϱ_rel * (r : ℝ)) ^ 3) * (26 * C_c ^ 2 * (r : ℝ) ^ 2 * criticalA r) := by
              rw [← Real.rpow_add hr_pos, show pPlus + (2 - pPlus) = ((2 : ℕ) : ℝ) by push_cast; ring,
                Real.rpow_natCast]; ring
      have hcard_Icc : ((Finset.Icc 1 r).card : ℝ) = (r : ℝ) := by
        rw [Nat.card_Icc]; exact_mod_cast (by omega : r + 1 - 1 = r)
      calc ∑ k ∈ Finset.Icc 1 r, ∑ y ∈ S1.filter (fun y => supDist y x = k), w y * criticalPair x y
          ≤ ∑ _k ∈ Finset.Icc 1 r,
              (C₀_dens / (ϱ_rel * (r : ℝ)) ^ 3) * (26 * C_c ^ 2 * (r : ℝ) ^ 2 * criticalA r) :=
            Finset.sum_le_sum hshell
        _ = (r : ℝ) * ((C₀_dens / (ϱ_rel * (r : ℝ)) ^ 3) * (26 * C_c ^ 2 * (r : ℝ) ^ 2 * criticalA r)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_Icc]
        _ = 26 * C₀_dens * C_c ^ 2 * (ϱ_rel ^ 3)⁻¹ * criticalA r := by
            field_simp [hϱ_pos.ne', hr_pos.ne']
        _ = 26 * C₀_dens * C_c ^ 2 * H ^ (3 / 200 : ℝ) * criticalA r := by rw [hϱ_inv3]
    calc ∑ y ∈ S, w y * criticalPair x y
        ≤ C₀_dens * (C_c / criticalA 1) * H ^ (3 / 200 : ℝ) * criticalA r +
          26 * C₀_dens * C_c ^ 2 * H ^ (3 / 200 : ℝ) * criticalA r :=
          hsplit.trans (add_le_add hS0 hS1)
      _ = C_tot * H ^ (3 / 200 : ℝ) * criticalA r := by dsimp [C_tot]; ring
  have hsum_xy :
      (∑ x ∈ closedCube z R_100, ∑ y ∈ closedCube z R_100, w x * w y * criticalPair x y) ≤
      C_tot * H ^ (3 / 200 : ℝ) * criticalA r := by
    calc ∑ x ∈ closedCube z R_100, ∑ y ∈ closedCube z R_100, w x * w y * criticalPair x y
        = ∑ x ∈ closedCube z R_100, w x * (∑ y ∈ closedCube z R_100, w y * criticalPair x y) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
      _ ≤ ∑ x ∈ closedCube z R_100, w x * (C_tot * H ^ (3 / 200 : ℝ) * criticalA r) :=
          Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hone_x x hx) (hw_nn x)
      _ = (∑ x ∈ closedCube z R_100, w x) * (C_tot * H ^ (3 / 200 : ℝ) * criticalA r) :=
          (Finset.sum_mul _ _ _).symm
      _ = C_tot * H ^ (3 / 200 : ℝ) * criticalA r := by rw [hw_sum, one_mul]
  have hC_le_Hhalf : C_tot ≤ H ^ (1 / 2 : ℝ) := by
    have hsq : C_tot ^ 2 ≤ H := (le_max_right _ _).trans hH_ge
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_sq hC_tot_pos.le).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hH_pow_le : H ^ (3 / 200 : ℝ) ≤ H ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hH_ge1 (by norm_num)
  have hprod_le_H : C_tot * H ^ (3 / 200 : ℝ) ≤ H := by
    calc C_tot * H ^ (3 / 200 : ℝ)
        ≤ H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ) :=
          mul_le_mul hC_le_Hhalf hH_pow_le (by positivity) (by positivity)
      _ = H ^ ((1 / 2 : ℝ) + (1 / 2 : ℝ)) := (Real.rpow_add hH_pos _ _).symm
      _ = H := by norm_num
  exact hsum_xy.trans (mul_le_mul_of_nonneg_right hprod_le_H hAr_pos.le)

/-- **Proposition A.9 (`order:join`, version 3 TeX lines 746–765):**
Direct specialization of **Theorem A.1 (`ThmA1JoinOne δ`)** and **Theorem A.2 (`ThmA2JoinTwo δ`)**
with `ε = 1 / 300`, `P = q`, `C₁ = 2`, and `K₀ ≥ max 1000 (max C₂_1 C₂_2 + 10)`:
both parts (1) and (2) hold for every `F : FiniteGraph V` intact at `z`
(`IsHomogeneousInCube F ι β z (K₀ * r)`), `ϱ_rel = H ^ (-1/200)`, and every probability `η` on
pairs in `closedCube z ⌊100 * ϱ_rel * r⌋₊` whose marginals have density `≤ C₀_dens / (ϱ_rel * r)^3`. -/
theorem prop_A_9_order_join {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hA1 : ThmA1JoinOne δ)
    (hA2 : ThmA2JoinTwo δ) :
    ∃ (c₀_join : ℝ) (K₀ : ℕ), 0 < c₀_join ∧ 1000 ≤ K₀ ∧
      ∀ (q C₀_dens : ℝ), 1 ≤ q → 0 < C₀_dens →
        ∃ (C_join C₅ H₀ : ℝ), 0 < C_join ∧ 2 ≤ C₅ ∧ 2 ≤ H₀ ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            let N := firstExcessScale β δ
            ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V) (ι : Site → Option V)
              (z z' : Site) (vz vz' : V) (r : ℕ) (H : ℝ),
              H₀ ≤ H → H ^ C₅ ≤ (r : ℝ) → (r : ℝ) ≤ c₀_join * (N : ℝ) →
              Adjacent z z' →
              IsHomogeneousInCube F ι β z (K₀ * r) →
              ι z = some vz → ι z' = some vz' →
              let ϱ_rel : ℝ := H ^ (-(1 / 200 : ℝ))
              let R_100 : ℕ := ⌊100 * ϱ_rel * (r : ℝ)⌋₊
              ∀ (η : Site → Site → ℝ),
                (∀ x y, 0 ≤ η x y) →
                (∀ x y, η x y ≠ 0 → x ∈ closedCube z R_100 ∧ y ∈ closedCube z R_100) →
                (∑ x ∈ closedCube z R_100, ∑ y ∈ closedCube z R_100, η x y = 1) →
                let η₁ : Site → ℝ := fun x => ∑ y ∈ closedCube z R_100, η x y
                let η₂ : Site → ℝ := fun y => ∑ x ∈ closedCube z R_100, η x y
                (∀ x ∈ closedCube z R_100, η₁ x ≤ C₀_dens / (ϱ_rel * (r : ℝ)) ^ 3) →
                (∀ y ∈ closedCube z R_100, η₂ y ≤ C₀_dens / (ϱ_rel * (r : ℝ)) ^ 3) →
                let X_η : (V → Bool) → ℝ := fun σ =>
                  ∑ x ∈ closedCube z R_100, ∑ y ∈ closedCube z R_100,
                    η x y *
                      match ι x, ι y with
                      | some vx, some vy => spin (σ vx) * spin (σ vy)
                      | _, _ => 0
                -- Part (1): two finite measures `α, α' ≥ 0` outside `Q_{10 r}(z)` satisfying floor `(A.9)`
                (∀ (α α' : V → ℝ),
                  (∀ a, 0 ≤ α a) → (∀ a, 0 ≤ α' a) →
                  (∀ x ∈ closedCube z (10 * r), ∀ a, ι x = some a → α a = 0 ∧ α' a = 0) →
                  let V_z : V → ℝ := embeddedUniform ι (closedCube z r)
                  let n_α : ℝ := F.pairMeasure V_z α
                  let n_α' : ℝ := F.pairMeasure V_z α'
                  H ^ (-(2 : ℝ)) * √(criticalA r) * √(F.expect (fun σ => linearSpin α σ ^ 2)) ≤ n_α →
                  H ^ (-(2 : ℝ)) * √(criticalA r) * √(F.expect (fun σ => linearSpin α' σ ^ 2)) ≤ n_α' →
                  F.cov (fun σ => linearSpin α σ * linearSpin α' σ) X_η ≤
                    C_join * (criticalA r / bondNorm (r : ℝ)) *
                      F.cov (fun σ => linearSpin α σ * linearSpin α' σ)
                        (fun σ => spin (σ vz) * spin (σ vz')) +
                    H ^ (-q) * n_α * n_α') ∧
                -- Part (2): two vertices `s, g` outside `Q_{10 r}(z)` taking both relative signs
                (∀ (s g : V),
                  (∀ x ∈ closedCube z (10 * r), ι x ≠ some s ∧ ι x ≠ some g) →
                  0 < signMatchProb F s g → signMatchProb F s g < 1 →
                  let Δ_F (f : (V → Bool) → ℝ) : ℝ :=
                    F.condMeanSign s g true f - F.condMeanSign s g false f
                  Δ_F X_η ≤
                    C_join * (criticalA r / bondNorm (r : ℝ)) *
                      Δ_F (fun σ => spin (σ vz) * spin (σ vz')) +
                    H ^ (-q) * criticalA r) := by
  obtain ⟨c₀_1, C₂_1, hc₀_1, hC₂_1, hThm1⟩ := hA1
  obtain ⟨c₀_2, C₂_2, hc₀_2, hC₂_2, hThm2⟩ := hA2
  let c₀_join : ℝ := min c₀_1 c₀_2
  let K₀ : ℕ := max 1000 (max C₂_1 C₂_2 + 10)
  refine ⟨c₀_join, K₀, lt_min hc₀_1 hc₀_2, le_max_left _ _, ?_⟩
  intro q C₀_dens hq1 hC₀
  obtain ⟨C_1, C₅_1, H₀_1, hC_1, hC₅_1, hH₀_1, hev1⟩ :=
    hThm1 (1 / 300 : ℝ) q 2 (by norm_num) (by norm_num) hq1 (by norm_num)
  obtain ⟨C_2, C₅_2, H₀_2, hC_2, hC₅_2, hH₀_2, hev2⟩ :=
    hThm2 (1 / 300 : ℝ) q 2 (by norm_num) (by norm_num) hq1 (by norm_num)
  obtain ⟨H_crit, hH_crit2, hcrit_energy⟩ :=
    criticalPair_marginal_energy_le_H_criticalA h.critical hC₀
  let C_join : ℝ := max C_1 C_2
  let C₅ : ℝ := max 2 (max C₅_1 C₅_2)
  let H₀ : ℝ := max (max H₀_1 H₀_2) (max H_crit ((200 : ℝ) ^ (600 : ℝ)))
  refine ⟨C_join, C₅, H₀, lt_of_lt_of_le hC_1 (le_max_left _ _), le_max_left _ _,
    hH₀_1.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  filter_upwards [hev1, hev2] with β hβ1 hβ2
  intro N V _ _ F ι z z' vz vz' r H hH_ge hHr hr_N hadj hHom_K0 hιz hιz' ϱ_rel R_100
    η hη_nn hη_supp hη_sum η₁ η₂ hη₁_dens hη₂_dens X_η
  have hH_ge2 : 2 ≤ H := (hH₀_1.trans ((le_max_left _ _).trans (le_max_left _ _))).trans hH_ge
  have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_two hH_ge2
  have hH_ge1 : 1 ≤ H := by linarith
  have hC₅_ge2 : 2 ≤ C₅ := le_max_left _ _
  have hr_ge_H2 : H ^ (2 : ℝ) ≤ (r : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hH_ge1 hC₅_ge2).trans hHr
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ (r : ℝ) :=
      (Real.one_le_rpow hH_ge1 (by norm_num : (0 : ℝ) ≤ 2)).trans hr_ge_H2
    exact_mod_cast this
  have hH_200 : (200 : ℝ) ^ (600 : ℝ) ≤ H :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hH_ge
  -- Show `100 * ϱ_rel ≤ H ^ (-1/300)` and `2 * R_100 ≤ r`:
  have hH_1_600 : (200 : ℝ) ≤ H ^ (1 / 600 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hH_200 (by norm_num : (0 : ℝ) ≤ 1 / 600)
    rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 200),
      show (600 : ℝ) * (1 / 600 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
  have h100_le_300 : 100 * ϱ_rel ≤ H ^ (-(1 / 300 : ℝ)) := by
    have h100_le : (100 : ℝ) ≤ H ^ (1 / 600 : ℝ) := by linarith
    calc 100 * ϱ_rel
        ≤ H ^ (1 / 600 : ℝ) * H ^ (-(1 / 200 : ℝ)) :=
          mul_le_mul_of_nonneg_right h100_le (Real.rpow_nonneg hH_pos.le _)
      _ = H ^ ((1 / 600 : ℝ) + -(1 / 200 : ℝ)) := (Real.rpow_add hH_pos _ _).symm
      _ = H ^ (-(1 / 300 : ℝ)) := by norm_num
  let ϱ_thm : ℕ := ⌊(r : ℝ) * H ^ (-(1 / 300 : ℝ))⌋₊
  have hR100_le_ϱthm : R_100 ≤ ϱ_thm := by
    refine Nat.floor_mono ?_
    calc 100 * ϱ_rel * (r : ℝ)
        = (r : ℝ) * (100 * ϱ_rel) := by ring
      _ ≤ (r : ℝ) * H ^ (-(1 / 300 : ℝ)) :=
          mul_le_mul_of_nonneg_left h100_le_300 (Nat.cast_nonneg r)
  have h2R100_le_r : 2 * R_100 ≤ r := by
    have h200_le : 200 * ϱ_rel ≤ 1 := by
      have h200_pow : (200 : ℝ) ≤ H ^ (1 / 200 : ℝ) :=
        hH_1_600.trans (Real.rpow_le_rpow_of_exponent_le hH_ge1 (by norm_num))
      have hm := mul_le_mul_of_nonneg_right h200_pow (Real.rpow_nonneg hH_pos.le (-(1 / 200 : ℝ)))
      rwa [← Real.rpow_add hH_pos, show (1 / 200 : ℝ) + -(1 / 200 : ℝ) = 0 by norm_num,
        Real.rpow_zero] at hm
    have hreal : ((2 * R_100 : ℕ) : ℝ) ≤ (r : ℝ) := by
      push_cast
      have hfl : (R_100 : ℝ) ≤ 100 * ϱ_rel * (r : ℝ) :=
        Nat.floor_le (by positivity)
      calc (2 : ℝ) * (R_100 : ℝ)
          ≤ 2 * (100 * ϱ_rel * (r : ℝ)) := mul_le_mul_of_nonneg_left hfl zero_le_two
        _ = (200 * ϱ_rel) * (r : ℝ) := by ring
        _ ≤ 1 * (r : ℝ) := mul_le_mul_of_nonneg_right h200_le (Nat.cast_nonneg r)
        _ = (r : ℝ) := one_mul _
    exact_mod_cast hreal
  have hsub_ϱ : closedCube z R_100 ⊆ closedCube z ϱ_thm :=
    AppA1Local261GProof.closedCube_mono z hR100_le_ϱthm
  -- Rewrite sums over `closedCube z ϱ_thm` to `closedCube z R_100`:
  have hη_supp_thm : ∀ x y, η x y ≠ 0 → x ∈ closedCube z ϱ_thm ∧ y ∈ closedCube z ϱ_thm :=
    fun x y hne => ⟨hsub_ϱ (hη_supp x y hne).1, hsub_ϱ (hη_supp x y hne).2⟩
  have hsum_y_eq : ∀ x, ∑ y ∈ closedCube z ϱ_thm, η x y = η₁ x := fun x =>
    (Finset.sum_subset hsub_ϱ fun y _ hy_not => by
      by_contra hne; exact hy_not (hη_supp x y hne).2).symm
  have hsum_x_eq : ∀ y, ∑ x ∈ closedCube z ϱ_thm, η x y = η₂ y := fun y =>
    (Finset.sum_subset hsub_ϱ fun x _ hx_not => by
      by_contra hne; exact hx_not (hη_supp x y hne).1).symm
  have hη_sum_thm : ∑ x ∈ closedCube z ϱ_thm, ∑ y ∈ closedCube z ϱ_thm, η x y = 1 := by
    simp_rw [hsum_y_eq]
    rw [← Finset.sum_subset hsub_ϱ]
    · exact hη_sum
    · intro x _ hx_not
      exact Finset.sum_eq_zero fun y _ => by
        by_contra hne; exact hx_not (hη_supp x y hne).1
  have hX_eq :
      (fun σ : V → Bool =>
        ∑ x ∈ closedCube z ϱ_thm, ∑ y ∈ closedCube z ϱ_thm,
          η x y *
            match ι x, ι y with
            | some vx, some vy => spin (σ vx) * spin (σ vy)
            | _, _ => 0) = X_η := by
    funext σ
    dsimp [X_η]
    have hinner : ∀ x,
        (∑ y ∈ closedCube z ϱ_thm, η x y *
          match ι x, ι y with | some vx, some vy => spin (σ vx) * spin (σ vy) | _, _ => 0) =
        (∑ y ∈ closedCube z R_100, η x y *
          match ι x, ι y with | some vx, some vy => spin (σ vx) * spin (σ vy) | _, _ => 0) :=
      fun x => (Finset.sum_subset hsub_ϱ fun y _ hy_not => by
        have h0 : η x y = 0 := by by_contra hne; exact hy_not (hη_supp x y hne).2
        rw [h0, zero_mul]).symm
    simp_rw [hinner]
    refine (Finset.sum_subset hsub_ϱ fun x _ hx_not => ?_).symm
    exact Finset.sum_eq_zero fun y _ => by
      have h0 : η x y = 0 := by by_contra hne; exact hx_not (hη_supp x y hne).1
      rw [h0, zero_mul]
  -- Marginal critical energies `≤ H * criticalA r ≤ H ^ 2 * criticalA r`:
  have hH_crit_le : H_crit ≤ H := ((le_max_left _ _).trans (le_max_right _ _)).trans hH_ge
  have hH_le_H2 : H ≤ H ^ (2 : ℝ) := by
    calc H = H ^ (1 : ℝ) := (Real.rpow_one H).symm
      _ ≤ H ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hH_ge1 one_le_two
  have hAr_nn : 0 ≤ criticalA r := (h.critical.criticalA_pos r).le
  have hη₁_sum : ∑ x ∈ closedCube z R_100, η₁ x = 1 := hη_sum
  have hη₂_sum : ∑ y ∈ closedCube z R_100, η₂ y = 1 := by
    dsimp [η₂]; rw [Finset.sum_comm]; exact hη_sum
  have hη₁_nn : ∀ x, 0 ≤ η₁ x := fun x => Finset.sum_nonneg fun y _ => hη_nn x y
  have hη₂_nn : ∀ y, 0 ≤ η₂ y := fun y => Finset.sum_nonneg fun x _ => hη_nn x y
  have hE₁ :
      (∑ x ∈ closedCube z ϱ_thm, ∑ y ∈ closedCube z ϱ_thm,
        (∑ y' ∈ closedCube z ϱ_thm, η x y') * (∑ y' ∈ closedCube z ϱ_thm, η y y') *
          criticalPair x y) ≤ H ^ (2 : ℝ) * criticalA r := by
    simp_rw [hsum_y_eq]
    have h1 :
        (∑ x ∈ closedCube z ϱ_thm, ∑ y ∈ closedCube z ϱ_thm, η₁ x * η₁ y * criticalPair x y) =
        (∑ x ∈ closedCube z R_100, ∑ y ∈ closedCube z R_100, η₁ x * η₁ y * criticalPair x y) := by
      have hinner : ∀ x,
          (∑ y ∈ closedCube z ϱ_thm, η₁ x * η₁ y * criticalPair x y) =
          (∑ y ∈ closedCube z R_100, η₁ x * η₁ y * criticalPair x y) := fun x =>
        (Finset.sum_subset hsub_ϱ fun y _ hy_not => by
          have hy0 : η₁ y = 0 := Finset.sum_eq_zero fun y' _ => by
            by_contra hne; exact hy_not (hη_supp y y' hne).1
          rw [hy0, mul_zero, zero_mul]).symm
      simp_rw [hinner]
      refine (Finset.sum_subset hsub_ϱ fun x _ hx_not => ?_).symm
      have hx0 : η₁ x = 0 := Finset.sum_eq_zero fun y' _ => by
        by_contra hne; exact hx_not (hη_supp x y' hne).1
      exact Finset.sum_eq_zero fun _ _ => by rw [hx0, zero_mul, zero_mul]
    rw [h1]
    exact (hcrit_energy z r R_100 H η₁ hr1 h2R100_le_r hH_crit_le hη₁_nn hη₁_sum hη₁_dens).trans
      (mul_le_mul_of_nonneg_right hH_le_H2 hAr_nn)
  have hE₂ :
      (∑ x ∈ closedCube z ϱ_thm, ∑ y ∈ closedCube z ϱ_thm,
        (∑ x' ∈ closedCube z ϱ_thm, η x' x) * (∑ x' ∈ closedCube z ϱ_thm, η x' y) *
          criticalPair x y) ≤ H ^ (2 : ℝ) * criticalA r := by
    simp_rw [hsum_x_eq]
    have h1 :
        (∑ x ∈ closedCube z ϱ_thm, ∑ y ∈ closedCube z ϱ_thm, η₂ x * η₂ y * criticalPair x y) =
        (∑ x ∈ closedCube z R_100, ∑ y ∈ closedCube z R_100, η₂ x * η₂ y * criticalPair x y) := by
      have hinner : ∀ x,
          (∑ y ∈ closedCube z ϱ_thm, η₂ x * η₂ y * criticalPair x y) =
          (∑ y ∈ closedCube z R_100, η₂ x * η₂ y * criticalPair x y) := fun x =>
        (Finset.sum_subset hsub_ϱ fun y _ hy_not => by
          have hy0 : η₂ y = 0 := Finset.sum_eq_zero fun x' _ => by
            by_contra hne; exact hy_not (hη_supp x' y hne).2
          rw [hy0, mul_zero, zero_mul]).symm
      simp_rw [hinner]
      refine (Finset.sum_subset hsub_ϱ fun x _ hx_not => ?_).symm
      have hx0 : η₂ x = 0 := Finset.sum_eq_zero fun x' _ => by
        by_contra hne; exact hx_not (hη_supp x' x hne).2
      exact Finset.sum_eq_zero fun _ _ => by rw [hx0, zero_mul, zero_mul]
    rw [h1]
    exact (hcrit_energy z r R_100 H η₂ hr1 h2R100_le_r hH_crit_le hη₂_nn hη₂_sum hη₂_dens).trans
      (mul_le_mul_of_nonneg_right hH_le_H2 hAr_nn)
  have hHom1 : IsHomogeneousInCube F ι β z (C₂_1 * r) := by
    have hC2_le : C₂_1 ≤ K₀ :=
      ((le_max_left C₂_1 C₂_2).trans (Nat.le_add_right _ 10)).trans (le_max_right _ _)
    exact isHomogeneousInCube_mono (Nat.mul_le_mul hC₂_1 hr1)
      (AppA1Local261GProof.closedCube_mono z (Nat.mul_le_mul_right r hC2_le)) hHom_K0
  have hHom2 : IsHomogeneousInCube F ι β z (C₂_2 * r) := by
    have hC2_le : C₂_2 ≤ K₀ :=
      ((le_max_right C₂_1 C₂_2).trans (Nat.le_add_right _ 10)).trans (le_max_right _ _)
    exact isHomogeneousInCube_mono (Nat.mul_le_mul hC₂_2 hr1)
      (AppA1Local261GProof.closedCube_mono z (Nat.mul_le_mul_right r hC2_le)) hHom_K0
  have hsub_2r : closedCube z (2 * r) ⊆ closedCube z (10 * r) :=
    AppA1Local261GProof.closedCube_mono z (by omega)
  have hd_pos : 0 < bondNorm (r : ℝ) := h.critical.bondNorm_pos (r : ℝ) (by exact_mod_cast hr1)
  constructor
  · -- Part (1): deduce from `ThmA1JoinOne`
    intro α α' hα_nn hα'_nn hα_out V_z n_α n_α' hfl_α hfl_α'
    have hcov_nn : 0 ≤ F.cov (fun σ => linearSpin α σ * linearSpin α' σ)
        (fun σ => spin (σ vz) * spin (σ vz')) := by
      -- Even if `Cov_F` were negative? Wait: on a zero-field ferromagnetic graph `F`,
      -- `linearSpin α * linearSpin α'` is a nonnegative linear combination of `σ_a σ_{a'}`
      -- and `σ_{vz} σ_{vz'}` is a 2-spin product, so `F.cov ≥ 0` by Griffiths II (`gibbsCov_spinProd_nonneg`)!
      unfold FiniteGraph.cov
      have hlin_prod :
          (fun σ : V → Bool => linearSpin α σ * linearSpin α' σ) =
          (fun σ => ∑ a : V, ∑ a' : V, (α a * α' a') * (spin (σ a) * spin (σ a'))) := by
        funext σ; unfold linearSpin
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a' _ => by ring
      have hcov_bilin :
          gibbsCov F.J (fun _ => 0) (fun σ => linearSpin α σ * linearSpin α' σ)
            (fun σ => spin (σ vz) * spin (σ vz')) =
          ∑ a : V, ∑ a' : V, (α a * α' a') *
            gibbsCov F.J (fun _ => 0) (fun σ => spin (σ a) * spin (σ a'))
              (fun σ => spin (σ vz) * spin (σ vz')) := by
        unfold gibbsCov
        rw [hlin_prod]
        have hm1 :
            gibbsMean F.J (fun _ => 0)
              (fun σ => (∑ a : V, ∑ a' : V, (α a * α' a') * (spin (σ a) * spin (σ a'))) *
                (spin (σ vz) * spin (σ vz'))) =
            ∑ a : V, ∑ a' : V, (α a * α' a') *
              gibbsMean F.J (fun _ => 0)
                (fun σ => (spin (σ a) * spin (σ a')) * (spin (σ vz) * spin (σ vz'))) := by
          have hf : (fun σ : V → Bool =>
              (∑ a : V, ∑ a' : V, (α a * α' a') * (spin (σ a) * spin (σ a'))) *
                (spin (σ vz) * spin (σ vz'))) =
              (fun σ => ∑ a : V, ∑ a' : V,
                (α a * α' a') * ((spin (σ a) * spin (σ a')) * (spin (σ vz) * spin (σ vz')))) := by
            funext σ; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a' _ => by ring
          rw [hf, gibbsMean_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [gibbsMean_sum]
          exact Finset.sum_congr rfl fun a' _ => gibbsMean_const_mul _ _ _ _
        have hm2 :
            gibbsMean F.J (fun _ => 0)
              (fun σ => ∑ a : V, ∑ a' : V, (α a * α' a') * (spin (σ a) * spin (σ a'))) =
            ∑ a : V, ∑ a' : V, (α a * α' a') *
              gibbsMean F.J (fun _ => 0) (fun σ => spin (σ a) * spin (σ a')) := by
          rw [gibbsMean_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [gibbsMean_sum]
          exact Finset.sum_congr rfl fun a' _ => gibbsMean_const_mul _ _ _ _
        rw [hm1, hm2, Finset.sum_mul]
        simp_rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring
      rw [hcov_bilin]
      refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun a' _ =>
        mul_nonneg (mul_nonneg (hα_nn a) (hα'_nn a')) ?_
      have hsp1 : (spinProd (Pi.single a 1 + Pi.single a' 1) : (V → Bool) → ℝ) =
          (fun σ => spin (σ a) * spin (σ a')) := by
        funext σ; rw [spinProd_add, spinProd_single, spinProd_single]
      have hsp2 : (spinProd (Pi.single vz 1 + Pi.single vz' 1) : (V → Bool) → ℝ) =
          (fun σ => spin (σ vz) * spin (σ vz')) := by
        funext σ; rw [spinProd_add, spinProd_single, spinProd_single]
      rw [← hsp1, ← hsp2]
      exact gibbsCov_spinProd_nonneg F.J F.nonneg (fun _ => 0) (fun _ => le_rfl) _ _
    have h1 := hβ1 F ι z z' vz vz' r H
      (((le_max_left _ _).trans (le_max_left _ _)).trans hH_ge)
      ((Real.rpow_le_rpow_of_exponent_le hH_ge1
        ((le_max_left _ _).trans (le_max_right _ _))).trans hHr)
      (hr_N.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg N)))
      hadj hHom1 hιz hιz' η hη_nn hη_supp_thm hη_sum_thm hE₁ hE₂
      α α' hα_nn hα'_nn (fun x hx a hιa => hα_out x (hsub_2r hx) a hιa) hfl_α hfl_α'
    change F.cov (fun σ => linearSpin α σ * linearSpin α' σ)
        (fun σ : V → Bool =>
          ∑ x ∈ closedCube z ϱ_thm, ∑ y ∈ closedCube z ϱ_thm,
            η x y *
              match ι x, ι y with
              | some vx, some vy => spin (σ vx) * spin (σ vy)
              | _, _ => 0) ≤
      C_1 * (criticalA r / bondNorm (r : ℝ)) *
        F.cov (fun σ => linearSpin α σ * linearSpin α' σ)
          (fun σ => spin (σ vz) * spin (σ vz')) +
      H ^ (-q) * n_α * n_α' at h1
    rw [hX_eq] at h1
    refine h1.trans (add_le_add ?_ le_rfl)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C_1 C_2) (div_nonneg hAr_nn hd_pos.le))
      hcov_nn
  · -- Part (2): deduce from `ThmA2JoinTwo`
    intro s g hsg_out hp0 hp1 Δ_F
    have hdelta_nn : 0 ≤ Δ_F (fun σ => spin (σ vz) * spin (σ vz')) := by
      -- By `cov_spin_pair_eq_two_p_one_sub_p_delta` and Griffiths II (`gibbsCov_spinProd_nonneg`),
      -- `2 p (1 - p) * Δ_F(σ_{vz} σ_{vz'}) = Cov_F(σ_s σ_g, σ_{vz} σ_{vz'}) ≥ 0`!
      have hcov_eq := cov_spin_pair_eq_two_p_one_sub_p_delta F s g
        (fun σ => spin (σ vz) * spin (σ vz')) hp0 hp1
      dsimp only at hcov_eq
      have hcov_nn : 0 ≤ F.cov (fun σ => spin (σ s) * spin (σ g))
          (fun σ => spin (σ vz) * spin (σ vz')) := by
        unfold FiniteGraph.cov
        have hsp1 : (spinProd (Pi.single s 1 + Pi.single g 1) : (V → Bool) → ℝ) =
            (fun σ => spin (σ s) * spin (σ g)) := by
          funext σ; rw [spinProd_add, spinProd_single, spinProd_single]
        have hsp2 : (spinProd (Pi.single vz 1 + Pi.single vz' 1) : (V → Bool) → ℝ) =
            (fun σ => spin (σ vz) * spin (σ vz')) := by
          funext σ; rw [spinProd_add, spinProd_single, spinProd_single]
        rw [← hsp1, ← hsp2]
        exact gibbsCov_spinProd_nonneg F.J F.nonneg (fun _ => 0) (fun _ => le_rfl) _ _
      rw [hcov_eq] at hcov_nn
      have hp_pos : 0 < 2 * signMatchProb F s g * (1 - signMatchProb F s g) :=
        mul_pos (mul_pos zero_lt_two hp0) (sub_pos.mpr hp1)
      exact nonneg_of_mul_nonneg_right hcov_nn hp_pos
    have h2 := hβ2 F ι z z' vz vz' r H
      (((le_max_right _ _).trans (le_max_left _ _)).trans hH_ge)
      ((Real.rpow_le_rpow_of_exponent_le hH_ge1
        ((le_max_right _ _).trans (le_max_right _ _))).trans hHr)
      (hr_N.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg N)))
      hadj hHom2 hιz hιz' η hη_nn hη_supp_thm hη_sum_thm hE₁ hE₂
      s g (fun x hx => hsg_out x (hsub_2r hx)) hp0 hp1
    change Δ_F (fun σ : V → Bool =>
        ∑ x ∈ closedCube z ϱ_thm, ∑ y ∈ closedCube z ϱ_thm,
          η x y *
            match ι x, ι y with
            | some vx, some vy => spin (σ vx) * spin (σ vy)
            | _, _ => 0) ≤
      C_2 * (criticalA r / bondNorm (r : ℝ)) *
        Δ_F (fun σ => spin (σ vz) * spin (σ vz')) +
      H ^ (-q) * criticalA r at h2
    rw [hX_eq] at h2
    refine h2.trans (add_le_add ?_ le_rfl)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right C_1 C_2) (div_nonneg hAr_nn hd_pos.le))
      hdelta_nn

/-! ### 4. Lemma A.11 (`order:own`, version 3 TeX lines 783–821) -/

/-- Cauchy–Schwarz inequality for finite `gibbsMean`. -/
lemma gibbsMean_mul_sq_le {V : Type*} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (g : V → ℝ) (f₁ f₂ : (V → Bool) → ℝ) :
    (gibbsMean J g (fun σ => f₁ σ * f₂ σ)) ^ 2 ≤
      gibbsMean J g (fun σ => f₁ σ ^ 2) * gibbsMean J g (fun σ => f₂ σ ^ 2) := by
  have hZ := partitionFn_pos J g
  let a : (V → Bool) → ℝ := fun σ => √(weight J g σ) * f₁ σ
  let b : (V → Bool) → ℝ := fun σ => √(weight J g σ) * f₂ σ
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hab : ∀ σ : V → Bool, a σ * b σ = weight J g σ * (f₁ σ * f₂ σ) := fun σ => by
    dsimp [a, b]
    calc (√(weight J g σ) * f₁ σ) * (√(weight J g σ) * f₂ σ)
        = (√(weight J g σ) * √(weight J g σ)) * (f₁ σ * f₂ σ) := by ring
      _ = weight J g σ * (f₁ σ * f₂ σ) := by
          rw [Real.mul_self_sqrt (weight_pos J g σ).le]
  have ha2 : ∀ σ : V → Bool, a σ ^ 2 = weight J g σ * f₁ σ ^ 2 := fun σ => by
    dsimp [a]; rw [mul_pow, Real.sq_sqrt (weight_pos J g σ).le]
  have hb2 : ∀ σ : V → Bool, b σ ^ 2 = weight J g σ * f₂ σ ^ 2 := fun σ => by
    dsimp [b]; rw [mul_pow, Real.sq_sqrt (weight_pos J g σ).le]
  simp_rw [hab, ha2, hb2] at hcs
  unfold gibbsMean
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right hcs (sq_nonneg _)

lemma abs_gibbsMean_mul_le_sqrt {V : Type*} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (g : V → ℝ) (f₁ f₂ : (V → Bool) → ℝ) :
    |gibbsMean J g (fun σ => f₁ σ * f₂ σ)| ≤
      √(gibbsMean J g (fun σ => f₁ σ ^ 2)) * √(gibbsMean J g (fun σ => f₂ σ ^ 2)) := by
  have hnn1 : 0 ≤ gibbsMean J g (fun σ => f₁ σ ^ 2) :=
    div_nonneg (Finset.sum_nonneg fun σ _ => mul_nonneg (weight_pos J g σ).le (sq_nonneg _))
      (partitionFn_pos J g).le
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hnn1]
  exact Real.sqrt_le_sqrt (gibbsMean_mul_sq_le J g f₁ f₂)

lemma gibbsMean_abs_le_sqrt_sq {V : Type*} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (g : V → ℝ) (f : (V → Bool) → ℝ) :
    gibbsMean J g (fun σ => |f σ|) ≤ √(gibbsMean J g (fun σ => f σ ^ 2)) := by
  have h1 := abs_gibbsMean_mul_le_sqrt J g (fun σ => |f σ|) (fun _ => 1)
  have hnn : 0 ≤ gibbsMean J g (fun σ => |f σ|) :=
    div_nonneg (Finset.sum_nonneg fun σ _ => mul_nonneg (weight_pos J g σ).le (abs_nonneg _))
      (partitionFn_pos J g).le
  simp only [mul_one, sq_abs, one_pow, gibbsMean_const, Real.sqrt_one] at h1
  rwa [abs_of_nonneg hnn] at h1

private lemma abs_exp_sub_one_le {M u : ℝ} (hM : 0 ≤ M) (hu : |u| ≤ M) :
    |Real.exp u - 1| ≤ Real.exp M * |u| := by
  rcases le_or_gt 0 u with hu0 | hu0
  · have hexp1 : 1 ≤ Real.exp u := Real.one_le_exp hu0
    rw [abs_of_nonneg (sub_nonneg.mpr hexp1), abs_of_nonneg hu0]
    have h1 := Real.add_one_le_exp (-u)
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos u).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
    have h3 : Real.exp u - 1 ≤ Real.exp u * u := by linarith
    exact h3.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp hu).2) hu0)
  · have hexp1 : Real.exp u < 1 := Real.exp_lt_one_iff.mpr hu0
    rw [abs_of_neg (sub_neg.mpr hexp1), abs_of_neg hu0, neg_sub]
    have h1 : 1 - Real.exp u ≤ -u := by linarith [Real.add_one_le_exp u]
    have hM1 : 1 ≤ Real.exp M := Real.one_le_exp hM
    nlinarith

/-- Discrete Markov tower identity for `boxExpect β Λ g`:
if `W ⊆ Λ`, all neighbors of `W` lie inside `Λ`, `g` vanishes on `W`, `F` depends only on `W`, and
`G` depends only on `Λ \ W`, then conditioning on `Λ \ W` replaces `F` by its conditional mean on `W`. -/
theorem boxExpect_cond_subcube (β : ℝ) {W Λ : Finset Site} (g : Site → ℝ)
    (hWΛ : W ⊆ Λ) (hnb : ∀ x ∈ W, neighbours x ⊆ Λ) (hg0 : ∀ x ∈ W, g x = 0)
    (F G : (Site → Bool) → ℝ)
    (hF : ∀ τ₁ τ₂ : Site → Bool, (∀ x ∈ W, τ₁ x = τ₂ x) → F τ₁ = F τ₂)
    (hG : ∀ τ₁ τ₂ : Site → Bool, (∀ y ∈ Λ \ W, τ₁ y = τ₂ y) → G τ₁ = G τ₂) :
    boxExpect β Λ g (fun τ => F τ * G τ) =
      boxExpect β Λ g (fun τ =>
        boxExpect β W (boundaryField β W (fun y => spin (τ y))) F * G τ) := by
  classical
  let p : Λ → Prop := fun a => a.1 ∈ W
  let join := (Equiv.piEquivPiSubtypeProd p (fun _ => Bool)).symm
  let emb : W ≃ {a : Λ // p a} :=
    { toFun := fun q => ⟨⟨q.1, hWΛ q.2⟩, q.2⟩
      invFun := fun a => ⟨a.1.1, a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hJ_symm : ∀ a b : Λ, coupling β a.1 b.1 = coupling β b.1 a.1 := fun a b => by
    have hadj : Adjacent a.1 b.1 ↔ Adjacent b.1 a.1 := by
      unfold Adjacent
      have : (∑ i : Fin 3, |a.1 i - b.1 i|) = ∑ i : Fin 3, |b.1 i - a.1 i| :=
        Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
      rw [this]
    unfold coupling
    by_cases h : Adjacent a.1 b.1
    · have h' : Adjacent b.1 a.1 := hadj.mp h
      simp only [h, h', ↓reduceIte]
    · have h' : ¬ Adjacent b.1 a.1 := fun hb => h (hadj.mpr hb)
      simp only [h, h', ↓reduceIte]
  let τ_out (η : {a : Λ // ¬ p a} → Bool) : Site → Bool :=
    fun y => if hy : y ∈ Λ then (if hp : y ∈ W then true else η ⟨⟨y, hy⟩, hp⟩) else true
  let F_in : ({a : Λ // p a} → Bool) → ℝ :=
    fun ξ => F (fun x => if hx : x ∈ W then ξ (emb ⟨x, hx⟩) else true)
  let G_out : ({a : Λ // ¬ p a} → Bool) → ℝ := fun η => G (τ_out η)
  let C_out : ({a : Λ // ¬ p a} → Bool) → ℝ :=
    fun η => boxExpect β W (boundaryField β W (fun y => spin (τ_out η y))) F
  have hF_eq : ∀ σ : Λ → Bool, F (extend Λ σ) = F_in (fun a => σ a.1) := fun σ =>
    hF _ _ fun x hx => by
      have hxΛ : x ∈ Λ := hWΛ hx
      dsimp [F_in, emb]; simp [extend, hx, hxΛ]
  have hG_eq : ∀ σ : Λ → Bool, G (extend Λ σ) = G_out (fun a => σ a.1) := fun σ =>
    hG _ _ fun y hy => by
      obtain ⟨hyΛ, hyW⟩ := Finset.mem_sdiff.mp hy
      dsimp [G_out, τ_out]; simp [extend, hyΛ, hyW]
  have hC_eq : ∀ σ : Λ → Bool,
      boxExpect β W (boundaryField β W (fun y => spin (extend Λ σ y))) F =
      C_out (fun a => σ a.1) := by
    intro σ
    dsimp [C_out]; unfold boxExpect
    congr 1; funext u
    unfold boundaryField; congr 1
    refine Finset.sum_congr rfl fun y hy => ?_
    obtain ⟨hy_nb, hy_notW⟩ := Finset.mem_sdiff.mp hy
    have hyΛ : y ∈ Λ := hnb u.1 u.2 hy_nb
    dsimp [τ_out]; simp [extend, hyΛ, hy_notW]
  -- Match `inducedField` on `{a : Λ // p a}` with `boundaryField β W (spin ∘ τ_out η)`:
  have hind_eq : ∀ (η : {a : Λ // ¬ p a} → Bool) (u : W),
      boundaryField β W (fun y => spin (τ_out η y)) u.1 =
      inducedField p (fun a b : Λ => coupling β a.1 b.1) (fun a : Λ => g a.1) η (emb u) := by
    intro η u
    unfold inducedField boundaryField
    simp only [emb, Equiv.coe_fn_mk]
    rw [hg0 u.1 u.2, zero_add, Finset.mul_sum]
    have h1 : (∑ v : {a : Λ // ¬ p a}, coupling β u.1 v.1.1 * spin (η v)) =
        ∑ v ∈ Finset.univ.filter (fun v : {a : Λ // ¬ p a} => Adjacent u.1 v.1.1),
          β * spin (η v) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      unfold coupling; split_ifs <;> ring
    rw [h1]
    refine Finset.sum_bij
      (fun (y : Site) (hy : y ∈ neighbours u.1 \ W) =>
        have hyΛ : y ∈ Λ := hnb u.1 u.2 (Finset.mem_sdiff.mp hy).1
        (⟨⟨y, hyΛ⟩, (Finset.mem_sdiff.mp hy).2⟩ : {a : Λ // ¬ p a}))
      (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (AppA1Local261GProof.mem_neighbours_iff_adjacent u.1 y).mp (Finset.mem_sdiff.mp hy).1⟩)
      (fun y₁ _ y₂ _ heq => congrArg (fun v => v.1.1) heq)
      (fun v hv => by
        have hadj := (Finset.mem_filter.mp hv).2
        exact ⟨v.1.1, Finset.mem_sdiff.mpr
          ⟨(AppA1Local261GProof.mem_neighbours_iff_adjacent u.1 v.1.1).mpr hadj, v.2⟩, rfl⟩)
      (fun y hy => by
        obtain ⟨hy_nb, hy_notW⟩ := Finset.mem_sdiff.mp hy
        have hyΛ : y ∈ Λ := hnb u.1 u.2 hy_nb
        dsimp [τ_out]; simp [hyΛ, hy_notW])
  have hcond_rel : ∀ η : {a : Λ // ¬ p a} → Bool,
      gibbsMean (fun a b : {a : Λ // p a} => coupling β a.1.1 b.1.1)
        (inducedField p (fun a b : Λ => coupling β a.1 b.1) (fun a : Λ => g a.1) η) F_in =
      C_out η := by
    intro η
    have hrel := gibbsMean_relabel emb
      (fun u v : W => coupling β u.1 v.1)
      (fun a b : {a : Λ // p a} => coupling β a.1.1 b.1.1)
      (fun u : W => boundaryField β W (fun y => spin (τ_out η y)) u.1)
      (inducedField p (fun a b : Λ => coupling β a.1 b.1) (fun a : Λ => g a.1) η)
      (fun _ _ => rfl) (hind_eq η) F_in
    rw [← hrel]
    dsimp [C_out]; unfold boxExpect; rfl
  change gibbsMean (fun u v : Λ => coupling β u.1 v.1) (fun u : Λ => g u.1)
      (fun σ => F (extend Λ σ) * G (extend Λ σ)) =
    gibbsMean (fun u v : Λ => coupling β u.1 v.1) (fun u : Λ => g u.1)
      (fun σ => boxExpect β W (boundaryField β W (fun y => spin (extend Λ σ y))) F *
        G (extend Λ σ))
  unfold gibbsMean
  congr 1
  have hlhs_rw :
      (∑ σ : Λ → Bool, weight (fun u v : Λ => coupling β u.1 v.1) (fun u : Λ => g u.1) σ *
        (F (extend Λ σ) * G (extend Λ σ))) =
      ∑ σ : Λ → Bool, weight (fun u v : Λ => coupling β u.1 v.1) (fun u : Λ => g u.1) σ *
        (F_in (fun a => σ a.1) * G_out (fun a => σ a.1)) :=
    Finset.sum_congr rfl fun σ _ => by rw [hF_eq σ, hG_eq σ]
  have hrhs_rw :
      (∑ σ : Λ → Bool, weight (fun u v : Λ => coupling β u.1 v.1) (fun u : Λ => g u.1) σ *
        (boxExpect β W (boundaryField β W (fun y => spin (extend Λ σ y))) F * G (extend Λ σ))) =
      ∑ σ : Λ → Bool, weight (fun u v : Λ => coupling β u.1 v.1) (fun u : Λ => g u.1) σ *
        ((fun _ : {a : Λ // p a} → Bool => (1 : ℝ)) (fun a => σ a.1) *
          (fun η => C_out η * G_out η) (fun a => σ a.1)) :=
    Finset.sum_congr rfl fun σ _ => by dsimp only; rw [hC_eq σ, hG_eq σ, one_mul]
  rw [hlhs_rw, hrhs_rw,
    sum_weight_split p _ hJ_symm _ F_in G_out,
    sum_weight_split p _ hJ_symm _ (fun _ => 1) (fun η => C_out η * G_out η)]
  refine Finset.sum_congr rfl fun η _ => ?_
  congr 1
  have hcr := hcond_rel η
  unfold gibbsMean partitionFn at hcr
  have hZ_in := partitionFn_pos (fun a b : {a : Λ // p a} => coupling β a.1.1 b.1.1)
    (inducedField p (fun a b : Λ => coupling β a.1 b.1) (fun a : Λ => g a.1) η)
  unfold partitionFn at hZ_in
  have hsum_eq :
      (∑ ξ, weight (fun a b : {a : Λ // p a} => coupling β a.1.1 b.1.1)
        (inducedField p (fun a b : Λ => coupling β a.1 b.1) (fun a : Λ => g a.1) η) ξ * F_in ξ) =
      C_out η * ∑ ξ, weight (fun a b : {a : Λ // p a} => coupling β a.1.1 b.1.1)
        (inducedField p (fun a b : Λ => coupling β a.1 b.1) (fun a : Λ => g a.1) η) ξ :=
    (div_eq_iff hZ_in.ne').mp hcr
  simp only [mul_one, hsum_eq]; ring

/-- `assignmentMass` on `couplingLaw J_c Λ g_c` equals the indicator `gibbsMean` and is strictly positive
for `S ⊆ Λ`. -/
lemma assignmentMass_couplingLaw_eq (J_c : Site → Site → ℝ) (Λ S : Finset Site)
    (g_c : Site → ℝ) (τ : Site → Bool) (hSΛ : S ⊆ Λ) :
    assignmentMass (couplingLaw J_c Λ g_c : Measure (Site → Bool)) S τ =
      gibbsMean (fun u v : Λ => J_c u.1 v.1) (fun u : Λ => g_c u.1)
        (fun ξ => if ∀ x ∈ S, extend Λ ξ x = τ x then 1 else 0) ∧
    0 < assignmentMass (couplingLaw J_c Λ g_c : Measure (Site → Bool)) S τ := by
  classical
  let E : Set (Site → Bool) := {σ : Site → Bool | ∀ x ∈ S, σ x = τ x}
  have hE_meas : MeasurableSet E := by
    have hEq : E = ⋂ x ∈ S, (fun σ : Site → Bool => σ x) ⁻¹' {τ x} := by ext σ; simp [E]
    rw [hEq]
    exact MeasurableSet.biInter S.countable_toSet fun x _ =>
      measurable_pi_apply x (measurableSet_singleton (τ x))
  have hZ := partitionFn_pos (fun u v : Λ => J_c u.1 v.1) (fun u : Λ => g_c u.1)
  have hval : assignmentMass (couplingLaw J_c Λ g_c : Measure (Site → Bool)) S τ =
      gibbsMean (fun u v : Λ => J_c u.1 v.1) (fun u : Λ => g_c u.1)
        (fun ξ => if ∀ x ∈ S, extend Λ ξ x = τ x then 1 else 0) := by
    unfold assignmentMass Measure.real
    change ((∑ ξ : Λ → Bool,
      ENNReal.ofReal (weight (fun u v : Λ => J_c u v) (fun u : Λ => g_c u) ξ /
        partitionFn (fun u v : Λ => J_c u v) (fun u : Λ => g_c u)) •
      Measure.dirac (extend Λ ξ)) E).toReal = _
    rw [Measure.coe_finsetSum, Finset.sum_apply]
    have hterm : ∀ ξ : Λ → Bool,
        (ENNReal.ofReal (weight (fun u v : Λ => J_c u v) (fun u : Λ => g_c u) ξ /
          partitionFn (fun u v : Λ => J_c u v) (fun u : Λ => g_c u)) •
          Measure.dirac (extend Λ ξ)) E =
        ENNReal.ofReal ((weight (fun u v : Λ => J_c u v) (fun u : Λ => g_c u) ξ *
          (if ∀ x ∈ S, extend Λ ξ x = τ x then 1 else 0)) /
          partitionFn (fun u v : Λ => J_c u v) (fun u : Λ => g_c u)) := by
      intro ξ
      rw [Measure.smul_apply, Measure.dirac_apply' _ hE_meas, smul_eq_mul]
      split_ifs with hall
      · have hmem : extend Λ ξ ∈ E := hall
        simp [Set.indicator_of_mem hmem]
      · have hmem : extend Λ ξ ∉ E := hall
        simp [Set.indicator_of_notMem hmem]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg fun ξ _ =>
        div_nonneg (mul_nonneg (weight_pos _ _ ξ).le (by split_ifs <;> positivity)) hZ.le,
      ← Finset.sum_div,
      ENNReal.toReal_ofReal (div_nonneg (Finset.sum_nonneg fun ξ _ =>
        mul_nonneg (weight_pos _ _ ξ).le (by split_ifs <;> positivity)) hZ.le)]
    rfl
  refine ⟨hval, ?_⟩
  rw [hval]
  unfold gibbsMean
  refine div_pos ?_ hZ
  let ξ₀ : Λ → Bool := fun u => τ u.1
  have hξ₀ : ∀ x ∈ S, extend Λ ξ₀ x = τ x := fun x hx => by
    have hxΛ : x ∈ Λ := hSΛ hx
    simp [extend, hxΛ, ξ₀]
  let f_ind : (Λ → Bool) → ℝ := fun ξ =>
    weight (fun u v : Λ => J_c u.1 v.1) (fun u : Λ => g_c u.1) ξ *
      (if ∀ x ∈ S, extend Λ ξ x = τ x then (1 : ℝ) else 0)
  have hpos₀ : 0 < f_ind ξ₀ := by
    dsimp [f_ind]; split_ifs
    simpa only [mul_one] using weight_pos _ _ ξ₀
  exact lt_of_lt_of_le hpos₀ (Finset.single_le_sum (f := f_ind)
    (fun ξ _ => mul_nonneg (weight_pos _ _ ξ).le (by split_ifs <;> positivity))
    (Finset.mem_univ ξ₀))

/-- Conditional transfer from `boxLaw β Λ 0` to `boxExpect β W (boundaryField β W (spin ∘ τ_D))`
via `logOdds` between `B ⊆ W` and `D = outerBoundary W ⊆ Λ \ W`:
1. If `|logOdds| ≤ M` (`0 ≤ M`) and `Φ ≥ 0` depends only on `B`, then
   `exp(-M) * boxExpect β Λ 0 Φ ≤ boxExpect β W (boundaryField β W (spin ∘ τ_D)) Φ ≤ exp(M) * boxExpect β Λ 0 Φ`.
2. If `|logOdds| ≤ ε` (`0 ≤ ε ≤ M`) and `Z` depends only on `B` with `boxExpect β Λ 0 Z = 0`, then
   `|boxExpect β W (boundaryField β W (spin ∘ τ_D)) Z| ≤ exp(M) * ε * boxExpect β Λ 0 |Z|`. -/
theorem logOdds_cond_transfer (β : ℝ) {B W Λ : Finset Site}
    (hBW : B ⊆ W) (hWΛ : W ⊆ Λ) (hnb : ∀ x ∈ W, neighbours x ⊆ Λ) :
    let D := outerBoundary W
    (∀ {M : ℝ}, 0 ≤ M →
      (∀ τ : Site → Bool, |logOdds (boxLaw β Λ 0 : Measure (Site → Bool)) B D τ| ≤ M) →
      ∀ (Φ : (Site → Bool) → ℝ) (τ_D : Site → Bool),
        (∀ τ, 0 ≤ Φ τ) →
        (∀ τ₁ τ₂ : Site → Bool, (∀ x ∈ B, τ₁ x = τ₂ x) → Φ τ₁ = Φ τ₂) →
        Real.exp (-M) * boxExpect β Λ 0 Φ ≤
          boxExpect β W (boundaryField β W (fun y => spin (τ_D y))) Φ ∧
        boxExpect β W (boundaryField β W (fun y => spin (τ_D y))) Φ ≤
          Real.exp M * boxExpect β Λ 0 Φ) ∧
    (∀ {ε M : ℝ}, 0 ≤ ε → ε ≤ M →
      (∀ τ : Site → Bool, |logOdds (boxLaw β Λ 0 : Measure (Site → Bool)) B D τ| ≤ ε) →
      ∀ (Z : (Site → Bool) → ℝ) (τ_D : Site → Bool),
        (∀ τ₁ τ₂ : Site → Bool, (∀ x ∈ B, τ₁ x = τ₂ x) → Z τ₁ = Z τ₂) →
        boxExpect β Λ 0 Z = 0 →
        |boxExpect β W (boundaryField β W (fun y => spin (τ_D y))) Z| ≤
          Real.exp M * ε * boxExpect β Λ 0 (fun τ => |Z τ|)) := by
  classical
  intro D
  have hBΛ : B ⊆ Λ := hBW.trans hWΛ
  have hD_sub : D ⊆ Λ \ W := by
    intro y hy
    obtain ⟨hy_nb_all, hy_notW⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨x, hxW, hy_nb⟩ := Finset.mem_biUnion.mp hy_nb_all
    exact Finset.mem_sdiff.mpr ⟨hnb x hxW hy_nb, hy_notW⟩
  have hDΛ : D ⊆ Λ := hD_sub.trans Finset.sdiff_subset
  have hBD_sub : B ∪ D ⊆ Λ := Finset.union_subset hBΛ hDΛ
  have hdisj : Disjoint B D := Finset.disjoint_left.mpr fun x hxB hxD =>
    (Finset.mem_sdiff.mp (hD_sub hxD)).2 (hBW hxB)
  -- Express `boxExpect β W (boundaryField β W (spin ∘ τ_D)) Ψ` in terms of `assignmentMass`:
  have hcond_formula : ∀ (Ψ : (Site → Bool) → ℝ) (τ_D : Site → Bool),
      (∀ τ₁ τ₂ : Site → Bool, (∀ x ∈ B, τ₁ x = τ₂ x) → Ψ τ₁ = Ψ τ₂) →
      boxExpect β W (boundaryField β W (fun y => spin (τ_D y))) Ψ =
        ∑ α : B → Bool, Ψ (extend B α) *
          (assignmentMass (boxLaw β Λ 0 : Measure _) (B ∪ D)
            (fun z => if hz : z ∈ B then α ⟨z, hz⟩ else τ_D z) /
           assignmentMass (boxLaw β Λ 0 : Measure _) D τ_D) ∧
      boxExpect β Λ 0 Ψ =
        ∑ α : B → Bool, Ψ (extend B α) *
          assignmentMass (boxLaw β Λ 0 : Measure _) B
            (fun z => if hz : z ∈ B then α ⟨z, hz⟩ else τ_D z) := by
    intro Ψ τ_D hΨ
    let ind_D : (Site → Bool) → ℝ := fun τ => if ∀ y ∈ D, τ y = τ_D y then 1 else 0
    have hΨ_W : ∀ τ₁ τ₂ : Site → Bool, (∀ x ∈ W, τ₁ x = τ₂ x) → Ψ τ₁ = Ψ τ₂ :=
      fun τ₁ τ₂ hEq => hΨ τ₁ τ₂ fun x hx => hEq x (hBW hx)
    have hindD_out : ∀ τ₁ τ₂ : Site → Bool, (∀ y ∈ Λ \ W, τ₁ y = τ₂ y) → ind_D τ₁ = ind_D τ₂ := by
      intro τ₁ τ₂ hEq; dsimp [ind_D]
      have hiff : (∀ y ∈ D, τ₁ y = τ_D y) ↔ (∀ y ∈ D, τ₂ y = τ_D y) :=
        ⟨fun h y hy => (hEq y (hD_sub hy)).symm.trans (h y hy),
         fun h y hy => (hEq y (hD_sub hy)).trans (h y hy)⟩
      exact if_congr hiff rfl rfl
    have htower := boxExpect_cond_subcube β 0 hWΛ hnb (fun _ _ => rfl)
      Ψ ind_D hΨ_W hindD_out
    have hconst_on_D :
        (fun τ : Site → Bool =>
          boxExpect β W (boundaryField β W (fun y => spin (τ y))) Ψ * ind_D τ) =
        (fun τ => boxExpect β W (boundaryField β W (fun y => spin (τ_D y))) Ψ * ind_D τ) := by
      funext τ; dsimp [ind_D]
      split_ifs with h
      · simp only [mul_one]
        unfold boxExpect; congr 1; funext u
        unfold boundaryField; congr 1
        refine Finset.sum_congr rfl fun y hy => ?_
        have hyD : y ∈ D := Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨u.1, u.2, (Finset.mem_sdiff.mp hy).1⟩,
           (Finset.mem_sdiff.mp hy).2⟩
        dsimp only
        rw [h y hyD]
      · simp only [mul_zero]
    rw [hconst_on_D] at htower
    have hrhs_tower :
        boxExpect β Λ 0 (fun τ =>
          boxExpect β W (boundaryField β W (fun y => spin (τ_D y))) Ψ * ind_D τ) =
        boxExpect β W (boundaryField β W (fun y => spin (τ_D y))) Ψ *
          assignmentMass (boxLaw β Λ 0 : Measure _) D τ_D := by
      have h1 : boxExpect β Λ 0 (fun τ =>
          boxExpect β W (boundaryField β W (fun y => spin (τ_D y))) Ψ * ind_D τ) =
          boxExpect β W (boundaryField β W (fun y => spin (τ_D y))) Ψ *
            boxExpect β Λ 0 ind_D := gibbsMean_const_mul _ _ _ _
      rw [h1]; congr 1
      exact (assignmentMass_couplingLaw_eq (coupling β) Λ D 0 τ_D hDΛ).1.symm
    have hPD_pos : 0 < assignmentMass (boxLaw β Λ 0 : Measure _) D τ_D :=
      (assignmentMass_couplingLaw_eq (coupling β) Λ D 0 τ_D hDΛ).2
    -- Partition of unity of `Ψ` over `α : B → Bool`:
    have hpart_Ψ : ∀ τ : Site → Bool,
        Ψ τ = ∑ α : B → Bool, Ψ (extend B α) * (if ∀ x : B, τ x.1 = α x then 1 else 0) := by
      intro τ
      let α₀ : B → Bool := fun x => τ x.1
      rw [Finset.sum_eq_single α₀
        (fun α _ hne => by
          split_ifs with hall
          · exact absurd (funext fun x => (hall x).symm) hne
          · exact mul_zero _)
        (fun h0 => absurd (Finset.mem_univ _) h0)]
      have hall₀ : ∀ x : B, τ x.1 = α₀ x := fun _ => rfl
      split_ifs
      rw [mul_one]
      exact hΨ τ (extend B α₀) fun x hx => by simp [extend, hx, α₀]
    let τ_α (α : B → Bool) : Site → Bool := fun z => if hz : z ∈ B then α ⟨z, hz⟩ else τ_D z
    have hPB_eq : ∀ α : B → Bool,
        boxExpect β Λ 0 (fun τ => if ∀ x : B, τ x.1 = α x then (1 : ℝ) else 0) =
        assignmentMass (boxLaw β Λ 0 : Measure _) B (τ_α α) := by
      intro α
      unfold boxLaw
      rw [(assignmentMass_couplingLaw_eq (coupling β) Λ B 0 (τ_α α) hBΛ).1]
      unfold boxExpect; congr 1; funext ξ; dsimp only
      have hiff : (∀ x : B, extend Λ ξ x.1 = α x) ↔ (∀ x ∈ B, extend Λ ξ x = τ_α α x) :=
        ⟨fun h x hx => by simp [τ_α, hx, h ⟨x, hx⟩],
         fun h x => by simpa [τ_α, x.2] using h x.1 x.2⟩
      exact if_congr hiff rfl rfl
    have hPBD_eq : ∀ α : B → Bool,
        boxExpect β Λ 0 (fun τ =>
          (if ∀ x : B, τ x.1 = α x then (1 : ℝ) else 0) * ind_D τ) =
        assignmentMass (boxLaw β Λ 0 : Measure _) (B ∪ D) (τ_α α) := by
      intro α
      unfold boxLaw
      rw [(assignmentMass_couplingLaw_eq (coupling β) Λ (B ∪ D) 0 (τ_α α) hBD_sub).1]
      unfold boxExpect; congr 1; funext ξ
      dsimp [ind_D]
      have hiff : ((∀ x : B, extend Λ ξ x.1 = α x) ∧ (∀ y ∈ D, extend Λ ξ y = τ_D y)) ↔
          (∀ z ∈ B ∪ D, extend Λ ξ z = τ_α α z) := by
        refine ⟨fun ⟨h1, h2⟩ z hz => ?_, fun h => ⟨fun x => ?_, fun y hy => ?_⟩⟩
        · rcases Finset.mem_union.mp hz with hzB | hzD
          · simp [τ_α, hzB, h1 ⟨z, hzB⟩]
          · have hz_notB : z ∉ B := Finset.disjoint_right.mp hdisj hzD
            simp [τ_α, hz_notB, h2 z hzD]
        · simpa [τ_α, x.2] using h x.1 (Finset.mem_union_left D x.2)
        · have hy_notB : y ∉ B := Finset.disjoint_right.mp hdisj hy
          simpa [τ_α, hy_notB] using h y (Finset.mem_union_right B hy)
      have hite_mul : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
          ((if P then (1 : ℝ) else 0) * (if Q then (1 : ℝ) else 0)) =
          (if P ∧ Q then (1 : ℝ) else 0) := by
        intro P Q _ _
        by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
      rw [hite_mul]
      exact if_congr hiff rfl rfl
    have hmean_B :
        boxExpect β Λ 0 Ψ = ∑ α : B → Bool, Ψ (extend B α) *
          assignmentMass (boxLaw β Λ 0 : Measure _) B (τ_α α) := by
      conv_lhs =>
        unfold boxExpect
        rw [show (fun ξ : Λ → Bool => Ψ (extend Λ ξ)) =
          (fun ξ => ∑ α : B → Bool, Ψ (extend B α) *
            (if ∀ x : B, extend Λ ξ x.1 = α x then (1 : ℝ) else 0)) from
          funext fun ξ => hpart_Ψ (extend Λ ξ)]
      rw [gibbsMean_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [gibbsMean_const_mul, ← hPB_eq α]; rfl
    have hmean_BD :
        boxExpect β Λ 0 (fun τ => Ψ τ * ind_D τ) = ∑ α : B → Bool, Ψ (extend B α) *
          assignmentMass (boxLaw β Λ 0 : Measure _) (B ∪ D) (τ_α α) := by
      conv_lhs =>
        unfold boxExpect
        rw [show (fun ξ : Λ → Bool => Ψ (extend Λ ξ) * ind_D (extend Λ ξ)) =
          (fun ξ => ∑ α : B → Bool, Ψ (extend B α) *
            ((if ∀ x : B, extend Λ ξ x.1 = α x then (1 : ℝ) else 0) * ind_D (extend Λ ξ))) from
          funext fun ξ => by rw [hpart_Ψ (extend Λ ξ), Finset.sum_mul]; congr 1; ext α; ring]
      rw [gibbsMean_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [gibbsMean_const_mul, ← hPBD_eq α]; rfl
    refine ⟨?_, hmean_B⟩
    rw [hrhs_tower, hmean_BD] at htower
    have hdiv := (eq_div_iff hPD_pos.ne').mpr htower.symm
    rw [hdiv, Finset.sum_div]
    exact Finset.sum_congr rfl fun α _ => mul_div_assoc _ _ _
  -- Prove both parts from `hcond_formula` and `logOdds`:
  have hratio_bounds : ∀ {ε : ℝ}, 0 ≤ ε →
      (∀ τ : Site → Bool, |logOdds (boxLaw β Λ 0 : Measure _) B D τ| ≤ ε) →
      ∀ (α : B → Bool) (τ_D : Site → Bool),
        let τ_α : Site → Bool := fun z => if hz : z ∈ B then α ⟨z, hz⟩ else τ_D z
        let PB := assignmentMass (boxLaw β Λ 0 : Measure _) B τ_α
        let PD := assignmentMass (boxLaw β Λ 0 : Measure _) D τ_D
        let PBD := assignmentMass (boxLaw β Λ 0 : Measure _) (B ∪ D) τ_α
        0 < PB ∧ 0 < PD ∧ 0 < PBD ∧
        Real.exp (-ε) * PB ≤ PBD / PD ∧ PBD / PD ≤ Real.exp ε * PB ∧
        |Real.log ((PBD / PD) / PB)| ≤ ε := by
    intro ε _ hlo α τ_D τ_α PB PD PBD
    have hPB : 0 < PB := (assignmentMass_couplingLaw_eq (coupling β) Λ B 0 τ_α hBΛ).2
    have hPD : 0 < PD := (assignmentMass_couplingLaw_eq (coupling β) Λ D 0 τ_D hDΛ).2
    have hPBD : 0 < PBD := (assignmentMass_couplingLaw_eq (coupling β) Λ (B ∪ D) 0 τ_α hBD_sub).2
    have hPD_eq : assignmentMass (boxLaw β Λ 0 : Measure _) D τ_α = PD := by
      dsimp only [PD]
      unfold boxLaw
      rw [(assignmentMass_couplingLaw_eq (coupling β) Λ D 0 τ_α hDΛ).1,
          (assignmentMass_couplingLaw_eq (coupling β) Λ D 0 τ_D hDΛ).1]
      congr 1; funext ξ
      have hiff : (∀ y ∈ D, extend Λ ξ y = τ_α y) ↔ (∀ y ∈ D, extend Λ ξ y = τ_D y) := by
        refine ⟨fun h y hy => ?_, fun h y hy => ?_⟩
        · have hy_notB : y ∉ B := Finset.disjoint_right.mp hdisj hy
          simpa [τ_α, hy_notB] using h y hy
        · have hy_notB : y ∉ B := Finset.disjoint_right.mp hdisj hy
          simp [τ_α, hy_notB, h y hy]
      exact if_congr hiff rfl rfl
    have hlog := hlo τ_α
    unfold logOdds at hlog
    rw [hPD_eq] at hlog
    have hdiv_eq : PBD / (PB * PD) = (PBD / PD) / PB := by field_simp [hPB.ne', hPD.ne']
    rw [hdiv_eq] at hlog
    have hrat_pos : 0 < (PBD / PD) / PB := div_pos (div_pos hPBD hPD) hPB
    have hexp_rat : Real.exp (Real.log ((PBD / PD) / PB)) = (PBD / PD) / PB :=
      Real.exp_log hrat_pos
    have hlo_e : Real.exp (-ε) ≤ (PBD / PD) / PB := by
      rw [← hexp_rat]; exact Real.exp_le_exp.mpr (abs_le.mp hlog).1
    have hhi_e : (PBD / PD) / PB ≤ Real.exp ε := by
      rw [← hexp_rat]; exact Real.exp_le_exp.mpr (abs_le.mp hlog).2
    exact ⟨hPB, hPD, hPBD, (le_div_iff₀ hPB).mp hlo_e, (div_le_iff₀ hPB).mp hhi_e, hlog⟩
  constructor
  · intro M hM hlo Φ τ_D hΦ_nn hΦ_dep
    obtain ⟨hf1, hf2⟩ := hcond_formula Φ τ_D hΦ_dep
    rw [hf1, hf2, Finset.mul_sum, Finset.mul_sum]
    refine ⟨Finset.sum_le_sum fun α _ => ?_, Finset.sum_le_sum fun α _ => ?_⟩
    · have hr := (hratio_bounds hM hlo α τ_D).2.2.2.1
      have hm := mul_le_mul_of_nonneg_left hr (hΦ_nn (extend B α))
      linarith
    · have hr := (hratio_bounds hM hlo α τ_D).2.2.2.2.1
      have hm := mul_le_mul_of_nonneg_left hr (hΦ_nn (extend B α))
      linarith
  · intro ε M hε hεM hlo Z τ_D hZ_dep hZ0
    obtain ⟨hf1, hf2⟩ := hcond_formula Z τ_D hZ_dep
    obtain ⟨_, hf_abs⟩ := hcond_formula (fun τ => |Z τ|) τ_D
      (fun τ₁ τ₂ hEq => congrArg abs (hZ_dep τ₁ τ₂ hEq))
    have hdiff_eq :
        boxExpect β W (boundaryField β W (fun y => spin (τ_D y))) Z =
        ∑ α : B → Bool, Z (extend B α) *
          (assignmentMass (boxLaw β Λ 0 : Measure _) (B ∪ D)
            (fun z => if hz : z ∈ B then α ⟨z, hz⟩ else τ_D z) /
           assignmentMass (boxLaw β Λ 0 : Measure _) D τ_D -
           assignmentMass (boxLaw β Λ 0 : Measure _) B
            (fun z => if hz : z ∈ B then α ⟨z, hz⟩ else τ_D z)) := by
      have h0 := hZ0; rw [hf2] at h0
      rw [hf1, ← sub_zero (∑ α : B → Bool, Z (extend B α) *
        (assignmentMass (boxLaw β Λ 0 : Measure _) (B ∪ D)
          (fun z => if hz : z ∈ B then α ⟨z, hz⟩ else τ_D z) /
         assignmentMass (boxLaw β Λ 0 : Measure _) D τ_D)), ← h0, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hdiff_eq, hf_abs, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    obtain ⟨hPB, hPD, hPBD, _, _, hlog⟩ := hratio_bounds hε hlo α τ_D
    set PB := assignmentMass (boxLaw β Λ 0 : Measure _) B
      (fun z => if hz : z ∈ B then α ⟨z, hz⟩ else τ_D z)
    set PD := assignmentMass (boxLaw β Λ 0 : Measure _) D τ_D
    set PBD := assignmentMass (boxLaw β Λ 0 : Measure _) (B ∪ D)
      (fun z => if hz : z ∈ B then α ⟨z, hz⟩ else τ_D z)
    have hrat_pos : 0 < (PBD / PD) / PB := div_pos (div_pos hPBD hPD) hPB
    have hu_le : |Real.log ((PBD / PD) / PB)| ≤ M := hlog.trans hεM
    have hexp_diff := abs_exp_sub_one_le (hε.trans hεM) hu_le
    rw [Real.exp_log hrat_pos] at hexp_diff
    have h1 : |(PBD / PD) / PB - 1| ≤ Real.exp M * ε :=
      hexp_diff.trans (mul_le_mul_of_nonneg_left hlog (Real.exp_pos M).le)
    have h2 : |PBD / PD - PB| ≤ Real.exp M * ε * PB := by
      have hm := mul_le_mul_of_nonneg_right h1 hPB.le
      have heq : |(PBD / PD) / PB - 1| * PB = |PBD / PD - PB| := by
        have hmul : ((PBD / PD) / PB - 1) * PB = PBD / PD - PB := by
          rw [sub_mul, div_mul_cancel₀ _ hPB.ne', one_mul]
        rw [← hmul, abs_mul, abs_of_pos hPB]
      rwa [heq] at hm
    rw [abs_mul]
    calc |Z (extend B α)| * |PBD / PD - PB|
        ≤ |Z (extend B α)| * (Real.exp M * ε * PB) :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = Real.exp M * ε * (|Z (extend B α)| * PB) := by ring

/-- Conditional expectation `β_u(τ)` of `B_e - b_e` on `closedCube e.1 u` given exterior spins `τ`. -/
noncomputable def betaCube (β b_e : ℝ) (e : Site × Fin 3) (u : ℕ) (τ : Site → Bool) : ℝ :=
  boxExpect β (closedCube e.1 u)
    (boundaryField β (closedCube e.1 u) (fun y => spin (τ y)))
    (fun σ => edgeSpin e σ - b_e)

private lemma continuous_and_bounded_of_dependsOn_finset (S : Finset Site)
    (F : (Site → Bool) → ℝ)
    (hdep : ∀ τ₁ τ₂ : Site → Bool, (∀ x ∈ S, τ₁ x = τ₂ x) → F τ₁ = F τ₂) :
    Continuous F ∧ ∃ M_F : ℝ, 0 ≤ M_F ∧ ∀ σ : Site → Bool, |F σ| ≤ M_F := by
  have hcont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro σ
    have hopen : IsOpen {τ : Site → Bool | ∀ x ∈ S, τ x = σ x} := by
      have hEq : {τ : Site → Bool | ∀ x ∈ S, τ x = σ x} =
          ⋂ x ∈ S, (fun τ : Site → Bool => τ x) ⁻¹' {σ x} := by ext τ; simp
      rw [hEq]
      exact isOpen_biInter_finset fun x _ => (isOpen_discrete {σ x}).preimage (continuous_apply x)
    have hmem : σ ∈ {τ : Site → Bool | ∀ x ∈ S, τ x = σ x} := fun _ _ => rfl
    have hconst : (fun _ : Site → Bool => F σ) =ᶠ[𝓝 σ] F :=
      Filter.eventually_of_mem (hopen.mem_nhds hmem) fun τ hτ => (hdep τ σ hτ).symm
    exact continuousAt_const.congr hconst
  let M_F : ℝ := ∑ α : S → Bool, |F (extend S α)|
  refine ⟨hcont, M_F, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun σ => ?_⟩
  let α₀ : S → Bool := fun x => σ x.1
  rw [hdep σ (extend S α₀) fun x hx => by simp [extend, hx, α₀]]
  exact Finset.single_le_sum (f := fun α : S → Bool => |F (extend S α)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ α₀)

private lemma bddAbove_heatedBondNorm_set (J : Site → Site → ℝ)
    (e : Site × Fin 3) (ρ : ℝ)
    (hb_le1 : |couplingMean J (edgeSpin e)| ≤ 1) :
    BddAbove {q : ℝ | ∃ F : (Site → Bool) → ℝ, IsLocal F ∧
      DependsOn F {y : Site | ρ < ‖scaled 1 (y - e.1)‖} ∧
      couplingMean J (fun σ => F σ ^ 2) ≤ 1 ∧
      q = ProbabilityTheory.covariance (edgeSpin e) F (couplingState J)} := by
  let μ : Measure (Site → Bool) := (couplingState J : Measure (Site → Bool))
  have hcont_edge : Continuous (edgeSpin e) :=
    (continuous_spin_at e.1).mul (continuous_spin_at (e.1 + Pi.single e.2 1))
  refine ⟨2, ?_⟩
  rintro q ⟨F, ⟨mF, hFdep⟩, _, hF2, rfl⟩
  obtain ⟨hF_cont, M_F, _, hF_bdd⟩ :=
    continuous_and_bounded_of_dependsOn_finset (cube mF) F fun _ _ hEq => hFdep hEq
  have hint_F : Integrable F μ :=
    Integrable.of_bound hF_cont.aestronglyMeasurable M_F
      (Eventually.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hF_bdd σ))
  have hmem_F : MemLp F 2 μ :=
    MemLp.of_bound hF_cont.aestronglyMeasurable M_F
      (Eventually.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hF_bdd σ))
  have hint_F2 : Integrable (fun σ => F σ ^ 2) μ :=
    Integrable.of_bound (hF_cont.pow 2 : Continuous fun σ => F σ ^ 2).aestronglyMeasurable (M_F ^ 2)
      (Eventually.of_forall fun σ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (F σ)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hF_bdd σ) 2)
  have hmem_e : MemLp (edgeSpin e) 2 μ :=
    MemLp.of_bound hcont_edge.aestronglyMeasurable 1
      (Eventually.of_forall fun σ => by
        rw [Real.norm_eq_abs, AppA1Local261GProof.abs_edgeSpin_eq_one])
  rw [ProbabilityTheory.covariance_eq_sub hmem_e hmem_F]
  simp only [Pi.mul_apply]
  have hint_prod : Integrable (fun σ => edgeSpin e σ * F σ) μ :=
    Integrable.of_bound (hcont_edge.mul hF_cont).aestronglyMeasurable M_F
      (Eventually.of_forall fun σ => by
        rw [Real.norm_eq_abs, abs_mul, AppA1Local261GProof.abs_edgeSpin_eq_one, one_mul]
        exact hF_bdd σ)
  have hint_half : Integrable (fun σ => ((1 : ℝ) + F σ ^ 2) / 2) μ :=
    Integrable.div_const (Integrable.add (integrable_const (1 : ℝ)) hint_F2) 2
  have hhalf_int : ∫ σ, ((1 : ℝ) + F σ ^ 2) / 2 ∂μ ≤ 1 := by
    rw [integral_div, integral_add (integrable_const (1 : ℝ)) hint_F2]
    have hc1 : ∫ _ : Site → Bool, (1 : ℝ) ∂μ = 1 := by simp [probReal_univ]
    rw [hc1]; unfold couplingMean at hF2; linarith
  have h1 : ∫ σ, edgeSpin e σ * F σ ∂μ ≤ 1 := by
    have hpt : ∀ σ, edgeSpin e σ * F σ ≤ ((1 : ℝ) + F σ ^ 2) / 2 := fun σ => by
      have hs2 : edgeSpin e σ ^ 2 = 1 := by
        have := AppA1Local261GProof.abs_edgeSpin_eq_one e σ
        nlinarith [sq_abs (edgeSpin e σ)]
      nlinarith [sq_nonneg (edgeSpin e σ - F σ)]
    exact (integral_mono hint_prod hint_half hpt).trans hhalf_int
  have h2 : |∫ σ, F σ ∂μ| ≤ 1 := by
    have hpt : ∀ σ, |F σ| ≤ ((1 : ℝ) + F σ ^ 2) / 2 := fun σ => by
      nlinarith [sq_nonneg (|F σ| - 1), sq_abs (F σ)]
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le hint_half
      (Eventually.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hpt σ))).trans hhalf_int
  have h3 : -((∫ σ, edgeSpin e σ ∂μ) * (∫ σ, F σ ∂μ)) ≤ 1 := by
    have hle : |(∫ σ, edgeSpin e σ ∂μ) * (∫ σ, F σ ∂μ)| ≤ 1 * 1 := by
      rw [abs_mul]
      exact mul_le_mul hb_le1 h2 (abs_nonneg _) zero_le_one
    linarith [(neg_le_abs _).trans hle]
  linarith

private lemma edge_endpoints_mem_closedCube (e : Site × Fin 3) {u : ℕ} (hu : 1 ≤ u) :
    e.1 ∈ closedCube e.1 u ∧ e.1 + Pi.single e.2 1 ∈ closedCube e.1 u := by
  refine ⟨(mem_closedCube_iff_supDist e.1 e.1 u).mpr (by simp [supDist, supNorm]),
    (mem_closedCube_iff_supDist e.1 (e.1 + Pi.single e.2 1) u).mpr ?_⟩
  unfold supDist supNorm
  refine Finset.sup_le fun i _ => ?_
  have hsub : (e.1 + (Pi.single e.2 (1 : ℤ) : Site)) - e.1 = (Pi.single e.2 (1 : ℤ) : Site) :=
    add_sub_cancel_left _ _
  rw [hsub]
  by_cases hi : i = e.2
  · subst hi; simp [hu]
  · simp [hi]

private lemma outerBoundary_closedCube_dist (z : Site) (u : ℕ) {y : Site}
    (hy : y ∈ outerBoundary (closedCube z u)) :
    supDist y z = u + 1 := by
  obtain ⟨hy_nb_all, hy_not⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨x, hxW, hy_nb⟩ := Finset.mem_biUnion.mp hy_nb_all
  have hadj := (AppA1Local261GProof.mem_neighbours_iff_adjacent x y).mp hy_nb
  have hy_gt : u < supDist y z := by
    by_contra hle; exact hy_not ((mem_closedCube_iff_supDist z y u).mpr (not_lt.mp hle))
  have hx_pred : x ∈ closedCube z ((u + 1) - 1) := by simpa using hxW
  have hy_in : y ∈ closedCube z (u + 1) :=
    AppA1Local261GProof.adjacent_mem_closedCube_of_pred (by omega) hx_pred hadj
  have hy_le : supDist y z ≤ u + 1 := (mem_closedCube_iff_supDist z y (u + 1)).mp hy_in
  omega

private lemma closedCube_neighbours_subset (z : Site) (u : ℕ) {x : Site}
    (hx : x ∈ closedCube z u) :
    neighbours x ⊆ closedCube z (u + 1) := by
  intro y hy
  have hadj := (AppA1Local261GProof.mem_neighbours_iff_adjacent x y).mp hy
  exact AppA1Local261GProof.adjacent_mem_closedCube_of_pred (by omega) (by simpa using hx) hadj

private lemma supDist_triangle (x y z : Site) :
    supDist x z ≤ supDist x y + supDist y z := by
  unfold supDist supNorm
  refine Finset.sup_le fun i _ => ?_
  have h1 : ((x - y) i).natAbs ≤ supDist x y :=
    Finset.le_sup (f := fun j : Fin 3 => ((x - y) j).natAbs) (Finset.mem_univ i)
  have h2 : ((y - z) i).natAbs ≤ supDist y z :=
    Finset.le_sup (f := fun j : Fin 3 => ((y - z) j).natAbs) (Finset.mem_univ i)
  have heq : (x - z) i = (x - y) i + (y - z) i := by simp
  rw [heq]
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add h1 h2)

private lemma closedCube_subset_of_supDist {z₁ z₂ : Site} {r₁ r₂ : ℕ}
    (h : supDist z₁ z₂ + r₁ ≤ r₂) :
    closedCube z₁ r₁ ⊆ closedCube z₂ r₂ := fun x hx =>
  (mem_closedCube_iff_supDist z₂ x r₂).mpr
    ((supDist_triangle x z₁ z₂).trans (by have := (mem_closedCube_iff_supDist z₁ x r₁).mp hx; omega))

private lemma betaCube_basic (β b_e : ℝ) (e : Site × Fin 3) {u : ℕ} (hu : 1 ≤ u) :
    (∀ τ₁ τ₂ : Site → Bool,
      (∀ y ∈ outerBoundary (closedCube e.1 u), τ₁ y = τ₂ y) →
      betaCube β b_e e u τ₁ = betaCube β b_e e u τ₂) ∧
    (∀ τ : Site → Bool, betaCube β b_e e u (fun x => !τ x) = betaCube β b_e e u τ) ∧
    (|b_e| ≤ 1 → ∀ τ : Site → Bool, |betaCube β b_e e u τ| ≤ 2) ∧
    Continuous (betaCube β b_e e u) ∧
    IsLocal (betaCube β b_e e u) ∧
    DependsOn (betaCube β b_e e u) {y : Site | (u : ℝ) < ‖scaled 1 (y - e.1)‖} := by
  let W := closedCube e.1 u
  have hdep_ob : ∀ τ₁ τ₂ : Site → Bool,
      (∀ y ∈ outerBoundary W, τ₁ y = τ₂ y) →
      betaCube β b_e e u τ₁ = betaCube β b_e e u τ₂ := by
    intro τ₁ τ₂ hEq
    unfold betaCube boxExpect
    congr 1; funext x
    unfold boundaryField; congr 1
    refine Finset.sum_congr rfl fun y hy => ?_
    have hy_ob : y ∈ outerBoundary W :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x.1, x.2, (Finset.mem_sdiff.mp hy).1⟩,
        (Finset.mem_sdiff.mp hy).2⟩
    dsimp only
    rw [hEq y hy_ob]
  obtain ⟨he1, he2⟩ := edge_endpoints_mem_closedCube e hu
  have heven : ∀ τ : Site → Bool,
      betaCube β b_e e u (fun x => !τ x) = betaCube β b_e e u τ := by
    intro τ
    unfold betaCube boxExpect
    have hbf_neg : (fun x : W => boundaryField β W (fun y => spin (!τ y)) x.1) =
        (fun x : W => -boundaryField β W (fun y => spin (τ y)) x.1) := by
      funext x; unfold boundaryField
      simp_rw [spin_not, Finset.sum_neg_distrib, mul_neg]
    rw [hbf_neg, gibbsMean_neg_field_flip]
    congr 1; funext ξ; dsimp only
    unfold edgeSpin
    simp [extend, he1, he2, spin_not]
  have hbdd : |b_e| ≤ 1 → ∀ τ : Site → Bool, |betaCube β b_e e u τ| ≤ 2 := by
    intro hb τ
    unfold betaCube boxExpect gibbsMean
    have hZ := partitionFn_pos (fun a b : W => coupling β a.1 b.1)
      (fun x : W => boundaryField β W (fun y => spin (τ y)) x.1)
    rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ ξ : W → Bool,
        |weight (fun a b : W => coupling β a.1 b.1)
          (fun x : W => boundaryField β W (fun y => spin (τ y)) x.1) ξ *
          (edgeSpin e (extend W ξ) - b_e)| ≤
        weight (fun a b : W => coupling β a.1 b.1)
          (fun x : W => boundaryField β W (fun y => spin (τ y)) x.1) ξ * 2 := by
      intro ξ
      rw [abs_mul, abs_of_pos (weight_pos _ _ ξ)]
      refine mul_le_mul_of_nonneg_left ?_ (weight_pos _ _ ξ).le
      have he_abs : |edgeSpin e (extend W ξ)| = 1 := AppA1Local261GProof.abs_edgeSpin_eq_one e _
      have htri : |edgeSpin e (extend W ξ) - b_e| ≤ |edgeSpin e (extend W ξ)| + |b_e| := by
        simpa [sub_eq_add_neg] using abs_add_le (edgeSpin e (extend W ξ)) (-b_e)
      linarith
    refine (Finset.sum_le_sum fun ξ _ => hpt ξ).trans_eq ?_
    rw [← Finset.sum_mul, mul_comm]; rfl
  have hcont : Continuous (betaCube β b_e e u) :=
    (continuous_and_bounded_of_dependsOn_finset (outerBoundary W) (betaCube β b_e e u) hdep_ob).1
  have hloc : IsLocal (betaCube β b_e e u) := by
    refine ⟨supNorm e.1 + u + 1, fun τ₁ τ₂ hEq => hdep_ob τ₁ τ₂ fun y hy => hEq y ?_⟩
    have hy_d := outerBoundary_closedCube_dist e.1 u hy
    have hcube_eq : cube (supNorm e.1 + u + 1) = closedCube 0 (supNorm e.1 + u + 1) := by
      unfold cube closedCube; simp
    rw [hcube_eq]
    refine (mem_closedCube_iff_supDist 0 y (supNorm e.1 + u + 1)).mpr ?_
    have htri := supDist_triangle y e.1 0
    have he0 : supDist e.1 0 = supNorm e.1 := by simp [supDist]
    omega
  have hdep_ball : DependsOn (betaCube β b_e e u) {y : Site | (u : ℝ) < ‖scaled 1 (y - e.1)‖} := by
    intro τ₁ τ₂ hEq
    refine hdep_ob τ₁ τ₂ fun y hy => hEq y ?_
    have hy_d := outerBoundary_closedCube_dist e.1 u hy
    have hle := AppA1Local261GProof.supDist_le_norm_scaled_one y e.1
    change (u : ℝ) < ‖scaled 1 (y - e.1)‖
    calc (u : ℝ) < ((u + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self u
      _ = (supDist y e.1 : ℝ) := by rw [hy_d]
      _ ≤ ‖scaled 1 (y - e.1)‖ := hle
  exact ⟨hdep_ob, heven, hbdd, hcont, hloc, hdep_ball⟩

/-- **Lemma A.11 Fact (a) (`|β_u| ≤ C_a d_u`):**
Proved from `h.p261G_prop41.part_ii` at `J = coupling β` (`IsHeated β (coupling β)`) and
`h.upstream.local_est.exists_sep_bound`. -/
lemma lem_A_11_fact_a {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) :
    ∃ c₀_a C_a : ℝ, 0 < c₀_a ∧ 1 ≤ C_a ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        let N := firstExcessScale β δ
        let b_fn (e : Site × Fin 3) : ℝ := couplingMean (coupling β) (edgeSpin e)
        (∀ e : Site × Fin 3, |b_fn e| ≤ 1) ∧
        ∀ (e : Site × Fin 3) (u : ℕ),
          1 ≤ u → (u : ℝ) ≤ c₀_a * (N : ℝ) →
          ∀ τ : Site → Bool, |betaCube β (b_fn e) e u τ| ≤ C_a * bondNorm (u : ℝ) := by
  obtain ⟨_, C_N, _, hC_N, hN_comp⟩ := h.p261G_prop41.part_i
  obtain ⟨c₃, C'_p, hc₃, hC'_p, hp41_ii⟩ := h.p261G_prop41.part_ii C_N hC_N
  obtain ⟨cstar_sep, hcstar_sep, hsep_gen⟩ := h.upstream.local_est.exists_sep_bound
  obtain ⟨C_sep, hC_sep, hsep_ev⟩ := hsep_gen (1 / 4 : ℝ) 3 (by norm_num) (by norm_num)
  obtain ⟨c_d, _, hc_d, _, hd_ratio⟩ := h.critical.bondNorm_ratio 1 zero_lt_one
  have hd1_pos : 0 < bondNorm 1 := h.critical.bondNorm_pos 1 le_rfl
  let d_min4 : ℝ := c_d * (4 : ℝ) ^ (-E - 1) * bondNorm 1
  have hd_min4_pos : 0 < d_min4 := by dsimp [d_min4]; positivity
  let C_a : ℝ := max 1 (max (2 / d_min4)
    (Real.exp C_sep * C'_p / (c_d * (3 : ℝ) ^ (-E - 1))))
  let c₀_a : ℝ := min 1 (min c₃ cstar_sep)
  refine ⟨c₀_a, C_a, lt_min zero_lt_one (lt_min hc₃ hcstar_sep), le_max_left _ _, ?_⟩
  have hN_ge1 : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, (1 : ℝ) ≤ (firstExcessScale β δ : ℝ) :=
    h.upstream.firstExcess_atTop.eventually (eventually_ge_atTop 1)
  filter_upwards [self_mem_nhdsWithin, hN_comp, hp41_ii, hsep_ev, hN_ge1] with
    β hβ_gt hW_N hp41 hsep hN1
  have hβ_ge_c : criticalCoupling ≤ β := le_of_lt (show criticalCoupling < β from hβ_gt)
  have hβ_nn : 0 ≤ β := criticalCoupling_nonneg.trans hβ_ge_c
  have hHeated : IsHeated β (coupling β) :=
    { symm := fun u v => by
        unfold coupling
        have hadj : Adjacent u v ↔ Adjacent v u := by
          unfold Adjacent
          rw [show (∑ i : Fin 3, |u i - v i|) = ∑ i : Fin 3, |v i - u i| from
            Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _]
        exact if_congr hadj rfl rfl
      zero := fun u v hna => by simp [coupling, hna]
      mem := fun u v ha => by simp [coupling, ha, hβ_ge_c] }
  have hCoupling0β : IsCoupling 0 β (coupling β) :=
    { symm := hHeated.symm
      zero := hHeated.zero
      mem := fun u v ha => by simp [coupling, ha, hβ_nn] }
  obtain ⟨hlim_μ, hheated_r⟩ := hp41 (coupling β) hHeated
  have hN_pos_nat : 1 ≤ firstExcessScale β δ := Nat.one_le_cast.mp hN1
  obtain ⟨hD_norm, _⟩ := hheated_r (firstExcessScale β δ) hN_pos_nat hW_N.2.1
  intro N b_fn
  have hb_le1 : ∀ e : Site × Fin 3, |b_fn e| ≤ 1 := fun e => by
    dsimp [b_fn]; unfold couplingMean
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := 1)
      (Eventually.of_forall fun σ => ?_)).trans_eq ?_
    · rw [Real.norm_eq_abs, AppA1Local261GProof.abs_edgeSpin_eq_one]
    · simp [probReal_univ]
  refine ⟨hb_le1, fun e u hu1 hu_N τ => ?_⟩
  by_cases hu4 : 4 ≤ u
  · -- Predict first at `u₁ = u / 2` (`2 ≤ u₁`), bound `‖β_{u₁}‖_{L²(μ)} ≤ C'_p d_{u₁}`,
    -- then transfer to `β_u(τ)` via `exists_sep_bound`!
    let u₁ : ℕ := u / 2
    have hu₁_ge2 : 2 ≤ u₁ := by omega
    have hu₁_ge1 : 1 ≤ u₁ := by omega
    have hu₁_le_u : u₁ ≤ u := Nat.div_le_self u 2
    have hu₁1_le_u : u₁ + 1 ≤ u := by omega
    obtain ⟨hdep₁, _, hbdd₁_fn, hcont₁, hloc₁, hball₁⟩ := betaCube_basic β (b_fn e) e hu₁_ge1
    have hbdd₁ : ∀ σ : Site → Bool, |betaCube β (b_fn e) e u₁ σ| ≤ 2 := hbdd₁_fn (hb_le1 e)
    let μ : Measure (Site → Bool) := (couplingState (coupling β) : Measure (Site → Bool))
    have hcont_edge : Continuous (edgeSpin e) :=
      (continuous_spin_at e.1).mul (continuous_spin_at (e.1 + Pi.single e.2 1))
    -- 1. Show `√(couplingMean (coupling β) (β_{u₁}^2)) ≤ heatedBondNorm (coupling β) e u₁`
    have hL2_u₁ : √(couplingMean (coupling β) (fun σ => betaCube β (b_fn e) e u₁ σ ^ 2)) ≤
        C'_p * bondNorm (u₁ : ℝ) := by
      have hu₁_c3 : (u₁ : ℝ) ≤ c₃ * (N : ℝ) :=
        (Nat.cast_le.mpr hu₁_le_u).trans
          (hu_N.trans (mul_le_mul_of_nonneg_right
            ((min_le_right _ _).trans (min_le_left _ _)) (Nat.cast_nonneg N)))
      have hD_u₁ := (hD_norm e (u₁ : ℝ) (by exact_mod_cast hu₁_ge1) hu₁_c3).2
      refine le_trans ?_ hD_u₁
      set v := couplingMean (coupling β) (fun σ => betaCube β (b_fn e) e u₁ σ ^ 2)
      have hv_nn : 0 ≤ v := integral_nonneg fun σ => sq_nonneg _
      have hbdd_set := bddAbove_heatedBondNorm_set (coupling β) e (u₁ : ℝ) (hb_le1 e)
      rcases hv_nn.eq_or_lt with hv0 | hv_pos
      · rw [← hv0, Real.sqrt_zero]
        refine le_csSup hbdd_set ⟨fun _ => 0, ⟨0, fun _ _ _ => rfl⟩, fun _ _ _ => rfl, ?_, ?_⟩
        · unfold couplingMean; simp
        · simp [ProbabilityTheory.covariance]
      · -- `v > 0`: normalize `F = (√v)⁻¹ * β_{u₁}` and show `Cov_μ(edgeSpin e, β_{u₁}) = v`!
        -- Compute `Cov_μ(edgeSpin e, β_{u₁}) = v` by passing `cube M_box` (`M_box → ∞`):
        have hcov_β : ProbabilityTheory.covariance (edgeSpin e) (betaCube β (b_fn e) e u₁) μ = v := by
          have hint_e : Integrable (edgeSpin e) μ :=
            Integrable.of_bound hcont_edge.aestronglyMeasurable 1
              (Eventually.of_forall fun σ => by
                rw [Real.norm_eq_abs, AppA1Local261GProof.abs_edgeSpin_eq_one])
          have hint_β : Integrable (betaCube β (b_fn e) e u₁) μ :=
            Integrable.of_bound hcont₁.aestronglyMeasurable 2
              (Eventually.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hbdd₁ σ))
          have hmem_e : MemLp (edgeSpin e) 2 μ :=
            MemLp.of_bound hcont_edge.aestronglyMeasurable 1
              (Eventually.of_forall fun σ => by
                rw [Real.norm_eq_abs, AppA1Local261GProof.abs_edgeSpin_eq_one])
          have hmem_β : MemLp (betaCube β (b_fn e) e u₁) 2 μ :=
            MemLp.of_bound hcont₁.aestronglyMeasurable 2
              (Eventually.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hbdd₁ σ))
          -- Show `∫ β_{u₁} dμ = 0` and `∫ (edgeSpin e - b_e) * β_{u₁} dμ = v`:
          have ht1 := tendsto_integral_of_bounded hlim_μ
            ((hcont_edge.sub continuous_const).mul hcont₁ :
              Continuous fun σ => (edgeSpin e σ - b_fn e) * betaCube β (b_fn e) e u₁ σ)
            (show ∀ σ, |(edgeSpin e σ - b_fn e) * betaCube β (b_fn e) e u₁ σ| ≤ (4 : ℝ) from fun σ => by
              rw [abs_mul]
              have h1 : |edgeSpin e σ - b_fn e| ≤ 2 := by
                have htri : |edgeSpin e σ - b_fn e| ≤ |edgeSpin e σ| + |b_fn e| := by
                  simpa [sub_eq_add_neg] using abs_add_le (edgeSpin e σ) (-b_fn e)
                linarith [AppA1Local261GProof.abs_edgeSpin_eq_one e σ, hb_le1 e]
              nlinarith [hbdd₁ σ, abs_nonneg (edgeSpin e σ - b_fn e)])
          have ht2 := tendsto_integral_of_bounded hlim_μ
            (hcont₁.pow 2 : Continuous fun σ => betaCube β (b_fn e) e u₁ σ ^ 2)
            (show ∀ σ, |betaCube β (b_fn e) e u₁ σ ^ 2| ≤ (4 : ℝ) from fun σ => by
              rw [abs_of_nonneg (sq_nonneg _)]
              nlinarith [hbdd₁ σ, abs_nonneg (betaCube β (b_fn e) e u₁ σ), sq_abs (betaCube β (b_fn e) e u₁ σ)])
          have ht3 := tendsto_integral_of_bounded hlim_μ hcont₁ hbdd₁
          have ht4 := tendsto_integral_of_bounded hlim_μ
            (hcont_edge.sub continuous_const : Continuous fun σ => edgeSpin e σ - b_fn e)
            (show ∀ σ, |edgeSpin e σ - b_fn e| ≤ (2 : ℝ) from fun σ => by
              have htri : |edgeSpin e σ - b_fn e| ≤ |edgeSpin e σ| + |b_fn e| := by
                simpa [sub_eq_add_neg] using abs_add_le (edgeSpin e σ) (-b_fn e)
              linarith [AppA1Local261GProof.abs_edgeSpin_eq_one e σ, hb_le1 e])
          simp_rw [integral_couplingLaw_eq] at ht1 ht2 ht3 ht4
          have hev_M : ∀ᶠ M_box : ℕ in atTop,
              boxExpect β (cube M_box) 0
                (fun σ => (edgeSpin e σ - b_fn e) * betaCube β (b_fn e) e u₁ σ) =
              boxExpect β (cube M_box) 0
                (fun σ => betaCube β (b_fn e) e u₁ σ ^ 2) ∧
              boxExpect β (cube M_box) 0 (betaCube β (b_fn e) e u₁) =
              boxExpect β (cube M_box) 0 (fun σ => edgeSpin e σ - b_fn e) := by
            refine Filter.eventually_atTop.mpr ⟨supNorm e.1 + u₁ + 2, fun M_box hM => ?_⟩
            have hcube_eq : cube M_box = closedCube 0 M_box := by unfold cube closedCube; simp
            have hW1_sub : closedCube e.1 (u₁ + 1) ⊆ cube M_box := by
              rw [hcube_eq]
              refine closedCube_subset_of_supDist ?_
              have : supDist e.1 0 = supNorm e.1 := by simp [supDist]
              omega
            have hW_sub : closedCube e.1 u₁ ⊆ cube M_box :=
              (AppA1Local261GProof.closedCube_mono e.1 (Nat.le_succ u₁)).trans hW1_sub
            have hnb : ∀ x ∈ closedCube e.1 u₁, neighbours x ⊆ cube M_box := fun x hx =>
              (closedCube_neighbours_subset e.1 u₁ hx).trans hW1_sub
            obtain ⟨he1, he2⟩ := edge_endpoints_mem_closedCube e hu₁_ge1
            have hF_dep : ∀ τ₁ τ₂ : Site → Bool,
                (∀ x ∈ closedCube e.1 u₁, τ₁ x = τ₂ x) →
                edgeSpin e τ₁ - b_fn e = edgeSpin e τ₂ - b_fn e := fun τ₁ τ₂ hEq => by
              unfold edgeSpin; rw [hEq e.1 he1, hEq _ he2]
            have hG_dep : ∀ τ₁ τ₂ : Site → Bool,
                (∀ y ∈ cube M_box \ closedCube e.1 u₁, τ₁ y = τ₂ y) →
                betaCube β (b_fn e) e u₁ τ₁ = betaCube β (b_fn e) e u₁ τ₂ := fun τ₁ τ₂ hEq =>
              hdep₁ τ₁ τ₂ fun y hy => hEq y (Finset.mem_sdiff.mpr
                ⟨hW1_sub ((mem_closedCube_iff_supDist e.1 y (u₁ + 1)).mpr
                  (outerBoundary_closedCube_dist e.1 u₁ hy).le),
                 (Finset.mem_sdiff.mp hy).2⟩)
            have hc1 := boxExpect_cond_subcube β (fun _ => 0) hW_sub hnb (fun _ _ => rfl)
              (fun σ => edgeSpin e σ - b_fn e) (betaCube β (b_fn e) e u₁) hF_dep hG_dep
            have hc2 := boxExpect_cond_subcube β (fun _ => 0) hW_sub hnb (fun _ _ => rfl)
              (fun σ => edgeSpin e σ - b_fn e) (fun _ => 1) hF_dep (fun _ _ _ => rfl)
            simp only [sq] at *
            simp only [mul_one] at hc2
            exact ⟨hc1, hc2.symm⟩
          have hEq1 : ∫ σ, (edgeSpin e σ - b_fn e) * betaCube β (b_fn e) e u₁ σ ∂μ = v :=
            tendsto_nhds_unique ht1 (ht2.congr' (hev_M.mono fun _ h => h.1.symm))
          have hEq2 : ∫ σ, betaCube β (b_fn e) e u₁ σ ∂μ =
              ∫ σ, (edgeSpin e σ - b_fn e) ∂μ :=
            tendsto_nhds_unique ht3 (ht4.congr' (hev_M.mono fun _ h => h.2.symm))
          have hmean0 : ∫ σ, (edgeSpin e σ - b_fn e) ∂μ = 0 := by
            rw [integral_sub hint_e (integrable_const (b_fn e))]
            have hc : ∫ _ : Site → Bool, b_fn e ∂μ = b_fn e := by simp [probReal_univ]
            rw [hc]; dsimp [b_fn, couplingMean]; exact sub_self _
          rw [hmean0] at hEq2
          rw [ProbabilityTheory.covariance_eq_sub hmem_e hmem_β, hEq2,
            mul_zero, sub_zero]
          have hint_prod : Integrable (fun σ => edgeSpin e σ * betaCube β (b_fn e) e u₁ σ) μ :=
            Integrable.of_bound (hcont_edge.mul hcont₁).aestronglyMeasurable 2
              (Eventually.of_forall fun σ => by
                rw [Real.norm_eq_abs, abs_mul, AppA1Local261GProof.abs_edgeSpin_eq_one, one_mul]
                exact hbdd₁ σ)
          have hexpand : (fun σ => (edgeSpin e σ - b_fn e) * betaCube β (b_fn e) e u₁ σ) =
              (fun σ => edgeSpin e σ * betaCube β (b_fn e) e u₁ σ -
                b_fn e * betaCube β (b_fn e) e u₁ σ) := funext fun _ => by ring
          rw [hexpand, integral_sub hint_prod (hint_β.const_mul (b_fn e)),
            integral_const_mul, hEq2, mul_zero, sub_zero] at hEq1
          exact hEq1
        let F_norm : (Site → Bool) → ℝ := fun σ => (√v)⁻¹ * betaCube β (b_fn e) e u₁ σ
        have hsqrt_pos : 0 < √v := Real.sqrt_pos.mpr hv_pos
        refine le_csSup hbdd_set ⟨F_norm, ?_, ?_, ?_, ?_⟩
        · obtain ⟨m₁, hm₁⟩ := hloc₁
          exact ⟨m₁, fun _ _ hEq => by dsimp [F_norm]; rw [hm₁ hEq]⟩
        · intro _ _ hEq; dsimp [F_norm]; rw [hball₁ hEq]
        · unfold couplingMean
          have hsq : (fun σ => F_norm σ ^ 2) =
              (fun σ => v⁻¹ * betaCube β (b_fn e) e u₁ σ ^ 2) := by
            funext σ; dsimp [F_norm]; rw [mul_pow, inv_pow, Real.sq_sqrt hv_pos.le]
          rw [hsq, integral_const_mul]
          change v⁻¹ * v ≤ 1
          rw [inv_mul_cancel₀ hv_pos.ne']
        · dsimp [F_norm]
          rw [ProbabilityTheory.covariance_const_mul_right, hcov_β]
          calc √v = (√v)⁻¹ * (√v * √v) := by field_simp [hsqrt_pos.ne']
            _ = (√v)⁻¹ * v := by rw [Real.mul_self_sqrt hv_pos.le]
    -- 2. Transfer from `β_{u₁}` to `β_u(τ)` on `cube M_box` (`M_box → ∞`) via `exists_sep_bound`:
    let B₁ := outerBoundary (closedCube e.1 u₁)
    let W := closedCube e.1 u
    have hB₁_W : B₁ ⊆ W := fun y hy =>
      (mem_closedCube_iff_supDist e.1 y u).mpr
        ((outerBoundary_closedCube_dist e.1 u₁ hy).le.trans hu₁1_le_u)
    have hβu_tower : betaCube β (b_fn e) e u τ =
        boxExpect β W (boundaryField β W (fun y => spin (τ y))) (betaCube β (b_fn e) e u₁) := by
      have hW₁_W : closedCube e.1 u₁ ⊆ W := AppA1Local261GProof.closedCube_mono e.1 hu₁_le_u
      have hnb₁ : ∀ x ∈ closedCube e.1 u₁, neighbours x ⊆ W := fun x hx =>
        (closedCube_neighbours_subset e.1 u₁ hx).trans
          (AppA1Local261GProof.closedCube_mono e.1 hu₁1_le_u)
      have hbf0 : ∀ x ∈ closedCube e.1 u₁, boundaryField β W (fun y => spin (τ y)) x = 0 := by
        intro x hx; unfold boundaryField
        rw [Finset.sdiff_eq_empty_iff_subset.mpr (hnb₁ x hx), Finset.sum_empty, mul_zero]
      obtain ⟨he1, he2⟩ := edge_endpoints_mem_closedCube e hu₁_ge1
      have hc := boxExpect_cond_subcube β (boundaryField β W (fun y => spin (τ y)))
        hW₁_W hnb₁ hbf0 (fun σ => edgeSpin e σ - b_fn e) (fun _ => 1)
        (fun τ₁ τ₂ hEq => by unfold edgeSpin; rw [hEq e.1 he1, hEq _ he2])
        (fun _ _ _ => rfl)
      unfold betaCube
      simpa only [mul_one] using hc
    have hβu_abs_W : |betaCube β (b_fn e) e u τ| ≤
        boxExpect β W (boundaryField β W (fun y => spin (τ y)))
          (fun σ => |betaCube β (b_fn e) e u₁ σ|) := by
      rw [hβu_tower]
      unfold boxExpect gibbsMean
      have hZ := partitionFn_pos (fun a b : W => coupling β a.1 b.1)
        (fun x : W => boundaryField β W (fun y => spin (τ y)) x.1)
      rw [abs_div, abs_of_pos hZ]
      refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hZ.le
      exact Finset.sum_le_sum fun ξ _ => by
        rw [abs_mul, abs_of_pos (weight_pos _ _ ξ)]
    have ht_abs := tendsto_integral_of_bounded hlim_μ
      (hcont₁.abs : Continuous fun σ => |betaCube β (b_fn e) e u₁ σ|)
      (show ∀ σ, |(|betaCube β (b_fn e) e u₁ σ|)| ≤ (2 : ℝ) from fun σ => by
        rw [abs_abs]; exact hbdd₁ σ)
    simp_rw [integral_couplingLaw_eq] at ht_abs
    have hub_lim : |betaCube β (b_fn e) e u τ| ≤
        Real.exp C_sep * ∫ σ, |betaCube β (b_fn e) e u₁ σ| ∂μ := by
      refine ge_of_tendsto (ht_abs.const_mul (Real.exp C_sep)) ?_
      refine Filter.eventually_atTop.mpr ⟨supNorm e.1 + u + 2, fun M_box hM => ?_⟩
      have hcube_eq : cube M_box = closedCube 0 M_box := by unfold cube closedCube; simp
      have hW1_sub : closedCube e.1 (u + 1) ⊆ cube M_box := by
        rw [hcube_eq]; refine closedCube_subset_of_supDist ?_
        have : supDist e.1 0 = supNorm e.1 := by simp [supDist]
        omega
      have hW_sub : W ⊆ cube M_box :=
        (AppA1Local261GProof.closedCube_mono e.1 (Nat.le_succ u)).trans hW1_sub
      have hnb_W : ∀ x ∈ W, neighbours x ⊆ cube M_box := fun x hx =>
        (closedCube_neighbours_subset e.1 u hx).trans hW1_sub
      have hlo_M : ∀ η : Site → Bool,
          |logOdds (boxLaw β (cube M_box) 0 : Measure _) B₁ (outerBoundary W) η| ≤ C_sep := by
        intro η
        have hD_sub : outerBoundary W ⊆ cube M_box := fun y hy =>
          hW1_sub ((mem_closedCube_iff_supDist e.1 y (u + 1)).mpr
            (outerBoundary_closedCube_dist e.1 u hy).le)
        have hdisj : Disjoint B₁ (outerBoundary W) := Finset.disjoint_left.mpr fun y hyB hyD =>
          (Finset.mem_sdiff.mp hyD).2 (hB₁_W hyB)
        have hu_sep : (u : ℝ) ≤ cstar_sep * (N : ℝ) :=
          hu_N.trans (mul_le_mul_of_nonneg_right
            ((min_le_right _ _).trans (min_le_right _ _)) (Nat.cast_nonneg N))
        refine hsep (coupling β) hCoupling0β (cube M_box) B₁ (outerBoundary W) 0 η
          (hB₁_W.trans hW_sub) hD_sub hdisj u hu1 hu_sep ?_ ?_
        · intro b₁ hb₁ b₂ hb₂
          have hd₁ := outerBoundary_closedCube_dist e.1 u₁ hb₁
          have hd₂ := outerBoundary_closedCube_dist e.1 u₁ hb₂
          have htri := supDist_triangle b₁ e.1 b₂
          have hsym : supDist e.1 b₂ = supDist b₂ e.1 := by
            unfold supDist supNorm
            refine le_antisymm
              (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_)
            · have : (e.1 - b₂) i = -((b₂ - e.1) i) := by simp
              rw [this, Int.natAbs_neg]
              exact Finset.le_sup (f := fun j : Fin 3 => ((b₂ - e.1) j).natAbs) (Finset.mem_univ i)
            · have : (b₂ - e.1) i = -((e.1 - b₂) i) := by simp
              rw [this, Int.natAbs_neg]
              exact Finset.le_sup (f := fun j : Fin 3 => ((e.1 - b₂) j).natAbs) (Finset.mem_univ i)
          have hle_3u : supDist b₁ b₂ ≤ 3 * u := by omega
          exact_mod_cast hle_3u
        · intro b hb d hd
          have hdb := outerBoundary_closedCube_dist e.1 u₁ hb
          have hdd := outerBoundary_closedCube_dist e.1 u hd
          have htri := supDist_triangle d b e.1
          have hsym : supDist d b = supDist b d := by
            unfold supDist supNorm
            refine le_antisymm
              (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_)
            · have : (d - b) i = -((b - d) i) := by simp
              rw [this, Int.natAbs_neg]
              exact Finset.le_sup (f := fun j : Fin 3 => ((b - d) j).natAbs) (Finset.mem_univ i)
            · have : (b - d) i = -((d - b) i) := by simp
              rw [this, Int.natAbs_neg]
              exact Finset.le_sup (f := fun j : Fin 3 => ((d - b) j).natAbs) (Finset.mem_univ i)
          have hge : u - u₁ ≤ supDist b d := by omega
          have h4 : (1 / 4 : ℝ) * (u : ℝ) ≤ ((u - u₁ : ℕ) : ℝ) := by
            have : u ≤ 4 * (u - u₁) := by omega
            have hr : (u : ℝ) ≤ 4 * ((u - u₁ : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          exact h4.trans (Nat.cast_le.mpr hge)
      have htr := (logOdds_cond_transfer β hB₁_W hW_sub hnb_W).1 hC_sep.le hlo_M
        (fun σ => |betaCube β (b_fn e) e u₁ σ|) τ (fun _ => abs_nonneg _)
        (fun τ₁ τ₂ hEq => congrArg abs (hdep₁ τ₁ τ₂ hEq))
      exact hβu_abs_W.trans htr.2
    -- Cauchy–Schwarz on `μ`: `∫ |β_{u₁}| dμ ≤ √(∫ β_{u₁}^2 dμ)`
    have hL1_le_L2 : ∫ σ, |betaCube β (b_fn e) e u₁ σ| ∂μ ≤
        √(couplingMean (coupling β) (fun σ => betaCube β (b_fn e) e u₁ σ ^ 2)) := by
      have ht_sq := tendsto_integral_of_bounded hlim_μ
        (hcont₁.pow 2 : Continuous fun σ => betaCube β (b_fn e) e u₁ σ ^ 2)
        (show ∀ σ, |betaCube β (b_fn e) e u₁ σ ^ 2| ≤ (4 : ℝ) from fun σ => by
          rw [abs_of_nonneg (sq_nonneg _)]
          nlinarith [hbdd₁ σ, abs_nonneg (betaCube β (b_fn e) e u₁ σ), sq_abs (betaCube β (b_fn e) e u₁ σ)])
      simp_rw [integral_couplingLaw_eq] at ht_sq
      refine le_of_tendsto_of_tendsto ht_abs (Continuous.tendsto Real.continuous_sqrt _ |>.comp ht_sq)
        (Eventually.of_forall fun M_box => gibbsMean_abs_le_sqrt_sq _ _ _)
    -- Ratio `bondNorm u₁ ≤ bondNorm u / (c_d * 3 ^ (-E - 1))`:
    have hd_u₁_le : bondNorm (u₁ : ℝ) ≤ bondNorm (u : ℝ) / (c_d * (3 : ℝ) ^ (-E - 1)) := by
      have hu_u₁_le3 : (u : ℝ) / (u₁ : ℝ) ≤ 3 := by
        have hpos₁ : (0 : ℝ) < (u₁ : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [div_le_iff₀ hpos₁]
        exact_mod_cast (by omega : u ≤ 3 * u₁)
      have hrat := (hd_ratio (u₁ : ℝ) (u : ℝ) (by exact_mod_cast hu₁_ge1)
        (Nat.cast_le.mpr hu₁_le_u)).1
      have hE1_neg : -E - 1 ≤ 0 := by linarith [h.critical.energy_gt]
      have hpow_ge : (3 : ℝ) ^ (-E - 1) ≤ ((u : ℝ) / (u₁ : ℝ)) ^ (-E - 1) :=
        Real.rpow_le_rpow_of_nonpos (div_pos (Nat.cast_pos.mpr (by omega))
          (Nat.cast_pos.mpr (by omega))) hu_u₁_le3 hE1_neg
      have hdu₁_pos : 0 < bondNorm (u₁ : ℝ) :=
        h.critical.bondNorm_pos (u₁ : ℝ) (by exact_mod_cast hu₁_ge1)
      have h1 : (c_d * (3 : ℝ) ^ (-E - 1)) * bondNorm (u₁ : ℝ) ≤ bondNorm (u : ℝ) :=
        (le_div_iff₀ hdu₁_pos).mp ((mul_le_mul_of_nonneg_left hpow_ge hc_d.le).trans hrat)
      rw [le_div_iff₀ (mul_pos hc_d (Real.rpow_pos_of_pos (by norm_num) _))]
      linarith
    have hdu_pos : 0 < bondNorm (u : ℝ) := h.critical.bondNorm_pos (u : ℝ) (by exact_mod_cast hu1)
    calc |betaCube β (b_fn e) e u τ|
        ≤ Real.exp C_sep * (C'_p * bondNorm (u₁ : ℝ)) :=
          hub_lim.trans (mul_le_mul_of_nonneg_left (hL1_le_L2.trans hL2_u₁) (Real.exp_pos _).le)
      _ ≤ Real.exp C_sep * (C'_p * (bondNorm (u : ℝ) / (c_d * (3 : ℝ) ^ (-E - 1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd_u₁_le hC'_p.le) (Real.exp_pos _).le
      _ = (Real.exp C_sep * C'_p / (c_d * (3 : ℝ) ^ (-E - 1))) * bondNorm (u : ℝ) := by ring
      _ ≤ C_a * bondNorm (u : ℝ) :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hdu_pos.le
  · -- `1 ≤ u < 4`: `|betaCube| ≤ 2 ≤ (2 / d_min4) * bondNorm u`
    have hu_lt4 : u ≤ 4 := by omega
    have hbdd := (betaCube_basic β (b_fn e) e hu1).2.2.1 (hb_le1 e) τ
    have hrat := (hd_ratio 1 (u : ℝ) le_rfl (by exact_mod_cast hu1)).1
    simp only [div_one] at hrat
    have hE1_neg : -E - 1 ≤ 0 := by linarith [h.critical.energy_gt]
    have hpow_ge : (4 : ℝ) ^ (-E - 1) ≤ (u : ℝ) ^ (-E - 1) :=
      Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hu_lt4) hE1_neg
    have hdu_ge : d_min4 ≤ bondNorm (u : ℝ) := by
      have h1 : c_d * (4 : ℝ) ^ (-E - 1) ≤ bondNorm (u : ℝ) / bondNorm 1 :=
        (mul_le_mul_of_nonneg_left hpow_ge hc_d.le).trans hrat
      dsimp [d_min4]
      exact (le_div_iff₀ hd1_pos).mp h1
    have hdu_pos : 0 < bondNorm (u : ℝ) := lt_of_lt_of_le hd_min4_pos hdu_ge
    calc |betaCube β (b_fn e) e u τ|
        ≤ 2 := hbdd
      _ = (2 / d_min4) * d_min4 := (div_mul_cancel₀ 2 hd_min4_pos.ne').symm
      _ ≤ (2 / d_min4) * bondNorm (u : ℝ) :=
          mul_le_mul_of_nonneg_left hdu_ge (by positivity)
      _ ≤ C_a * bondNorm (u : ℝ) :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hdu_pos.le

private lemma supDist_symm (x y : Site) : supDist x y = supDist y x := by
  unfold supDist supNorm
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_)
  · have : (x - y) i = -((y - x) i) := by simp
    rw [this, Int.natAbs_neg]
    exact Finset.le_sup (f := fun j : Fin 3 => ((y - x) j).natAbs) (Finset.mem_univ i)
  · have : (y - x) i = -((x - y) i) := by simp
    rw [this, Int.natAbs_neg]
    exact Finset.le_sup (f := fun j : Fin 3 => ((x - y) j).natAbs) (Finset.mem_univ i)

/-- First- and second-order Taylor bounds on `ℝ` for smooth `F` satisfying
`|F x| + √A |F' x| + A |F'' x| ≤ M_f * exp(2 |x| / √A)`. -/
private lemma c2_first_and_second_diff_le {F F' F'' : ℝ → ℝ} {A M_f : ℝ}
    (hA : 0 < A) (hMf : 0 ≤ M_f)
    (hd1 : ∀ x, HasDerivAt F (F' x) x)
    (hd2 : ∀ x, HasDerivAt F' (F'' x) x)
    (hbnd : ∀ x, |F x| + √A * |F' x| + A * |F'' x| ≤ M_f * Real.exp (2 * |x| / √A)) :
    (∀ x, |F x| ≤ M_f * Real.exp (2 * |x| / √A)) ∧
    (∀ x, |F' x| ≤ (M_f / √A) * Real.exp (2 * |x| / √A)) ∧
    (∀ x y, |F' y - F' x| ≤
      (M_f / A) * (Real.exp (2 * |x| / √A) + Real.exp (2 * |y| / √A)) * |y - x|) ∧
    (∀ x y, |F y - F x - (y - x) * F' x| ≤
      (M_f / A) * (Real.exp (2 * |x| / √A) + Real.exp (2 * |y| / √A)) * (y - x) ^ 2) := by
  have hsqrtA : 0 < √A := Real.sqrt_pos.mpr hA
  have hF0 : ∀ x, |F x| ≤ M_f * Real.exp (2 * |x| / √A) := fun x => by
    have h1 := hbnd x
    have h2 : 0 ≤ √A * |F' x| := mul_nonneg hsqrtA.le (abs_nonneg _)
    have h3 : 0 ≤ A * |F'' x| := mul_nonneg hA.le (abs_nonneg _)
    linarith
  have hF1 : ∀ x, |F' x| ≤ (M_f / √A) * Real.exp (2 * |x| / √A) := fun x => by
    have h1 := hbnd x
    have h2 : √A * |F' x| ≤ M_f * Real.exp (2 * |x| / √A) := by
      linarith [abs_nonneg (F x), mul_nonneg hA.le (abs_nonneg (F'' x))]
    rw [div_mul_eq_mul_div, le_div_iff₀' hsqrtA]; exact h2
  have hF2 : ∀ z, |F'' z| ≤ (M_f / A) * Real.exp (2 * |z| / √A) := fun z => by
    have h1 := hbnd z
    have h2 : A * |F'' z| ≤ M_f * Real.exp (2 * |z| / √A) := by
      linarith [abs_nonneg (F z), mul_nonneg hsqrtA.le (abs_nonneg (F' z))]
    rw [div_mul_eq_mul_div, le_div_iff₀' hA]; exact h2
  have hseg_F2 : ∀ x y : ℝ, ∀ z ∈ segment ℝ x y,
      ‖F'' z‖ ≤ (M_f / A) * (Real.exp (2 * |x| / √A) + Real.exp (2 * |y| / √A)) := by
    intro x y z hz
    rw [Real.norm_eq_abs]
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    have habs_z : |a • x + b • y| ≤ max |x| |y| := by
      simp only [smul_eq_mul]
      calc |a * x + b * y|
          ≤ |a * x| + |b * y| := abs_add_le _ _
        _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * max |x| |y| + b * max |x| |y| :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
        _ = (a + b) * max |x| |y| := (add_mul a b _).symm
        _ = max |x| |y| := by rw [hab, one_mul]
    have hexp_z : Real.exp (2 * |a • x + b • y| / √A) ≤
        Real.exp (2 * |x| / √A) + Real.exp (2 * |y| / √A) := by
      have h1 : 2 * |a • x + b • y| / √A ≤ 2 * max |x| |y| / √A :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left habs_z zero_le_two) hsqrtA.le
      rcases max_cases |x| |y| with ⟨hmx, _⟩ | ⟨hmy, _⟩
      · rw [hmx] at h1
        linarith [Real.exp_le_exp.mpr h1, Real.exp_pos (2 * |y| / √A)]
      · rw [hmy] at h1
        linarith [Real.exp_le_exp.mpr h1, Real.exp_pos (2 * |x| / √A)]
    exact (hF2 _).trans (mul_le_mul_of_nonneg_left hexp_z (div_nonneg hMf hA.le))
  have hdiff1 : ∀ x y, |F' y - F' x| ≤
      (M_f / A) * (Real.exp (2 * |x| / √A) + Real.exp (2 * |y| / √A)) * |y - x| := by
    intro x y
    have hmvt := (convex_segment x y).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (hd2 z).hasDerivWithinAt) (hseg_F2 x y)
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
    simpa only [Real.norm_eq_abs] using hmvt
  refine ⟨hF0, hF1, hdiff1, fun x y => ?_⟩
  let B : ℝ := (M_f / A) * (Real.exp (2 * |x| / √A) + Real.exp (2 * |y| / √A))
  let φ : ℝ → ℝ := fun t => F t - F x - (t - x) * F' x
  have hφ_deriv : ∀ z, HasDerivAt φ (F' z - F' x) z := fun z => by
    have hlin : HasDerivAt (fun t => (t - x) * F' x) (1 * F' x) z :=
      ((hasDerivAt_id z).sub_const x).mul_const (F' x)
    rw [one_mul] at hlin
    exact ((hd1 z).sub_const (F x)).sub hlin
  have hφ'_bnd : ∀ z ∈ segment ℝ x y, ‖F' z - F' x‖ ≤ B * |y - x| := by
    intro z hz
    have hsub_seg : segment ℝ x z ⊆ segment ℝ x y :=
      (convex_segment x y).segment_subset (left_mem_segment ℝ x y) hz
    have hmvt_z := (convex_segment x z).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w _ => (hd2 w).hasDerivWithinAt)
      (fun w hw => hseg_F2 x y w (hsub_seg hw))
      (left_mem_segment ℝ x z) (right_mem_segment ℝ x z)
    rw [Real.norm_eq_abs] at hmvt_z
    have hzx_le : |z - x| ≤ |y - x| := by
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
      have : (a • x + b • y) - x = b * (y - x) := by
        simp only [smul_eq_mul]
        calc a * x + b * y - x = (a + b - 1) * x + b * (y - x) := by ring
          _ = b * (y - x) := by rw [hab]; ring
      rw [this, abs_mul, abs_of_nonneg hb]
      have hb1 : b ≤ 1 := by linarith
      calc b * |y - x| ≤ 1 * |y - x| := mul_le_mul_of_nonneg_right hb1 (abs_nonneg _)
        _ = |y - x| := one_mul _
    have hB_nn : 0 ≤ B := mul_nonneg (div_nonneg hMf hA.le) (by positivity)
    exact hmvt_z.trans (mul_le_mul_of_nonneg_left hzx_le hB_nn)
  have hmvt_φ := (convex_segment x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hφ_deriv z).hasDerivWithinAt) hφ'_bnd
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have hφx : φ x = 0 := by dsimp [φ]; ring
  rw [hφx, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt_φ
  calc |F y - F x - (y - x) * F' x|
      ≤ (B * |y - x|) * |y - x| := hmvt_φ
    _ = B * (y - x) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

set_option maxHeartbeats 3200000 in
/-- **Lemma A.11 Facts (b) & (c) on `ν = boxLaw β (closedCube c (6 * K₀ * r)) (boundaryField ...)`:**
Uniform 4th-moment, exponential-moment, and odd/exterior covariance bounds across all exterior
configurations `τ_ext : Site → Bool`, proved via `boxLaw β (closedCube c (6 * K₀ * r + 1)) 0`,
`fourth_moment_linearSpin_le_sq_secondMoment`, `expMoment_le`, `freeBox_pair_mono`,
`h.upstream.local_est.exists_sep_bound`, and `h.upstream.local_est.exists_cstar`. -/
lemma lem_A_11_fact_b_c {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    {K₀ : ℕ} (hK₀ : 4 ≤ K₀) {C_p : ℝ} (hCp : 0 < C_p) :
    ∃ c₀_bc C_bc : ℝ, 0 < c₀_bc ∧ 1 ≤ C_bc ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        let N := firstExcessScale β δ
        ∀ (c : Site) (r : ℕ) (w_i : Site → ℝ) (τ_ext : Site → Bool),
          1 ≤ r → ((12 * K₀ * r : ℕ) : ℝ) ≤ c₀_bc * (N : ℝ) →
          (∀ x, 0 ≤ w_i x) →
          (∀ x, x ∉ closedCube c r → w_i x = 0) →
          (∀ x, w_i x ≤ C_p / (r : ℝ) ^ 3) →
          let U := closedCube c (6 * K₀ * r)
          let ν_exp : ((Site → Bool) → ℝ) → ℝ :=
            boxExpect β U (boundaryField β U (fun y => spin (τ_ext y)))
          -- Fact (b1): `ν(exp(8 |Y| / √A_r)) ≤ C_bc` for every partial sum `Y` on `S_sub ⊆ closedCube c r`
          (∀ S_sub : Finset Site, S_sub ⊆ closedCube c r →
            ν_exp (fun σ => Real.exp (8 * |∑ x ∈ S_sub, w_i x * spin (σ x)| / √(criticalA r))) ≤
              C_bc) ∧
          -- Fact (b2): `√(ν(Y^4)) ≤ C_bc * (u / r)^6 * A_u` for `S_sub ⊆ closedCube c r ∩ closedCube z_e u`
          (∀ (z_e : Site) (u : ℕ) (S_sub : Finset Site),
            z_e ∈ closedCube c (5 * K₀ * r + 1) → 1 ≤ u → u ≤ r →
            S_sub ⊆ closedCube c r → S_sub ⊆ closedCube z_e u →
            √(ν_exp (fun σ => (∑ x ∈ S_sub, w_i x * spin (σ x)) ^ 4)) ≤
              C_bc * ((u : ℝ) / (r : ℝ)) ^ 6 * criticalA u) ∧
          -- Fact (c): `|ν(Z * Z')| ≤ C_bc * √(A_v / A_u) * √(ν(Z^2)) * √(ν(Z'^2))`
          (∀ (z_e : Site) (u v : ℕ) (Z Z' : (Site → Bool) → ℝ),
            z_e ∈ closedCube c (5 * K₀ * r + 1) → 1 ≤ u → u ≤ v → v ≤ r →
            (∀ σ, Z (fun x => !σ x) = -Z σ) →
            (∀ τ₁ τ₂, (∀ x ∈ closedCube z_e u, τ₁ x = τ₂ x) → Z τ₁ = Z τ₂) →
            (∀ τ₁ τ₂, (∀ y ∈ U \ closedCube z_e v, τ₁ y = τ₂ y) → Z' τ₁ = Z' τ₂) →
            |ν_exp (fun σ => Z σ * Z' σ)| ≤
              C_bc * √(criticalA v / criticalA u) *
                √(ν_exp (fun σ => Z σ ^ 2)) * √(ν_exp (fun σ => Z' σ ^ 2))) := by
  let pMinus : ℝ := (1 + 2 * Δ) / 2
  let pPlus : ℝ := (2 * Δ + 3 / 2) / 2
  have hpM1 : 1 < pMinus := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpM2 : pMinus < 2 * Δ := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpP1 : 2 * Δ < pPlus := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  have hpP2 : pPlus < 3 / 2 := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  obtain ⟨c_A, C_A, hc_A, hC_A, _, hA_ratio⟩ :=
    h.critical.critical_pair_bounds pMinus pPlus hpM1 hpM2 hpP1 hpP2
  obtain ⟨_, C_G, _, hC_G, hG_near⟩ := h.upstream.pair_near_critical
  obtain ⟨cstar_sep, hcstar_sep, hsep_gen⟩ := h.upstream.local_est.exists_sep_bound
  obtain ⟨C_sep, hC_sep, hsep_ev⟩ := hsep_gen (1 / 2 : ℝ) 14 (by norm_num) (by norm_num)
  obtain ⟨cstar_loc, _, C_loc, hcstar_loc, _, hC_loc, hloc_ev⟩ := h.upstream.local_est.exists_cstar
  have hA1_pos : 0 < criticalA 1 := h.critical.criticalA_pos 1
  -- Second-moment shell constant: for any `1 ≤ u` (`2 * u ≤ N`) and `S_sub ⊆ closedCube z u`
  -- with `0 ≤ w x ≤ B_w / u^3`, `∑_{x, y ∈ S_sub} w x w y plusPair β x y ≤ C_sh * B_w^2 * criticalA u`!
  let C_sh : ℝ := 27 * (C_A / criticalA 1 + 208 * C_G * (C_A + c_A⁻¹))
  have hC_sh_pos : 0 < C_sh := by dsimp [C_sh]; positivity
  let C_S2 : ℝ := C_sh * C_p ^ 2
  let C_exp8 : ℝ := Real.exp C_sep * (2 * Real.exp (32 * C_S2))
  let C_Y4 : ℝ := √(Real.exp C_sep * (48 * Real.exp (1 / 2 : ℝ))) * C_S2
  let K_loc : ℝ := 2 * max 1 C_loc
  let C_c1 : ℝ := √(C_A * K_loc ^ pPlus)
  let M_cr : ℝ := C_loc / √c_A
  let C_c2 : ℝ := Real.exp (M_cr + C_sep) * M_cr
  let C_bc : ℝ := max 1 (max (max C_exp8 C_Y4) (max C_c1 C_c2))
  let c₀_bc : ℝ := min 1 (min cstar_sep cstar_loc)
  refine ⟨c₀_bc, C_bc, lt_min zero_lt_one (lt_min hcstar_sep hcstar_loc), le_max_left _ _, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hG_near, hsep_ev, hloc_ev,
    h.upstream.free_state_exists, h.upstream.pair_eq_free, h.upstream.plus_trans_inv] with
    β hβ_gt hGβ hsep hloc hfree_lim hpair_free htrans
  have hβ_nn : 0 ≤ β := criticalCoupling_nonneg.trans (le_of_lt (show criticalCoupling < β from hβ_gt))
  have hCoupling0β : IsCoupling 0 β (coupling β) :=
    { symm := fun u v => by
        unfold coupling
        have hadj : Adjacent u v ↔ Adjacent v u := by
          unfold Adjacent
          rw [show (∑ i : Fin 3, |u i - v i|) = ∑ i : Fin 3, |v i - u i| from
            Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _]
        exact if_congr hadj rfl rfl
      zero := fun u v hna => by simp [coupling, hna]
      mem := fun u v ha => by simp [coupling, ha, hβ_nn] }
  -- Helper: on any finite box `Λ`, `0 ≤ boxExpect β Λ 0 (σ_x * σ_y) ≤ plusPair β x y` for `x, y ∈ Λ`:
  have hfree_pair_le_plus : ∀ (Λ : Finset Site) {x y : Site}, x ∈ Λ → y ∈ Λ →
      0 ≤ boxExpect β Λ 0 (fun σ => spin (σ x) * spin (σ y)) ∧
      boxExpect β Λ 0 (fun σ => spin (σ x) * spin (σ y)) ≤ plusPair β x y := by
    intro Λ x y hx hy
    have hnn : 0 ≤ boxExpect β Λ 0 (fun σ => spin (σ x) * spin (σ y)) := by
      unfold boxExpect
      have hsp : (spinProd (Pi.single ⟨x, hx⟩ 1 + Pi.single ⟨y, hy⟩ 1) : (Λ → Bool) → ℝ) =
          (fun σ => spin (extend Λ σ x) * spin (extend Λ σ y)) := by
        funext σ; rw [spinProd_add, spinProd_single, spinProd_single]; simp [extend, hx, hy]
      rw [← hsp]
      exact gibbsMean_spinProd_nonneg
        (fun a b : Λ => coupling β a.1 b.1)
        (fun a b => by unfold coupling; split_ifs; exact hβ_nn; exact le_rfl)
        (fun _ => 0) (fun _ => le_rfl) _
    refine ⟨hnn, ?_⟩
    have hcont_xy : Continuous (fun σ : Site → Bool => spin (σ x) * spin (σ y)) :=
      (continuous_spin_at x).mul (continuous_spin_at y)
    have ht := tendsto_integral_of_bounded hfree_lim hcont_xy
      (show ∀ σ : Site → Bool, |spin (σ x) * spin (σ y)| ≤ (1 : ℝ) from fun σ => by
        rw [abs_mul, abs_spin_eq_one, abs_spin_eq_one, mul_one])
    simp_rw [integral_boxLaw_eq] at ht
    have hprod2 : (fun σ : Site → Bool => ∏ i : Fin 2, spin (σ (![x, y] i))) =
        (fun σ : Site → Bool => spin (σ x) * spin (σ y)) := by
      funext σ; simp [Fin.prod_univ_two]
    have hlim_eq : plusPair β x y =
        ∫ σ, spin (σ x) * spin (σ y) ∂(fieldState β 0 : Measure (Site → Bool)) := by
      rw [hpair_free x y]; unfold stateCorr; simp_rw [hprod2]; exact ht.limUnder_eq
    rw [hlim_eq]
    refine ge_of_tendsto ht ?_
    let M₀ : ℕ := Λ.sup supNorm
    refine Filter.eventually_atTop.mpr ⟨M₀, fun M_box hM => ?_⟩
    have hΛ_sub : Λ ⊆ cube M_box := fun q hq => by
      have hcube_eq : cube M_box = closedCube 0 M_box := by unfold cube closedCube; simp
      rw [hcube_eq]
      exact (mem_closedCube_iff_supDist 0 q M_box).mpr
        (by simpa [supDist] using (Finset.le_sup hq).trans hM)
    exact freeBox_pair_mono hβ_nn hΛ_sub hx hy
  -- Helper: 3D shell upper bound on `∑_{x, y ∈ S_sub} w_i x * w_i y * plusPair β x y`
  -- for any `S_sub ⊆ closedCube z u` (`1 ≤ u`, `2 * u ≤ N`, `0 ≤ w_i x ≤ B_w / u^3`):
  have hshell_pair : ∀ (z : Site) (u : ℕ) (S_sub : Finset Site) (B_w : ℝ) (w : Site → ℝ),
      1 ≤ u → 2 * u ≤ firstExcessScale β δ → 0 ≤ B_w →
      S_sub ⊆ closedCube z u →
      (∀ x ∈ S_sub, 0 ≤ w x ∧ w x ≤ B_w / (u : ℝ) ^ 3) →
      (∑ x ∈ S_sub, ∑ y ∈ S_sub, w x * w y * plusPair β x y) ≤
        C_sh * B_w ^ 2 * criticalA u := by
    intro z u S_sub B_w w hu1 h2uN hBw hS_sub hw_bnd
    have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
    have hAu_pos : 0 < criticalA u := h.critical.criticalA_pos u
    have hG_nn : ∀ a b : Site, 0 ≤ plusPair β a b := fun a b => by
      let M_ab := max (supNorm a) (supNorm b)
      have hcube_eq : cube M_ab = closedCube 0 M_ab := by unfold cube closedCube; simp
      have ha_in : a ∈ cube M_ab := by
        rw [hcube_eq]; refine (mem_closedCube_iff_supDist 0 a M_ab).mpr ?_
        have ha0 : supDist a 0 = supNorm a := by simp [supDist]
        rw [ha0]; exact le_max_left (supNorm a) (supNorm b)
      have hb_in : b ∈ cube M_ab := by
        rw [hcube_eq]; refine (mem_closedCube_iff_supDist 0 b M_ab).mpr ?_
        have hb0 : supDist b 0 = supNorm b := by simp [supDist]
        rw [hb0]; exact le_max_right (supNorm a) (supNorm b)
      exact (hfree_pair_le_plus (cube M_ab) ha_in hb_in).1.trans
        (hfree_pair_le_plus (cube M_ab) ha_in hb_in).2
    have hG_le1 : ∀ a b : Site, plusPair β a b ≤ 1 := fun a b => by
      unfold plusPair plusExpect
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := 1)
        (Eventually.of_forall fun σ => ?_)).trans_eq ?_
      · rw [Real.norm_eq_abs, abs_mul, abs_spin_eq_one, abs_spin_eq_one, mul_one]
      · simp [probReal_univ]
    have hone_x : ∀ x ∈ S_sub,
        (∑ y ∈ S_sub, w y * plusPair β x y) ≤
          (C_A / criticalA 1 + 208 * C_G * (C_A + c_A⁻¹)) * B_w * criticalA u := by
      intro x hx
      let S0 := S_sub.filter fun y => supDist y x = 0
      let S1 := S_sub.filter fun y => 1 ≤ supDist y x ∧ supDist y x ≤ 2 * u
      have hcov : S_sub ⊆ S0 ∪ S1 := fun y hy => by
        simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
        have hx_d := (mem_closedCube_iff_supDist z x u).mp (hS_sub hx)
        have hy_d := (mem_closedCube_iff_supDist z y u).mp (hS_sub hy)
        have hyx : supDist y x ≤ 2 * u := by
          have htri := supDist_triangle y z x
          rw [supDist_symm z x] at htri; omega
        by_cases h0 : supDist y x = 0
        · exact Or.inl ⟨hy, h0⟩
        · exact Or.inr ⟨hy, by omega, hyx⟩
      have hsplit : ∑ y ∈ S_sub, w y * plusPair β x y ≤
          (∑ y ∈ S0, w y * plusPair β x y) + (∑ y ∈ S1, w y * plusPair β x y) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hcov fun y hy _ =>
          mul_nonneg (hw_bnd y (Finset.mem_union.mp hy |>.elim
            (fun h => (Finset.mem_filter.mp h).1) (fun h => (Finset.mem_filter.mp h).1))).1
            (hG_nn x y)).trans ?_
        rw [← Finset.sum_union_inter]
        linarith [Finset.sum_nonneg (s := S0 ∩ S1) fun y hy =>
          mul_nonneg (hw_bnd y (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).1).1 (hG_nn x y)]
      have hS0 : ∑ y ∈ S0, w y * plusPair β x y ≤ (C_A / criticalA 1) * B_w * criticalA u := by
        have hsub0 : S0 ⊆ {x} := fun y hy => by
          have hd0 := (Finset.mem_filter.mp hy).2
          rw [Finset.mem_singleton]; funext i
          have hi : ((y - x) i).natAbs ≤ 0 :=
            (Finset.le_sup (f := fun j : Fin 3 => ((y - x) j).natAbs) (Finset.mem_univ i)).trans hd0.le
          have hsub : y i - x i = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hi)
          omega
        calc ∑ y ∈ S0, w y * plusPair β x y
            ≤ ∑ _y ∈ ({x} : Finset Site), B_w / (u : ℝ) ^ 3 := by
              refine (Finset.sum_le_sum_of_subset_of_nonneg hsub0 fun y hy _ =>
                mul_nonneg (hw_bnd y (Finset.mem_singleton.mp hy ▸ hx)).1 (hG_nn x y)).trans
                (Finset.sum_le_sum fun y hy => ?_)
              have hyx : y = x := Finset.mem_singleton.mp hy; subst hyx
              calc w y * plusPair β y y ≤ (B_w / (u : ℝ) ^ 3) * 1 :=
                    mul_le_mul (hw_bnd y hx).2 (hG_le1 y y) (hG_nn y y) (by positivity)
                _ = B_w / (u : ℝ) ^ 3 := mul_one _
          _ = B_w / (u : ℝ) ^ 3 := by simp
          _ ≤ (C_A / criticalA 1) * B_w * criticalA u := by
              have hA1u := (hA_ratio 1 u le_rfl hu1).2
              simp only [Nat.cast_one, div_one] at hA1u
              have hu_ge1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
              have hpow_le : (u : ℝ) ^ pPlus ≤ (u : ℝ) ^ (3 : ℕ) := by
                rw [← Real.rpow_natCast]
                exact Real.rpow_le_rpow_of_exponent_le hu_ge1 (by push_cast; linarith)
              have h1 : criticalA 1 ≤ C_A * (u : ℝ) ^ 3 * criticalA u :=
                ((div_le_iff₀ hAu_pos).mp hA1u).trans
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hpow_le hC_A.le) hAu_pos.le)
              rw [div_le_iff₀ (pow_pos hu_pos 3)]
              have hm := mul_le_mul_of_nonneg_left h1 (div_nonneg hBw hA1_pos.le)
              have hl : (B_w / criticalA 1) * criticalA 1 = B_w := div_mul_cancel₀ _ hA1_pos.ne'
              have hr_eq : (B_w / criticalA 1) * (C_A * (u : ℝ) ^ 3 * criticalA u) =
                  (C_A / criticalA 1) * B_w * criticalA u * (u : ℝ) ^ 3 := by
                field_simp [hA1_pos.ne']
              linarith
      have hS1 : ∑ y ∈ S1, w y * plusPair β x y ≤
          208 * C_G * (C_A + c_A⁻¹) * B_w * criticalA u := by
        have hmaps : ∀ y ∈ S1, supDist y x ∈ Finset.Icc 1 (2 * u) := fun y hy =>
          Finset.mem_Icc.mpr (Finset.mem_filter.mp hy).2
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        have hshell : ∀ k ∈ Finset.Icc 1 (2 * u),
            (∑ y ∈ S1.filter (fun y => supDist y x = k), w y * plusPair β x y) ≤
            (B_w / (u : ℝ) ^ 3) * (104 * C_G * (C_A + c_A⁻¹) * (u : ℝ) ^ 2 * criticalA u) := by
          intro k hk
          obtain ⟨hk1, hk2u⟩ := Finset.mem_Icc.mp hk
          have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
          have hsub_k : S1.filter (fun y => supDist y x = k) ⊆
              (closedCube x k).filter (fun y => supDist y x = k) := fun y hy =>
            Finset.mem_filter.mpr
              ⟨(mem_closedCube_iff_supDist x y k).mpr (Finset.mem_filter.mp hy).2.le,
                (Finset.mem_filter.mp hy).2⟩
          -- Bound `criticalA k ≤ ((C_A + c_A⁻¹) * (2 * u / k) ^ pPlus) * criticalA u` (even simpler:
          -- if `k ≤ u`, `criticalA k ≤ C_A * (u / k) ^ pPlus * criticalA u`;
          -- if `u < k ≤ 2 * u`, `criticalA k ≤ c_A⁻¹ * criticalA u`!)
          have hAk_ub : criticalA k ≤ (C_A * ((u : ℝ) / (k : ℝ)) ^ pPlus + c_A⁻¹) * criticalA u := by
            by_cases hku : k ≤ u
            · have h1 := (div_le_iff₀ hAu_pos).mp (hA_ratio k u hk1 hku).2
              linarith [mul_nonneg (inv_nonneg.mpr hc_A.le) hAu_pos.le]
            · have huk : u ≤ k := by omega
              have hAk_pos : 0 < criticalA k := h.critical.criticalA_pos k
              have h1 := (hA_ratio u k hu1 huk).1
              have hge1 : (1 : ℝ) ≤ (k : ℝ) / (u : ℝ) := (one_le_div hu_pos).mpr (Nat.cast_le.mpr huk)
              have h2 : c_A ≤ criticalA u / criticalA k :=
                (le_mul_of_one_le_right hc_A.le (Real.one_le_rpow hge1 (by linarith))).trans h1
              have h3 : criticalA k ≤ c_A⁻¹ * criticalA u := by
                have hm := mul_le_mul_of_nonneg_left ((le_div_iff₀ hAk_pos).mp h2) (inv_nonneg.mpr hc_A.le)
                rwa [← mul_assoc, inv_mul_cancel₀ hc_A.ne', one_mul] at hm
              have hnn_l : 0 ≤ C_A * ((u : ℝ) / (k : ℝ)) ^ pPlus * criticalA u := by positivity
              linarith
          have hterm_k : ∀ y ∈ S1.filter (fun y => supDist y x = k),
              w y * plusPair β x y ≤
              (B_w / (u : ℝ) ^ 3) *
                (C_G * (C_A * ((u : ℝ) / (k : ℝ)) ^ pPlus + c_A⁻¹) * criticalA u) := by
            intro y hy
            have hyS : y ∈ S_sub := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
            have hdist : supDist y x = k := (Finset.mem_filter.mp hy).2
            have hyx_ne : y - x ≠ 0 := by
              intro h0
              have : supDist y x = 0 := by
                unfold supDist supNorm; rw [h0]
                exact Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ => by simp)
              omega
            have htr := (htrans 0 (y - x) x).1
            rw [zero_add, sub_add_cancel] at htr
            have hG_yx := (hGβ (y - x) hyx_ne).2
            rw [show supNorm (y - x) = k from hdist,
              Nat.min_eq_left (hk2u.trans h2uN), ← htr] at hG_yx
            have hG_ub : plusPair β x y ≤
                C_G * (C_A * ((u : ℝ) / (k : ℝ)) ^ pPlus + c_A⁻¹) * criticalA u :=
              hG_yx.trans ((mul_le_mul_of_nonneg_left hAk_ub hC_G.le).trans_eq (by ring))
            exact mul_le_mul (hw_bnd y hyS).2 hG_ub (hG_nn x y) (by positivity)
          have hk2_mul : (k : ℝ) ^ 2 * (C_A * ((u : ℝ) / (k : ℝ)) ^ pPlus + c_A⁻¹) ≤
              4 * (C_A + c_A⁻¹) * (u : ℝ) ^ 2 := by
            have hk_le_2u : (k : ℝ) ≤ 2 * (u : ℝ) := by exact_mod_cast hk2u
            have hk2_le : (k : ℝ) ^ 2 ≤ 4 * (u : ℝ) ^ 2 := by nlinarith
            have h1 : (k : ℝ) ^ 2 * ((u : ℝ) / (k : ℝ)) ^ pPlus ≤ 4 * (u : ℝ) ^ 2 := by
              rw [Real.div_rpow hu_pos.le hk_pos.le, div_eq_mul_inv, ← Real.rpow_neg hk_pos.le]
              calc (k : ℝ) ^ (2 : ℕ) * ((u : ℝ) ^ pPlus * (k : ℝ) ^ (-pPlus))
                  = (u : ℝ) ^ pPlus * ((k : ℝ) ^ (2 : ℕ) * (k : ℝ) ^ (-pPlus)) := by ring
                _ = (u : ℝ) ^ pPlus * (k : ℝ) ^ (2 - pPlus) := by
                    rw [← Real.rpow_natCast, ← Real.rpow_add hk_pos]; congr 1
                _ ≤ (u : ℝ) ^ pPlus * (2 * (u : ℝ)) ^ (2 - pPlus) :=
                    mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow hk_pos.le hk_le_2u (by linarith)) (by positivity)
                _ ≤ (2 * (u : ℝ)) ^ pPlus * (2 * (u : ℝ)) ^ (2 - pPlus) :=
                    mul_le_mul_of_nonneg_right
                      (Real.rpow_le_rpow hu_pos.le (by linarith) (by linarith)) (by positivity)
                _ = (2 * (u : ℝ)) ^ (2 : ℕ) := by
                    rw [← Real.rpow_add (by positivity),
                      show pPlus + (2 - pPlus) = ((2 : ℕ) : ℝ) by push_cast; ring,
                      Real.rpow_natCast]
                _ = 4 * (u : ℝ) ^ 2 := by ring
            have hm1 := mul_le_mul_of_nonneg_left h1 hC_A.le
            have hm2 := mul_le_mul_of_nonneg_left hk2_le (inv_nonneg.mpr hc_A.le)
            linarith
          calc ∑ y ∈ S1.filter (fun y => supDist y x = k), w y * plusPair β x y
              ≤ (26 * (k : ℝ) ^ 2) *
                  ((B_w / (u : ℝ) ^ 3) *
                    (C_G * (C_A * ((u : ℝ) / (k : ℝ)) ^ pPlus + c_A⁻¹) * criticalA u)) := by
                refine (Finset.sum_le_sum hterm_k).trans ?_
                rw [Finset.sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right
                  ((Nat.cast_le.mpr (Finset.card_le_card hsub_k)).trans (card_shell_supDist_le x hk1))
                  (by positivity)
            _ = (26 * C_G * (B_w / (u : ℝ) ^ 3) * criticalA u) *
                  ((k : ℝ) ^ 2 * (C_A * ((u : ℝ) / (k : ℝ)) ^ pPlus + c_A⁻¹)) := by ring
            _ ≤ (26 * C_G * (B_w / (u : ℝ) ^ 3) * criticalA u) * (4 * (C_A + c_A⁻¹) * (u : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_left hk2_mul (by positivity)
            _ = (B_w / (u : ℝ) ^ 3) * (104 * C_G * (C_A + c_A⁻¹) * (u : ℝ) ^ 2 * criticalA u) := by ring
        have hcard_Icc : ((Finset.Icc 1 (2 * u)).card : ℝ) = 2 * (u : ℝ) := by
          rw [Nat.card_Icc]; exact_mod_cast (by omega : 2 * u + 1 - 1 = 2 * u)
        calc ∑ k ∈ Finset.Icc 1 (2 * u),
              ∑ y ∈ S1.filter (fun y => supDist y x = k), w y * plusPair β x y
            ≤ (2 * (u : ℝ)) *
                ((B_w / (u : ℝ) ^ 3) * (104 * C_G * (C_A + c_A⁻¹) * (u : ℝ) ^ 2 * criticalA u)) := by
              refine (Finset.sum_le_sum hshell).trans ?_
              rw [Finset.sum_const, nsmul_eq_mul, hcard_Icc]
          _ = 208 * C_G * (C_A + c_A⁻¹) * B_w * criticalA u := by
              field_simp [hu_pos.ne']; ring
      calc ∑ y ∈ S_sub, w y * plusPair β x y
          ≤ (C_A / criticalA 1) * B_w * criticalA u +
            208 * C_G * (C_A + c_A⁻¹) * B_w * criticalA u := hsplit.trans (add_le_add hS0 hS1)
        _ = (C_A / criticalA 1 + 208 * C_G * (C_A + c_A⁻¹)) * B_w * criticalA u := by ring
    have hsum_w : ∑ x ∈ S_sub, w x ≤ 27 * B_w := by
      have hcard_le : (S_sub.card : ℝ) ≤ 27 * (u : ℝ) ^ 3 := by
        have h1 : (S_sub.card : ℝ) ≤ ((closedCube z u).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hS_sub)
        rw [card_closedCube_eq] at h1
        have hu_ge1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
        have h2 : ((2 * u + 1 : ℕ) : ℝ) ^ 3 ≤ (3 * (u : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 3
        refine h1.trans (by push_cast at h2 ⊢; linarith [show (3 * (u : ℝ)) ^ 3 = 27 * (u : ℝ) ^ 3 by ring])
      calc ∑ x ∈ S_sub, w x
          ≤ ∑ _x ∈ S_sub, B_w / (u : ℝ) ^ 3 := Finset.sum_le_sum fun x hx => (hw_bnd x hx).2
        _ = (S_sub.card : ℝ) * (B_w / (u : ℝ) ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (27 * (u : ℝ) ^ 3) * (B_w / (u : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 27 * B_w := by field_simp [hu_pos.ne']
    calc ∑ x ∈ S_sub, ∑ y ∈ S_sub, w x * w y * plusPair β x y
        = ∑ x ∈ S_sub, w x * (∑ y ∈ S_sub, w y * plusPair β x y) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
      _ ≤ ∑ x ∈ S_sub, w x * ((C_A / criticalA 1 + 208 * C_G * (C_A + c_A⁻¹)) * B_w * criticalA u) :=
          Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hone_x x hx) (hw_bnd x hx).1
      _ = (∑ x ∈ S_sub, w x) * ((C_A / criticalA 1 + 208 * C_G * (C_A + c_A⁻¹)) * B_w * criticalA u) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (27 * B_w) * ((C_A / criticalA 1 + 208 * C_G * (C_A + c_A⁻¹)) * B_w * criticalA u) :=
          mul_le_mul_of_nonneg_right hsum_w (by positivity)
      _ = C_sh * B_w ^ 2 * criticalA u := by dsimp [C_sh]; ring
  -- Now prove Facts (b1), (b2), (c) for given `c, r, w_i, τ_ext`:
  intro N c r w_i τ_ext hr1 h12Kr_N hw_nn hw_supp hw_dens U ν_exp
  let U_plus := closedCube c (6 * K₀ * r + 1)
  let B_int := closedCube c (5 * K₀ * r + 2 * r)
  have hB_int_U : B_int ⊆ U := AppA1Local261GProof.closedCube_mono c (by nlinarith)
  have hU_Uplus : U ⊆ U_plus := AppA1Local261GProof.closedCube_mono c (Nat.le_succ _)
  have hnb_U : ∀ x ∈ U, neighbours x ⊆ U_plus := fun x hx =>
    closedCube_neighbours_subset c (6 * K₀ * r) hx
  have h2r_N : 2 * r ≤ N := by
    have : ((2 * r : ℕ) : ℝ) ≤ (N : ℝ) := by
      have h1 : ((2 * r : ℕ) : ℝ) ≤ ((12 * K₀ * r : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by nlinarith)
      exact h1.trans (h12Kr_N.trans
        ((mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg N)).trans_eq (one_mul _)))
    exact_mod_cast this
  -- `logOdds` bound between `B_int` and `outerBoundary U` on `U_plus`:
  have hlo_U : ∀ η : Site → Bool,
      |logOdds (boxLaw β U_plus 0 : Measure _) B_int (outerBoundary U) η| ≤ C_sep := by
    intro η
    have hD_sub : outerBoundary U ⊆ U_plus := fun y hy =>
      (mem_closedCube_iff_supDist c y (6 * K₀ * r + 1)).mpr
        (outerBoundary_closedCube_dist c (6 * K₀ * r) hy).le
    have hdisj : Disjoint B_int (outerBoundary U) := Finset.disjoint_left.mpr fun y hyB hyD =>
      (Finset.mem_sdiff.mp hyD).2 (hB_int_U hyB)
    have hKr_sep : ((K₀ * r : ℕ) : ℝ) ≤ cstar_sep * (N : ℝ) := by
      have h1 : ((K₀ * r : ℕ) : ℝ) ≤ ((12 * K₀ * r : ℕ) : ℝ) := Nat.cast_le.mpr (by nlinarith)
      exact h1.trans (h12Kr_N.trans (mul_le_mul_of_nonneg_right
        ((min_le_right _ _).trans (min_le_left _ _)) (Nat.cast_nonneg N)))
    refine hsep (coupling β) hCoupling0β U_plus B_int (outerBoundary U) 0 η
      (hB_int_U.trans hU_Uplus) hD_sub hdisj (K₀ * r) (by nlinarith) hKr_sep ?_ ?_
    · intro b₁ hb₁ b₂ hb₂
      have hd₁ := (mem_closedCube_iff_supDist c b₁ _).mp hb₁
      have hd₂ := (mem_closedCube_iff_supDist c b₂ _).mp hb₂
      have htri := supDist_triangle b₁ c b₂
      rw [supDist_symm c b₂] at htri
      have hle : supDist b₁ b₂ ≤ 14 * (K₀ * r) := by nlinarith
      exact_mod_cast hle
    · intro b hb d hd
      have hdb := (mem_closedCube_iff_supDist c b _).mp hb
      have hdd := outerBoundary_closedCube_dist c (6 * K₀ * r) hd
      have htri := supDist_triangle d b c
      rw [supDist_symm d b] at htri
      have hge : (K₀ - 2) * r ≤ supDist b d := by
        have hk : K₀ - 2 + 5 * K₀ + 2 = 6 * K₀ := by omega
        nlinarith
      have hhalf : (1 / 2 : ℝ) * ((K₀ * r : ℕ) : ℝ) ≤ (((K₀ - 2) * r : ℕ) : ℝ) := by
        have : K₀ * r ≤ 2 * ((K₀ - 2) * r) := by
          have hk : K₀ ≤ 2 * (K₀ - 2) := by omega
          nlinarith
        have hr : ((K₀ * r : ℕ) : ℝ) ≤ 2 * (((K₀ - 2) * r : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      exact hhalf.trans (Nat.cast_le.mpr hge)
  have htransfer_Bint := (logOdds_cond_transfer β hB_int_U hU_Uplus hnb_U).1 hC_sep.le hlo_U
  -- Helper: second moment of `∑ x ∈ S_sub, w_i x * spin (σ x)` under `boxExpect β U_plus 0`:
  have hsecond_Uplus : ∀ (S_sub : Finset Site), S_sub ⊆ B_int →
      let φ_U : U_plus → ℝ := fun u => if u.1 ∈ S_sub then w_i u.1 else 0
      secondMoment (fun a b : U_plus => coupling β a.1 b.1) φ_U =
        boxExpect β U_plus 0 (fun σ => (∑ x ∈ S_sub, w_i x * spin (σ x)) ^ 2) ∧
      secondMoment (fun a b : U_plus => coupling β a.1 b.1) φ_U ≤
        ∑ x ∈ S_sub, ∑ y ∈ S_sub, w_i x * w_i y * plusPair β x y := by
    intro S_sub hS_B φ_U
    have hS_Up : S_sub ⊆ U_plus := hS_B.trans (hB_int_U.trans hU_Uplus)
    have hlin_eq : ∀ ξ : U_plus → Bool,
        linearSpin φ_U ξ = ∑ x ∈ S_sub, w_i x * spin (extend U_plus ξ x) := by
      intro ξ; unfold linearSpin
      dsimp [φ_U]
      simp_rw [ite_mul, zero_mul, ← Finset.sum_filter]
      refine Finset.sum_bij (fun (u : U_plus) _ => u.1)
        (fun u hu => (Finset.mem_filter.mp hu).2)
        (fun u₁ _ u₂ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, hS_Up hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
        (fun u _ => by simp [extend, u.2])
    have heq : secondMoment (fun a b : U_plus => coupling β a.1 b.1) φ_U =
        boxExpect β U_plus 0 (fun σ => (∑ x ∈ S_sub, w_i x * spin (σ x)) ^ 2) := by
      unfold secondMoment boxExpect
      congr 1; funext ξ; rw [hlin_eq ξ]
    refine ⟨heq, ?_⟩
    rw [heq]
    have hsq_sum : (fun σ : Site → Bool => (∑ x ∈ S_sub, w_i x * spin (σ x)) ^ 2) =
        (fun σ => ∑ x ∈ S_sub, ∑ y ∈ S_sub, (w_i x * w_i y) * (spin (σ x) * spin (σ y))) := by
      funext σ; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    unfold boxExpect
    have hexp_sum :
        (fun ξ : U_plus → Bool => (∑ x ∈ S_sub, w_i x * spin (extend U_plus ξ x)) ^ 2) =
        (fun ξ => ∑ x ∈ S_sub, ∑ y ∈ S_sub,
          (w_i x * w_i y) * (spin (extend U_plus ξ x) * spin (extend U_plus ξ y))) := by
      funext ξ; exact congrFun hsq_sum (extend U_plus ξ)
    rw [hexp_sum, gibbsMean_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [gibbsMean_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    rw [gibbsMean_const_mul]
    exact mul_le_mul_of_nonneg_left
      (hfree_pair_le_plus U_plus (hS_Up hx) (hS_Up hy)).2
      (mul_nonneg (hw_nn x) (hw_nn y))
  have hJ_Up_symm : ∀ a b : U_plus, coupling β a.1 b.1 = coupling β b.1 a.1 :=
    fun a b => hCoupling0β.symm a.1 b.1
  have hJ_Up_diag : ∀ a : U_plus, coupling β a.1 a.1 = 0 := fun a => by
    unfold coupling Adjacent; simp
  have hJ_Up_nn : ∀ a b : U_plus, 0 ≤ coupling β a.1 b.1 := fun a b => by
    unfold coupling; split_ifs; exact hβ_nn; exact le_rfl
  refine ⟨?_, ?_, ?_⟩
  · -- Fact (b1): `ν(exp(8 |Y| / √A_r)) ≤ C_bc`
    intro S_sub hS_r
    have hS_B : S_sub ⊆ B_int :=
      hS_r.trans (AppA1Local261GProof.closedCube_mono c (by nlinarith))
    let Y_fn : (Site → Bool) → ℝ := fun σ => ∑ x ∈ S_sub, w_i x * spin (σ x)
    let Φ_exp : (Site → Bool) → ℝ := fun σ => Real.exp (8 * |Y_fn σ| / √(criticalA r))
    have hΦ_dep : ∀ τ₁ τ₂ : Site → Bool, (∀ x ∈ B_int, τ₁ x = τ₂ x) → Φ_exp τ₁ = Φ_exp τ₂ := by
      intro τ₁ τ₂ hEq; dsimp [Φ_exp, Y_fn]
      have hsum : (∑ x ∈ S_sub, w_i x * spin (τ₁ x)) = ∑ x ∈ S_sub, w_i x * spin (τ₂ x) :=
        Finset.sum_congr rfl fun x hx => by rw [hEq x (hS_B hx)]
      rw [hsum]
    have htr := (htransfer_Bint Φ_exp τ_ext (fun _ => (Real.exp_pos _).le) hΦ_dep).2
    let φ_U : U_plus → ℝ := fun u => if u.1 ∈ S_sub then w_i u.1 else 0
    have hφ_nn : ∀ u : U_plus, 0 ≤ φ_U u := fun u => by
      dsimp [φ_U]; split_ifs; exact hw_nn u.1; exact le_rfl
    have hAr_pos : 0 < criticalA r := h.critical.criticalA_pos r
    have hsqrtAr_pos : 0 < √(criticalA r) := Real.sqrt_pos.mpr hAr_pos
    have h2nd_le : secondMoment (fun a b : U_plus => coupling β a.1 b.1) φ_U ≤ C_S2 * criticalA r :=
      (hsecond_Uplus S_sub hS_B).2.trans
        (hshell_pair c r S_sub C_p w_i hr1 h2r_N hCp.le hS_r
          fun x _ => ⟨hw_nn x, hw_dens x⟩)
    -- Bound `boxExpect β U_plus 0 Φ_exp ≤ 2 * expMoment J_Up φ_U (8 / √A_r)`:
    have hS_Up : S_sub ⊆ U_plus := hS_B.trans (hB_int_U.trans hU_Uplus)
    have hlin_eq : ∀ ξ : U_plus → Bool, linearSpin φ_U ξ = Y_fn (extend U_plus ξ) := by
      intro ξ; unfold linearSpin; dsimp [φ_U, Y_fn]
      simp_rw [ite_mul, zero_mul, ← Finset.sum_filter]
      refine Finset.sum_bij (fun (u : U_plus) _ => u.1)
        (fun u hu => (Finset.mem_filter.mp hu).2)
        (fun u₁ _ u₂ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, hS_Up hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
        (fun u _ => by simp [extend, u.2])
    have hexp_neg_eq :
        gibbsMean (fun a b : U_plus => coupling β a.1 b.1) (fun _ => 0)
          (fun ξ => Real.exp (-(8 / √(criticalA r)) * linearSpin φ_U ξ)) =
        expMoment (fun a b : U_plus => coupling β a.1 b.1) φ_U (8 / √(criticalA r)) := by
      unfold expMoment
      rw [← gibbsMean_zero_field_flip (fun a b : U_plus => coupling β a.1 b.1)
        (fun ξ => Real.exp (-(8 / √(criticalA r)) * linearSpin φ_U ξ))]
      congr 1; funext ξ
      have hlin_flip : linearSpin φ_U (fun u => !ξ u) = -linearSpin φ_U ξ := by
        unfold linearSpin; simp_rw [spin_not, mul_neg, Finset.sum_neg_distrib]
      rw [hlin_flip]; congr 1; ring
    have hUp_exp_le : boxExpect β U_plus 0 Φ_exp ≤ 2 * Real.exp (32 * C_S2) := by
      have hpt : ∀ ξ : U_plus → Bool,
          Φ_exp (extend U_plus ξ) ≤
            Real.exp ((8 / √(criticalA r)) * linearSpin φ_U ξ) +
            Real.exp (-(8 / √(criticalA r)) * linearSpin φ_U ξ) := by
        intro ξ; dsimp [Φ_exp]
        rw [← hlin_eq ξ, show 8 * |linearSpin φ_U ξ| / √(criticalA r) =
          (8 / √(criticalA r)) * |linearSpin φ_U ξ| by ring]
        rcases le_or_gt 0 (linearSpin φ_U ξ) with h0 | h0
        · rw [abs_of_nonneg h0]; linarith [Real.exp_pos (-(8 / √(criticalA r)) * linearSpin φ_U ξ)]
        · rw [abs_of_neg h0]
          have : (8 / √(criticalA r)) * (-linearSpin φ_U ξ) = -(8 / √(criticalA r)) * linearSpin φ_U ξ := by ring
          rw [this]; linarith [Real.exp_pos ((8 / √(criticalA r)) * linearSpin φ_U ξ)]
      unfold boxExpect
      have hm := gibbsMean_mono (fun a b : U_plus => coupling β a.1 b.1) (fun _ => 0) hpt
      have hadd : gibbsMean (fun a b : U_plus => coupling β a.1 b.1) (fun _ => 0)
          (fun ξ => Real.exp ((8 / √(criticalA r)) * linearSpin φ_U ξ) +
            Real.exp (-(8 / √(criticalA r)) * linearSpin φ_U ξ)) =
          2 * expMoment (fun a b : U_plus => coupling β a.1 b.1) φ_U (8 / √(criticalA r)) := by
        have hsplit_gm :
            gibbsMean (fun a b : U_plus => coupling β a.1 b.1) (fun _ => 0)
              (fun ξ => Real.exp ((8 / √(criticalA r)) * linearSpin φ_U ξ) +
                Real.exp (-(8 / √(criticalA r)) * linearSpin φ_U ξ)) =
            expMoment (fun a b : U_plus => coupling β a.1 b.1) φ_U (8 / √(criticalA r)) +
            gibbsMean (fun a b : U_plus => coupling β a.1 b.1) (fun _ => 0)
              (fun ξ => Real.exp (-(8 / √(criticalA r)) * linearSpin φ_U ξ)) := by
          unfold expMoment gibbsMean
          simp_rw [mul_add, Finset.sum_add_distrib, add_div]
        rw [hsplit_gm, hexp_neg_eq]; ring
      rw [hadd] at hm
      have hem := expMoment_le (fun a b : U_plus => coupling β a.1 b.1)
        hJ_Up_symm hJ_Up_diag hJ_Up_nn φ_U hφ_nn (u := 8 / √(criticalA r)) (by positivity)
      have hexp_arg : (8 / √(criticalA r)) ^ 2 *
          secondMoment (fun a b : U_plus => coupling β a.1 b.1) φ_U / 2 ≤ 32 * C_S2 := by
        have h1 : (8 / √(criticalA r)) ^ 2 = 64 / criticalA r := by
          rw [div_pow, Real.sq_sqrt hAr_pos.le]; norm_num
        rw [h1]
        have hm2 := mul_le_mul_of_nonneg_left h2nd_le (div_nonneg (by norm_num : (0 : ℝ) ≤ 32) hAr_pos.le)
        have hl : (32 / criticalA r) * secondMoment (fun a b : U_plus => coupling β a.1 b.1) φ_U =
            (64 / criticalA r) * secondMoment (fun a b : U_plus => coupling β a.1 b.1) φ_U / 2 := by ring
        have hr_eq : (32 / criticalA r) * (C_S2 * criticalA r) = 32 * C_S2 := by
          field_simp [hAr_pos.ne']
        linarith
      exact hm.trans (mul_le_mul_of_nonneg_left (hem.trans (Real.exp_le_exp.mpr hexp_arg)) zero_le_two)
    calc ν_exp Φ_exp
        ≤ Real.exp C_sep * (2 * Real.exp (32 * C_S2)) :=
          htr.trans (mul_le_mul_of_nonneg_left hUp_exp_le (Real.exp_pos _).le)
      _ = C_exp8 := rfl
      _ ≤ C_bc := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  · -- Fact (b2): `√(ν(Y^4)) ≤ C_bc * (u / r)^6 * A_u`
    intro z_e u S_sub hze hu1 hur hS_r hS_u
    have hze_B : closedCube z_e u ⊆ B_int := by
      refine closedCube_subset_of_supDist ?_
      have := (mem_closedCube_iff_supDist c z_e (5 * K₀ * r + 1)).mp hze
      nlinarith
    have hS_B : S_sub ⊆ B_int := hS_u.trans hze_B
    let Φ_4 : (Site → Bool) → ℝ := fun σ => (∑ x ∈ S_sub, w_i x * spin (σ x)) ^ 4
    have hΦ4_dep : ∀ τ₁ τ₂ : Site → Bool, (∀ x ∈ B_int, τ₁ x = τ₂ x) → Φ_4 τ₁ = Φ_4 τ₂ := by
      intro τ₁ τ₂ hEq; dsimp [Φ_4]; congr 1
      exact Finset.sum_congr rfl fun x hx => by rw [hEq x (hS_B hx)]
    have htr := (htransfer_Bint Φ_4 τ_ext (fun _ => by dsimp [Φ_4]; positivity) hΦ4_dep).2
    let φ_U : U_plus → ℝ := fun q => if q.1 ∈ S_sub then w_i q.1 else 0
    have hφ_nn : ∀ q : U_plus, 0 ≤ φ_U q := fun q => by
      dsimp [φ_U]; split_ifs; exact hw_nn q.1; exact le_rfl
    have hS_Up : S_sub ⊆ U_plus := hS_B.trans (hB_int_U.trans hU_Uplus)
    have hlin_eq : ∀ ξ : U_plus → Bool,
        linearSpin φ_U ξ = ∑ x ∈ S_sub, w_i x * spin (extend U_plus ξ x) := by
      intro ξ; unfold linearSpin; dsimp [φ_U]
      simp_rw [ite_mul, zero_mul, ← Finset.sum_filter]
      refine Finset.sum_bij (fun (q : U_plus) _ => q.1)
        (fun q hq => (Finset.mem_filter.mp hq).2)
        (fun q₁ _ q₂ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, hS_Up hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
        (fun q _ => by simp [extend, q.2])
    have h4th := fourth_moment_linearSpin_le_sq_secondMoment
      (fun a b : U_plus => coupling β a.1 b.1) hJ_Up_symm hJ_Up_diag hJ_Up_nn φ_U hφ_nn
    have hUp_4_eq : boxExpect β U_plus 0 Φ_4 =
        gibbsMean (fun a b : U_plus => coupling β a.1 b.1) (fun _ => 0)
          (fun ξ => linearSpin φ_U ξ ^ 4) := by
      unfold boxExpect; congr 1; funext ξ; dsimp [Φ_4]; rw [hlin_eq ξ]
    let B_w : ℝ := C_p * ((u : ℝ) / (r : ℝ)) ^ 3
    have h2u_N : 2 * u ≤ N := (Nat.mul_le_mul_left 2 hur).trans h2r_N
    have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2nd_u : secondMoment (fun a b : U_plus => coupling β a.1 b.1) φ_U ≤
        C_S2 * ((u : ℝ) / (r : ℝ)) ^ 6 * criticalA u := by
      refine (hsecond_Uplus S_sub hS_B).2.trans ?_
      refine (hshell_pair z_e u S_sub B_w w_i hu1 h2u_N (by dsimp [B_w]; positivity) hS_u
        fun x _ => ⟨hw_nn x, ?_⟩).trans_eq ?_
      · refine (hw_dens x).trans_eq ?_
        dsimp [B_w]; field_simp [hu_pos.ne', hr_pos.ne']
      · dsimp [C_S2, B_w]; ring
    have h2nd_nn : 0 ≤ secondMoment (fun a b : U_plus => coupling β a.1 b.1) φ_U :=
      div_nonneg (Finset.sum_nonneg fun ξ _ => mul_nonneg (weight_pos _ _ ξ).le (sq_nonneg _))
        (partitionFn_pos _ _).le
    have hν4_le : ν_exp Φ_4 ≤
        (C_Y4 * ((u : ℝ) / (r : ℝ)) ^ 6 * criticalA u) ^ 2 := by
      rw [hUp_4_eq] at htr
      have h1 : ν_exp Φ_4 ≤
          Real.exp C_sep * (48 * Real.exp (1 / 2 : ℝ) *
            (C_S2 * ((u : ℝ) / (r : ℝ)) ^ 6 * criticalA u) ^ 2) :=
        htr.trans (mul_le_mul_of_nonneg_left
          (h4th.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ h2nd_nn h2nd_u 2) (by positivity)))
          (Real.exp_pos _).le)
      refine h1.trans_eq ?_
      dsimp [C_Y4]
      have hsq_c : √(Real.exp C_sep * (48 * Real.exp (1 / 2 : ℝ))) ^ 2 =
          Real.exp C_sep * (48 * Real.exp (1 / 2 : ℝ)) := Real.sq_sqrt (by positivity)
      calc Real.exp C_sep * (48 * Real.exp (1 / 2 : ℝ) *
              (C_S2 * ((u : ℝ) / (r : ℝ)) ^ 6 * criticalA u) ^ 2)
          = (√(Real.exp C_sep * (48 * Real.exp (1 / 2 : ℝ))) ^ 2) *
              (C_S2 * ((u : ℝ) / (r : ℝ)) ^ 6 * criticalA u) ^ 2 := by rw [hsq_c]; ring
        _ = (√(Real.exp C_sep * (48 * Real.exp (1 / 2 : ℝ))) * C_S2 *
              ((u : ℝ) / (r : ℝ)) ^ 6 * criticalA u) ^ 2 := by ring
    have hAu_nn : 0 ≤ criticalA u := (h.critical.criticalA_pos u).le
    have hrhs_nn : 0 ≤ C_Y4 * ((u : ℝ) / (r : ℝ)) ^ 6 * criticalA u := by
      dsimp [C_Y4]; positivity
    calc √(ν_exp Φ_4)
        ≤ √((C_Y4 * ((u : ℝ) / (r : ℝ)) ^ 6 * criticalA u) ^ 2) := Real.sqrt_le_sqrt hν4_le
      _ = C_Y4 * ((u : ℝ) / (r : ℝ)) ^ 6 * criticalA u := Real.sqrt_sq hrhs_nn
      _ ≤ C_bc * ((u : ℝ) / (r : ℝ)) ^ 6 * criticalA u :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
              (by positivity))
            hAu_nn
  · -- Fact (c): `|ν(Z * Z')| ≤ C_bc * √(A_v / A_u) * √(ν(Z^2)) * √(ν(Z'^2))`
    intro z_e u v Z Z' hze hu1 huv hvr hZ_odd hZ_dep hZ'_dep
    have hAu_pos : 0 < criticalA u := h.critical.criticalA_pos u
    have hAv_pos : 0 < criticalA v := h.critical.criticalA_pos v
    by_cases hv_small : (v : ℝ) ≤ K_loc * (u : ℝ)
    · -- Case 1: Cauchy–Schwarz
      have hcs : |ν_exp (fun σ => Z σ * Z' σ)| ≤
          √(ν_exp (fun σ => Z σ ^ 2)) * √(ν_exp (fun σ => Z' σ ^ 2)) :=
        abs_gibbsMean_mul_le_sqrt _ _ _ _
      have hrat_A := (hA_ratio u v hu1 huv).2
      have hge1 : (1 : ℝ) ≤ (v : ℝ) / (u : ℝ) :=
        (one_le_div (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr huv)
      have hdiv_le : (v : ℝ) / (u : ℝ) ≤ K_loc :=
        (div_le_iff₀ (Nat.cast_pos.mpr (by omega))).mpr hv_small
      have hAu_Av : criticalA u / criticalA v ≤ C_c1 ^ 2 := by
        dsimp [C_c1]
        rw [Real.sq_sqrt (by positivity)]
        exact hrat_A.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hdiv_le (by linarith)) hC_A.le)
      have h1_le : 1 ≤ C_c1 * √(criticalA v / criticalA u) := by
        have hsq : 1 ≤ (C_c1 * √(criticalA v / criticalA u)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (div_nonneg hAv_pos.le hAu_pos.le)]
          rw [mul_div_assoc', le_div_iff₀ hAu_pos, one_mul]
          exact (div_le_iff₀ hAv_pos).mp hAu_Av
        have hnn : 0 ≤ C_c1 * √(criticalA v / criticalA u) := by dsimp [C_c1]; positivity
        exact (Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt hsq)).trans_eq (Real.sqrt_sq hnn)
      calc |ν_exp (fun σ => Z σ * Z' σ)|
          ≤ 1 * (√(ν_exp (fun σ => Z σ ^ 2)) * √(ν_exp (fun σ => Z' σ ^ 2))) := by
            rw [one_mul]; exact hcs
        _ ≤ (C_c1 * √(criticalA v / criticalA u)) *
              (√(ν_exp (fun σ => Z σ ^ 2)) * √(ν_exp (fun σ => Z' σ ^ 2))) :=
            mul_le_mul_of_nonneg_right h1_le (by positivity)
        _ ≤ (C_bc * √(criticalA v / criticalA u)) *
              (√(ν_exp (fun σ => Z σ ^ 2)) * √(ν_exp (fun σ => Z' σ ^ 2))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
                (Real.sqrt_nonneg _)
)
              (by positivity)
        _ = _ := by ring
    · -- Case 2: `(v : ℝ) > K_loc * (u : ℝ)` — apply `exists_cstar` Part (iv) on `U_plus`!
      push Not at hv_small
      let W_v := closedCube z_e v
      let B_u := closedCube z_e u
      have hBu_Wv : B_u ⊆ W_v := AppA1Local261GProof.closedCube_mono z_e huv
      have hWv1_U : closedCube z_e (v + 1) ⊆ U := by
        refine closedCube_subset_of_supDist ?_
        have := (mem_closedCube_iff_supDist c z_e (5 * K₀ * r + 1)).mp hze
        nlinarith
      have hWv_U : W_v ⊆ U :=
        (AppA1Local261GProof.closedCube_mono z_e (Nat.le_succ v)).trans hWv1_U
      have hnb_Wv_U : ∀ x ∈ W_v, neighbours x ⊆ U := fun x hx =>
        (closedCube_neighbours_subset z_e v hx).trans hWv1_U
      have hbf0_Wv : ∀ x ∈ W_v, boundaryField β U (fun y => spin (τ_ext y)) x = 0 := by
        intro x hx; unfold boundaryField
        rw [Finset.sdiff_eq_empty_iff_subset.mpr (hnb_Wv_U x hx), Finset.sum_empty, mul_zero]
      have hZ_Wv : ∀ τ₁ τ₂ : Site → Bool, (∀ x ∈ W_v, τ₁ x = τ₂ x) → Z τ₁ = Z τ₂ :=
        fun τ₁ τ₂ hEq => hZ_dep τ₁ τ₂ fun x hx => hEq x (hBu_Wv hx)
      have htower_ν := boxExpect_cond_subcube β (boundaryField β U (fun y => spin (τ_ext y)))
        hWv_U hnb_Wv_U hbf0_Wv Z Z' hZ_Wv hZ'_dep
      -- Pointwise bound on `condZ τ := boxExpect β W_v (boundaryField β W_v (spin ∘ τ)) Z`:
      have hWv_Up : W_v ⊆ U_plus := hWv_U.trans hU_Uplus
      have hnb_Wv_Up : ∀ x ∈ W_v, neighbours x ⊆ U_plus := fun x hx =>
        (hnb_Wv_U x hx).trans hU_Uplus
      -- `boxExpect β U_plus 0 Z = 0` by oddness of `Z`!
      have hZ_mean0 : boxExpect β U_plus 0 Z = 0 := by
        unfold boxExpect
        refine gibbsMean_zero_field_odd _ _ fun ξ => ?_
        have hBu_Up : B_u ⊆ U_plus := hBu_Wv.trans hWv_Up
        have hEq : Z (extend U_plus (fun q => !ξ q)) = Z (fun x => !(extend U_plus ξ x)) :=
          hZ_dep _ _ fun x hx => by simp [extend, hBu_Up hx]
        rw [hEq, hZ_odd]
      -- `logOdds` bound on `(U_plus, B_u, outerBoundary W_v)` at `L = v + 1`:
      let ε_cr : ℝ := C_loc * √(criticalA (v + 1) / criticalA u)
      have hAv1_le : criticalA (v + 1) ≤ c_A⁻¹ * criticalA v := by
        have h1 := (hA_ratio v (v + 1) (hu1.trans huv) (Nat.le_succ v)).1
        have hge1 : (1 : ℝ) ≤ ((v + 1 : ℕ) : ℝ) / (v : ℝ) :=
          (one_le_div (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr (Nat.le_succ v))
        have h2 : c_A ≤ criticalA v / criticalA (v + 1) :=
          (le_mul_of_one_le_right hc_A.le (Real.one_le_rpow hge1 (by linarith))).trans h1
        have hAv1_pos : 0 < criticalA (v + 1) := h.critical.criticalA_pos (v + 1)
        have hm := mul_le_mul_of_nonneg_left ((le_div_iff₀ hAv1_pos).mp h2) (inv_nonneg.mpr hc_A.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hc_A.ne', one_mul] at hm
      have hAv1_le_Au : criticalA (v + 1) / criticalA u ≤ c_A⁻¹ := by
        have h1 := (hA_ratio u (v + 1) hu1 (huv.trans (Nat.le_succ v))).1
        have hge1 : (1 : ℝ) ≤ ((v + 1 : ℕ) : ℝ) / (u : ℝ) :=
          (one_le_div (Nat.cast_pos.mpr (by omega))).mpr
            (Nat.cast_le.mpr (huv.trans (Nat.le_succ v)))
        have h2 : c_A ≤ criticalA u / criticalA (v + 1) :=
          (le_mul_of_one_le_right hc_A.le (Real.one_le_rpow hge1 (by linarith))).trans h1
        have hAv1_pos : 0 < criticalA (v + 1) := h.critical.criticalA_pos (v + 1)
        rw [div_le_iff₀ hAu_pos]
        have hm := mul_le_mul_of_nonneg_left ((le_div_iff₀ hAv1_pos).mp h2) (inv_nonneg.mpr hc_A.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hc_A.ne', one_mul] at hm
      have hε_le_M : ε_cr ≤ M_cr := by
        have hM_eq : M_cr = C_loc * √(c_A⁻¹) := by
          dsimp [M_cr]; rw [div_eq_mul_inv, Real.sqrt_inv]
        rw [hM_eq]
        dsimp [ε_cr]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hAv1_le_Au) hC_loc.le
      have hε_le_Av : ε_cr ≤ M_cr * √(criticalA v / criticalA u) := by
        dsimp [ε_cr, M_cr]
        have hdiv : criticalA (v + 1) / criticalA u ≤ c_A⁻¹ * (criticalA v / criticalA u) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hAv1_le hAu_pos.le
        calc C_loc * √(criticalA (v + 1) / criticalA u)
            ≤ C_loc * √(c_A⁻¹ * (criticalA v / criticalA u)) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv) hC_loc.le
          _ = (C_loc / √c_A) * √(criticalA v / criticalA u) := by
              rw [Real.sqrt_mul (inv_nonneg.mpr hc_A.le), Real.sqrt_inv]; ring
      have hlo_Wv : ∀ η : Site → Bool,
          |logOdds (boxLaw β U_plus 0 : Measure _) B_u (outerBoundary W_v) η| ≤ ε_cr := by
        intro η
        have hD_sub : outerBoundary W_v ⊆ U_plus := fun y hy =>
          hU_Uplus (hWv1_U ((mem_closedCube_iff_supDist z_e y (v + 1)).mpr
            (outerBoundary_closedCube_dist z_e v hy).le))
        have hdisj : Disjoint B_u (outerBoundary W_v) := Finset.disjoint_left.mpr fun y hyB hyD =>
          (Finset.mem_sdiff.mp hyD).2 (hBu_Wv hyB)
        have hCu_le : C_loc * (u : ℝ) ≤ ((v + 1 : ℕ) : ℝ) := by
          have : C_loc * (u : ℝ) ≤ K_loc * (u : ℝ) :=
            mul_le_mul_of_nonneg_right
              ((le_max_right 1 C_loc).trans (by linarith [le_max_left (1 : ℝ) C_loc]))
              (Nat.cast_nonneg u)
          push_cast; linarith
        have hv1_N : ((v + 1 : ℕ) : ℝ) ≤ cstar_loc * (N : ℝ) := by
          have h1 : ((v + 1 : ℕ) : ℝ) ≤ ((12 * K₀ * r : ℕ) : ℝ) := Nat.cast_le.mpr (by nlinarith)
          exact h1.trans (h12Kr_N.trans (mul_le_mul_of_nonneg_right
            ((min_le_right _ _).trans (min_le_right _ _)) (Nat.cast_nonneg N)))
        exact (hloc.2.2.2 (coupling β) hCoupling0β U_plus B_u (outerBoundary W_v) 0 η
          (hBu_Wv.trans hWv_Up) hD_sub hdisj).1 z_e u (v + 1) hu1 hCu_le hv1_N
          (Finset.Subset.refl B_u) (fun d hd => (outerBoundary_closedCube_dist z_e v hd).ge)
      have hcondZ_le : ∀ τ : Site → Bool,
          |boxExpect β W_v (boundaryField β W_v (fun y => spin (τ y))) Z| ≤
            C_c2 * √(criticalA v / criticalA u) * √(ν_exp (fun σ => Z σ ^ 2)) := by
        intro τ
        have h1 := (logOdds_cond_transfer β hBu_Wv hWv_Up hnb_Wv_Up).2
          (by dsimp [ε_cr]; positivity) hε_le_M hlo_Wv Z τ hZ_dep hZ_mean0
        have hBu_Bint : B_u ⊆ B_int := by
          refine closedCube_subset_of_supDist ?_
          have := (mem_closedCube_iff_supDist c z_e (5 * K₀ * r + 1)).mp hze
          nlinarith
        have hZ_abs_tr := (htransfer_Bint (fun σ => |Z σ|) τ_ext (fun _ => abs_nonneg _)
          (fun τ₁ τ₂ hEq => congrArg abs (hZ_dep τ₁ τ₂ fun x hx => hEq x (hBu_Bint hx)))).1
        have hUp_le_ν : boxExpect β U_plus 0 (fun σ => |Z σ|) ≤
            Real.exp C_sep * ν_exp (fun σ => |Z σ|) := by
          have hm := mul_le_mul_of_nonneg_left hZ_abs_tr (Real.exp_pos C_sep).le
          rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hm
        have hν_abs_Z : ν_exp (fun σ => |Z σ|) ≤ √(ν_exp (fun σ => Z σ ^ 2)) :=
          gibbsMean_abs_le_sqrt_sq _ _ _
        calc |boxExpect β W_v (boundaryField β W_v (fun y => spin (τ y))) Z|
            ≤ Real.exp M_cr * (M_cr * √(criticalA v / criticalA u)) *
                (Real.exp C_sep * √(ν_exp (fun σ => Z σ ^ 2))) := by
              refine h1.trans ?_
              exact mul_le_mul
                (mul_le_mul_of_nonneg_left hε_le_Av (Real.exp_pos _).le)
                (hUp_le_ν.trans (mul_le_mul_of_nonneg_left hν_abs_Z (Real.exp_pos _).le))
                (div_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (weight_pos _ _ _).le (abs_nonneg _))
                  (partitionFn_pos _ _).le)
                (by dsimp [M_cr]; positivity)
          _ = C_c2 * √(criticalA v / criticalA u) * √(ν_exp (fun σ => Z σ ^ 2)) := by
              dsimp [C_c2]; rw [Real.exp_add]; ring
      -- Take expectation against `Z'` under `ν_exp`:
      rw [show ν_exp (fun σ => Z σ * Z' σ) =
          ν_exp (fun τ => boxExpect β W_v (boundaryField β W_v (fun y => spin (τ y))) Z * Z' τ)
          from htower_ν]
      have habs_le :
          |ν_exp (fun τ => boxExpect β W_v (boundaryField β W_v (fun y => spin (τ y))) Z * Z' τ)| ≤
          (C_c2 * √(criticalA v / criticalA u) * √(ν_exp (fun σ => Z σ ^ 2))) *
            ν_exp (fun τ => |Z' τ|) := by
        set c_Z := C_c2 * √(criticalA v / criticalA u) * √(ν_exp (fun σ => Z σ ^ 2))
        dsimp [ν_exp]; unfold boxExpect gibbsMean
        have hZ_part := partitionFn_pos (fun a b : U => coupling β a.1 b.1)
          (fun x : U => boundaryField β U (fun y => spin (τ_ext y)) x.1)
        rw [abs_div, abs_of_pos hZ_part, mul_div_assoc']
        refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hZ_part.le
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ξ _ => ?_
        rw [abs_mul, abs_of_pos (weight_pos _ _ ξ), abs_mul]
        calc weight _ _ ξ *
              (|boxExpect β W_v (boundaryField β W_v (fun y => spin (extend U ξ y))) Z| *
                |Z' (extend U ξ)|)
            ≤ weight _ _ ξ * (c_Z * |Z' (extend U ξ)|) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (hcondZ_le (extend U ξ)) (abs_nonneg _))
                (weight_pos _ _ ξ).le
          _ = c_Z * (weight _ _ ξ * |Z' (extend U ξ)|) := by ring
      have hν_abs_Z' : ν_exp (fun τ => |Z' τ|) ≤ √(ν_exp (fun τ => Z' τ ^ 2)) :=
        gibbsMean_abs_le_sqrt_sq _ _ _
      calc |ν_exp (fun τ => boxExpect β W_v (boundaryField β W_v (fun y => spin (τ y))) Z * Z' τ)|
          ≤ (C_c2 * √(criticalA v / criticalA u) * √(ν_exp (fun σ => Z σ ^ 2))) *
              √(ν_exp (fun τ => Z' τ ^ 2)) :=
            habs_le.trans (mul_le_mul_of_nonneg_left hν_abs_Z' (by dsimp [C_c2]; positivity))
        _ ≤ C_bc * √(criticalA v / criticalA u) *
              √(ν_exp (fun σ => Z σ ^ 2)) * √(ν_exp (fun τ => Z' τ ^ 2)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
                  (Real.sqrt_nonneg _))
                (Real.sqrt_nonneg _))
              (Real.sqrt_nonneg _)

set_option maxHeartbeats 3200000 in
/-- **Lemma A.11 Smooth-Function Claim (version 3 TeX lines 803–821):**
Combining `lem_A_11_fact_a`, `lem_A_11_fact_b_c`, `c2_first_and_second_diff_le`, and
`AppA2BlockChiCore.lem_A_11_dyadic_telescope` (`E + ε < 3`, `p_+ < 3`), for any smooth `F` with
`|F x| + √A_r |F' x| + A_r |F'' x| ≤ M_f * exp(2 |x| / √A_r)`,
`|ν((B_e - b_e) F(S_i))| ≤ C_claim * M_f * bondNorm r`. -/
lemma lem_A_11_smooth_claim {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    {K₀ : ℕ} (hK₀ : 4 ≤ K₀) {C_p : ℝ} (hCp : 0 < C_p) :
    ∃ c₀_own C_claim : ℝ, 0 < c₀_own ∧ 1 ≤ C_claim ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        let N := firstExcessScale β δ
        let b_fn (e : Site × Fin 3) : ℝ := couplingMean (coupling β) (edgeSpin e)
        (∀ e : Site × Fin 3, |b_fn e| ≤ 1) ∧
        ∀ (c : Site) (r : ℕ) (w_i : Site → ℝ) (τ_ext : Site → Bool) (e : Site × Fin 3),
          1 ≤ r → ((12 * K₀ * r : ℕ) : ℝ) ≤ c₀_own * (N : ℝ) →
          e.1 ∈ closedCube c (5 * K₀ * r + 1) →
          (∀ x, 0 ≤ w_i x) →
          (∀ x, x ∉ closedCube c r → w_i x = 0) →
          (∀ x, w_i x ≤ C_p / (r : ℝ) ^ 3) →
          let U := closedCube c (6 * K₀ * r)
          let ν_exp : ((Site → Bool) → ℝ) → ℝ :=
            boxExpect β U (boundaryField β U (fun y => spin (τ_ext y)))
          let S_i : (Site → Bool) → ℝ := fun σ => ∑ x ∈ closedCube c r, w_i x * spin (σ x)
          ν_exp (fun σ => Real.exp (8 * |S_i σ| / √(criticalA r))) ≤ C_claim ∧
          ∀ (F F' F'' : ℝ → ℝ) (M_f : ℝ),
            0 ≤ M_f →
            (∀ x, HasDerivAt F (F' x) x) →
            (∀ x, HasDerivAt F' (F'' x) x) →
            (∀ x, |F x| + √(criticalA r) * |F' x| + criticalA r * |F'' x| ≤
              M_f * Real.exp (2 * |x| / √(criticalA r))) →
            |ν_exp (fun σ => (edgeSpin e σ - b_fn e) * F (S_i σ))| ≤
              C_claim * M_f * bondNorm (r : ℝ) := by
  obtain ⟨c₀_a, C_a, hc₀_a, hC_a, hev_a⟩ := lem_A_11_fact_a h
  obtain ⟨c₀_bc, C_bc, hc₀_bc, hC_bc, hev_bc⟩ := lem_A_11_fact_b_c h hK₀ hCp
  let ε_E : ℝ := (3 - E) / 2
  have hε_E_pos : 0 < ε_E := by dsimp [ε_E]; linarith [h.critical.energy_lt]
  let E_exp : ℝ := E + ε_E
  have hE_lt3 : E_exp < 3 := by dsimp [E_exp, ε_E]; linarith [h.critical.energy_lt]
  have hE_pos : 0 < E_exp := by dsimp [E_exp]; linarith [h.critical.energy_gt, hε_E_pos]
  let pMinus : ℝ := (1 + 2 * Δ) / 2
  let pPlus : ℝ := (2 * Δ + 3 / 2) / 2
  have hpM1 : 1 < pMinus := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpM2 : pMinus < 2 * Δ := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpP1 : 2 * Δ < pPlus := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  have hpP2 : pPlus < 3 / 2 := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  have hp_lt3 : pPlus < 3 := by linarith
  obtain ⟨c_A, C_A, hc_A, hC_A, _, hA_ratio⟩ :=
    h.critical.critical_pair_bounds pMinus pPlus hpM1 hpM2 hpP1 hpP2
  obtain ⟨c_d, _, hc_d, _, hd_ratio⟩ := h.critical.bondNorm_ratio ε_E hε_E_pos
  have hd1_pos : 0 < bondNorm 1 := h.critical.bondNorm_pos 1 le_rfl
  let K_d : ℝ := c_d⁻¹ * (2 : ℝ) ^ E_exp
  have hKd_pos : 0 < K_d := by dsimp [K_d]; positivity
  let C_beta : ℝ := max (C_a * K_d) (2 / bondNorm 1)
  have hC_beta_pos : 0 < C_beta :=
    lt_of_lt_of_le (mul_pos (lt_of_lt_of_le zero_lt_one hC_a) hKd_pos) (le_max_left _ _)
  let K_A : ℝ := C_A * (2 : ℝ) ^ pPlus
  let C₀_tel : ℝ := max (max K_d K_A)
    (max (C_a * K_d * C_bc) (8 * C_beta * C_bc ^ 3 * (1 + √K_A)))
  have hC₀_tel_pos : 0 < C₀_tel :=
    lt_of_lt_of_le hKd_pos ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨C_tot, hC_tot, htel⟩ :=
    AppA2BlockChiCore.lem_A_11_dyadic_telescope hE_lt3 hp_lt3 hC₀_tel_pos
  let C_claim : ℝ := max 1 (max C_bc C_tot)
  let c₀_own : ℝ := min c₀_a c₀_bc
  refine ⟨c₀_own, C_claim, lt_min hc₀_a hc₀_bc, le_max_left _ _, ?_⟩
  filter_upwards [hev_a, hev_bc] with β ha hbc
  intro N b_fn
  obtain ⟨hb_le1, hfact_a⟩ := ha
  refine ⟨hb_le1, ?_⟩
  intro c r w_i τ_ext e hr1 h12Kr_N he_in hw_nn hw_supp hw_dens U ν_exp S_i
  have h12Kr_bc : ((12 * K₀ * r : ℕ) : ℝ) ≤ c₀_bc * (N : ℝ) :=
    h12Kr_N.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg N))
  obtain ⟨hfact_b1, hfact_b2, hfact_c⟩ := hbc c r w_i τ_ext hr1 h12Kr_bc hw_nn hw_supp hw_dens
  refine ⟨(hfact_b1 (closedCube c r) (Finset.Subset.refl _)).trans
    ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro F F' F'' M_f hMf hd1 hd2 hFbnd
  set A := criticalA r
  set d := bondNorm (r : ℝ)
  have hA_pos : 0 < A := h.critical.criticalA_pos r
  have hsqrtA_pos : 0 < √A := Real.sqrt_pos.mpr hA_pos
  have hd_pos : 0 < d := h.critical.bondNorm_pos (r : ℝ) (by exact_mod_cast hr1)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hF0, hF1, hF1_diff, hF2_rem⟩ := c2_first_and_second_diff_le hA_pos hMf hd1 hd2 hFbnd
  -- Helper: `ν_exp (exp (c_e * |R_fn m| / √A)) ≤ C_bc` for `0 ≤ c_e ≤ 8`:
  have hexp_le_Cbc : ∀ (S_sub : Finset Site) (c_e : ℝ),
      S_sub ⊆ closedCube c r → 0 ≤ c_e → c_e ≤ 8 →
      ν_exp (fun σ => Real.exp (c_e * |∑ x ∈ S_sub, w_i x * spin (σ x)| / √A)) ≤ C_bc := by
    intro S_sub c_e hS _ hc8
    have hpt : ∀ ξ : U → Bool,
        Real.exp (c_e * |∑ x ∈ S_sub, w_i x * spin (extend U ξ x)| / √A) ≤
        Real.exp (8 * |∑ x ∈ S_sub, w_i x * spin (extend U ξ x)| / √A) := fun ξ =>
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc8 (abs_nonneg _)) hsqrtA_pos.le)
    exact (gibbsMean_mono _ _ hpt).trans (hfact_b1 S_sub hS)
  -- Dyadic radii `u n = 2 ^ (n₁ - n)` for `0 ≤ n ≤ n₁`, where `n₁ = Nat.log 2 r`:
  let n₁ : ℕ := Nat.log 2 r
  let u (n : ℕ) : ℕ := 2 ^ (n₁ - n)
  let s (n : ℕ) : ℝ := (2 : ℝ) ^ (- (n : ℤ))
  have hu0_le_r : u 0 ≤ r := by
    dsimp [u, n₁]; simpa using Nat.pow_log_le_self 2 (by omega : r ≠ 0)
  have hr_lt_2u0 : r < 2 * u 0 := by
    dsimp [u, n₁]
    have hlt := Nat.lt_pow_succ_log_self one_lt_two r
    rwa [Nat.pow_succ, mul_comm] at hlt
  have hu_ge1 : ∀ n, 1 ≤ u n := fun n => Nat.one_le_pow _ 2 two_pos
  have hu_le_u0 : ∀ n, u n ≤ u 0 := fun n => by
    dsimp [u]; exact Nat.pow_le_pow_right two_pos (Nat.sub_le n₁ n)
  have hu_le_r : ∀ n, u n ≤ r := fun n => (hu_le_u0 n).trans hu0_le_r
  have hu_eq_u0_s : ∀ n ≤ n₁, (u n : ℝ) = (u 0 : ℝ) * s n := by
    intro n hn
    dsimp [u, s]
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv]
    have hpow : (2 : ℕ) ^ n₁ = 2 ^ (n₁ - n) * 2 ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hn]
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    exact (eq_div_iff h2n_pos.ne').mpr (by exact_mod_cast hpow.symm)
  have hu_div_r_le_s : ∀ n ≤ n₁, (u n : ℝ) / (r : ℝ) ≤ s n := by
    intro n hn
    rw [hu_eq_u0_s n hn, mul_div_right_comm]
    have h1 : (u 0 : ℝ) / (r : ℝ) ≤ 1 := (div_le_one hr_pos).mpr (Nat.cast_le.mpr hu0_le_r)
    have hs_nn : 0 ≤ s n := by dsimp [s]; positivity
    calc ((u 0 : ℝ) / (r : ℝ)) * s n ≤ 1 * s n := mul_le_mul_of_nonneg_right h1 hs_nn
      _ = s n := one_mul _
  have hr_div_u_le : ∀ n ≤ n₁, (r : ℝ) / (u n : ℝ) ≤ 2 * (s n)⁻¹ := by
    intro n hn
    have hun_pos : (0 : ℝ) < (u n : ℝ) := Nat.cast_pos.mpr (hu_ge1 n)
    have hu0_pos : (0 : ℝ) < (u 0 : ℝ) := Nat.cast_pos.mpr (hu_ge1 0)
    have hs_pos : 0 < s n := by dsimp [s]; positivity
    rw [hu_eq_u0_s n hn, div_mul_eq_div_div, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hs_pos.le)
    rw [div_le_iff₀ hu0_pos]
    exact_mod_cast hr_lt_2u0.le
  -- `d_s n` and `A_s n` for `AppA2BlockChiCore.lem_A_11_dyadic_telescope`:
  let d_s (n : ℕ) : ℝ := if n ≤ n₁ then bondNorm (u n : ℝ) else 0
  let A_s (n : ℕ) : ℝ := if n ≤ n₁ then criticalA (u n) else 0
  have hd_s_bnd : ∀ n : ℕ, 0 ≤ d_s n ∧ d_s n ≤ C₀_tel * (s n) ^ (-E_exp) * d := by
    intro n; dsimp [d_s]
    split_ifs with hn
    · have hdu_pos : 0 < bondNorm (u n : ℝ) :=
        h.critical.bondNorm_pos (u n : ℝ) (by exact_mod_cast hu_ge1 n)
      refine ⟨hdu_pos.le, ?_⟩
      have hrat := (hd_ratio (u n : ℝ) (r : ℝ) (by exact_mod_cast hu_ge1 n)
        (Nat.cast_le.mpr (hu_le_r n))).1
      change c_d * ((r : ℝ) / (u n : ℝ)) ^ (-E - ε_E) ≤ d / bondNorm (u n : ℝ) at hrat
      have hneg_eq : -E - ε_E = -E_exp := by dsimp [E_exp]; ring
      rw [hneg_eq] at hrat
      have h1 : (2 * (s n)⁻¹) ^ (-E_exp) ≤ ((r : ℝ) / (u n : ℝ)) ^ (-E_exp) := by
        have hneg : -E_exp ≤ 0 := by linarith
        exact Real.rpow_le_rpow_of_nonpos
          (div_pos hr_pos (Nat.cast_pos.mpr (hu_ge1 n))) (hr_div_u_le n hn) hneg
      have h2 : c_d * (2 * (s n)⁻¹) ^ (-E_exp) ≤ d / bondNorm (u n : ℝ) :=
        (mul_le_mul_of_nonneg_left h1 hc_d.le).trans hrat
      have hs_pos : 0 < s n := by dsimp [s]; positivity
      have hpow_eq : (2 * (s n)⁻¹) ^ (-E_exp) = (2 : ℝ) ^ (-E_exp) * (s n) ^ E_exp := by
        rw [Real.mul_rpow zero_le_two (inv_nonneg.mpr hs_pos.le),
          Real.inv_rpow hs_pos.le, ← Real.rpow_neg hs_pos.le, neg_neg]
      rw [hpow_eq, ← mul_assoc c_d] at h2
      have h3 : bondNorm (u n : ℝ) ≤ K_d * (s n) ^ (-E_exp) * d := by
        have hm := (le_div_iff₀ hdu_pos).mp h2
        have hpos_c : 0 < c_d * (2 : ℝ) ^ (-E_exp) * (s n) ^ E_exp := by positivity
        have hdiv := (le_div_iff₀' hpos_c).mpr hm
        refine hdiv.trans_eq ?_
        dsimp [K_d]
        rw [Real.rpow_neg zero_le_two, Real.rpow_neg hs_pos.le]
        field_simp [hc_d.ne', (Real.rpow_pos_of_pos two_pos E_exp).ne',
          (Real.rpow_pos_of_pos hs_pos E_exp).ne']
      exact h3.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_left _ _))
          (Real.rpow_nonneg hs_pos.le _))
        hd_pos.le)
    · exact ⟨le_rfl, by positivity⟩
  have hA_s_bnd : ∀ n : ℕ, 0 ≤ A_s n ∧ A_s n ≤ C₀_tel * (s n) ^ (-pPlus) * A := by
    intro n; dsimp [A_s]
    split_ifs with hn
    · refine ⟨(h.critical.criticalA_pos (u n)).le, ?_⟩
      have hrat := (div_le_iff₀ hA_pos).mp (hA_ratio (u n) r (hu_ge1 n) (hu_le_r n)).2
      have hs_pos : 0 < s n := by dsimp [s]; positivity
      have hpow : ((r : ℝ) / (u n : ℝ)) ^ pPlus ≤ (2 : ℝ) ^ pPlus * (s n) ^ (-pPlus) := by
        refine (Real.rpow_le_rpow (by positivity) (hr_div_u_le n hn) (by linarith)).trans_eq ?_
        rw [Real.mul_rpow zero_le_two (inv_nonneg.mpr hs_pos.le),
          Real.inv_rpow hs_pos.le, Real.rpow_neg hs_pos.le]
      calc criticalA (u n)
          ≤ C_A * ((2 : ℝ) ^ pPlus * (s n) ^ (-pPlus)) * A :=
            hrat.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC_A.le) hA_pos.le)
        _ = K_A * (s n) ^ (-pPlus) * A := by dsimp [K_A]; ring
        _ ≤ C₀_tel * (s n) ^ (-pPlus) * A :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                ((le_max_right _ _).trans (le_max_left _ _))
                (Real.rpow_nonneg hs_pos.le _))
              hA_pos.le
    · exact ⟨le_rfl, by positivity⟩
  -- Partial sums `R_fn m` and increments `Y_fn n`:
  let S_R (m : ℕ) : Finset Site :=
    if m ≤ n₁ then (closedCube c r).filter (fun x => u m < supDist x e.1) else closedCube c r
  let R_fn (m : ℕ) (σ : Site → Bool) : ℝ := ∑ x ∈ S_R m, w_i x * spin (σ x)
  let S_Y (n : ℕ) : Finset Site :=
    if n < n₁ then
      (closedCube c r).filter (fun x => u (n + 1) < supDist x e.1 ∧ supDist x e.1 ≤ u n)
    else
      (closedCube c r).filter (fun x => supDist x e.1 ≤ u n₁)
  let Y_fn (n : ℕ) (σ : Site → Bool) : ℝ := ∑ x ∈ S_Y n, w_i x * spin (σ x)
  have hSR_sub : ∀ m, S_R m ⊆ closedCube c r := fun m => by
    dsimp [S_R]; split_ifs <;> [exact Finset.filter_subset _ _; exact Finset.Subset.refl _]
  have hSY_sub_r : ∀ n, S_Y n ⊆ closedCube c r := fun n => by
    dsimp [S_Y]; split_ifs <;> exact Finset.filter_subset _ _
  have hSY_sub_u : ∀ n ≤ n₁, S_Y n ⊆ closedCube e.1 (u n) := fun n hn x hx => by
    dsimp [S_Y] at hx
    split_ifs at hx with hlt
    · exact (mem_closedCube_iff_supDist e.1 x (u n)).mpr (Finset.mem_filter.mp hx).2.2
    · have hEq : n = n₁ := by omega
      rw [hEq]
      exact (mem_closedCube_iff_supDist e.1 x (u n₁)).mpr (Finset.mem_filter.mp hx).2
  have hR_dep : ∀ m ≤ n₁, ∀ τ₁ τ₂ : Site → Bool,
      (∀ y ∈ U \ closedCube e.1 (u m), τ₁ y = τ₂ y) → R_fn m τ₁ = R_fn m τ₂ := by
    intro m hm τ₁ τ₂ hEq
    dsimp [R_fn, S_R]; simp only [hm, ↓reduceIte]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨hxr, hgt⟩ := Finset.mem_filter.mp hx
    have hxU : x ∈ U := AppA1Local261GProof.closedCube_mono c (by nlinarith) hxr
    have hx_not : x ∉ closedCube e.1 (u m) := fun hin =>
      not_le_of_gt hgt ((mem_closedCube_iff_supDist e.1 x (u m)).mp hin)
    rw [hEq x (Finset.mem_sdiff.mpr ⟨hxU, hx_not⟩)]
  have hR_add_Y : ∀ n ≤ n₁, ∀ σ, R_fn (n + 1) σ = R_fn n σ + Y_fn n σ := by
    intro n hn σ
    dsimp [R_fn, Y_fn, S_R, S_Y]
    by_cases hlt : n < n₁
    · have hn1 : n + 1 ≤ n₁ := by omega
      simp only [hn, hn1, hlt, ↓reduceIte]
      have hdisj : Disjoint
          ((closedCube c r).filter fun x => u n < supDist x e.1)
          ((closedCube c r).filter fun x => u (n + 1) < supDist x e.1 ∧ supDist x e.1 ≤ u n) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have hunion :
          ((closedCube c r).filter fun x => u (n + 1) < supDist x e.1) =
          ((closedCube c r).filter fun x => u n < supDist x e.1) ∪
          ((closedCube c r).filter fun x => u (n + 1) < supDist x e.1 ∧ supDist x e.1 ≤ u n) := by
        have hu_ord : u (n + 1) ≤ u n := by
          dsimp [u]; exact Nat.pow_le_pow_right two_pos (by omega)
        ext x; simp only [Finset.mem_union, Finset.mem_filter]
        exact ⟨fun ⟨hxr, h1⟩ => by
            by_cases h2 : u n < supDist x e.1
            · exact Or.inl ⟨hxr, h2⟩
            · exact Or.inr ⟨hxr, h1, not_lt.mp h2⟩,
          fun h => h.elim (fun ⟨hxr, h2⟩ => ⟨hxr, lt_of_le_of_lt hu_ord h2⟩)
            (fun ⟨hxr, h1, _⟩ => ⟨hxr, h1⟩)⟩
      rw [hunion, Finset.sum_union hdisj]
    · have hEq : n = n₁ := by omega
      rw [hEq]
      have hnot : ¬ (n₁ + 1 ≤ n₁) := by omega
      have hnot_lt : ¬ (n₁ < n₁) := by omega
      simp only [le_rfl, hnot, hnot_lt, ↓reduceIte]
      exact (Finset.sum_filter_add_sum_filter_not (closedCube c r)
        (fun x => u n₁ < supDist x e.1) _).symm.trans (by
          congr 2; ext x; simp only [Finset.mem_filter, not_lt])
  have hRn1_eq : R_fn (n₁ + 1) = S_i := by
    funext σ; dsimp [R_fn, S_R, S_i]
    have : ¬ (n₁ + 1 ≤ n₁) := by omega
    simp [this]
  -- Conditioning `edgeSpin e - b_fn e` on `closedCube e.1 (u m)`:
  have hcond_um : ∀ (m : ℕ) (G : (Site → Bool) → ℝ), m ≤ n₁ →
      (∀ τ₁ τ₂, (∀ y ∈ U \ closedCube e.1 (u m), τ₁ y = τ₂ y) → G τ₁ = G τ₂) →
      ν_exp (fun σ => (edgeSpin e σ - b_fn e) * G σ) =
        ν_exp (fun σ => betaCube β (b_fn e) e (u m) σ * G σ) := by
    intro m G hm hG_dep
    let W_m := closedCube e.1 (u m)
    have hum_r : u m ≤ r := hu_le_r m
    have hWm1_U : closedCube e.1 (u m + 1) ⊆ U := by
      refine closedCube_subset_of_supDist ?_
      have := (mem_closedCube_iff_supDist c e.1 (5 * K₀ * r + 1)).mp he_in
      nlinarith
    have hWm_U : W_m ⊆ U :=
      (AppA1Local261GProof.closedCube_mono e.1 (Nat.le_succ _)).trans hWm1_U
    have hnb_Wm : ∀ x ∈ W_m, neighbours x ⊆ U := fun x hx =>
      (closedCube_neighbours_subset e.1 (u m) hx).trans hWm1_U
    have hbf0_Wm : ∀ x ∈ W_m, boundaryField β U (fun y => spin (τ_ext y)) x = 0 := by
      intro x hx; unfold boundaryField
      rw [Finset.sdiff_eq_empty_iff_subset.mpr (hnb_Wm x hx), Finset.sum_empty, mul_zero]
    obtain ⟨he1, he2⟩ := edge_endpoints_mem_closedCube e (hu_ge1 m)
    exact boxExpect_cond_subcube β (boundaryField β U (fun y => spin (τ_ext y)))
      hWm_U hnb_Wm hbf0_Wm (fun σ => edgeSpin e σ - b_fn e) G
      (fun τ₁ τ₂ hEq => by unfold edgeSpin; rw [hEq e.1 he1, hEq _ he2]) hG_dep
  -- `beta_n n` (`betaCube` at `u (n + 1)` for `n < n₁`, `edgeSpin e - b_fn e` at `n = n₁`):
  let beta_n (n : ℕ) (σ : Site → Bool) : ℝ :=
    if n < n₁ then betaCube β (b_fn e) e (u (n + 1)) σ else edgeSpin e σ - b_fn e
  have hbeta_ub : ∀ n ≤ n₁, ∀ σ, |beta_n n σ| ≤ C_beta * bondNorm (u n : ℝ) := by
    intro n hn σ; dsimp [beta_n]
    split_ifs with hlt
    · have hu_N : (u (n + 1) : ℝ) ≤ c₀_a * (N : ℝ) := by
        have h1 : (u (n + 1) : ℝ) ≤ ((12 * K₀ * r : ℕ) : ℝ) :=
          Nat.cast_le.mpr ((hu_le_r (n + 1)).trans (by nlinarith))
        exact h1.trans (h12Kr_N.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg N)))
      have ha1 := hfact_a e (u (n + 1)) (hu_ge1 _) hu_N σ
      have hu_double : u n = 2 * u (n + 1) := by
        dsimp [u]
        have : n₁ - n = (n₁ - (n + 1)) + 1 := by omega
        rw [this, Nat.pow_succ, mul_comm]
      have hrat_d := (hd_ratio (u (n + 1) : ℝ) (u n : ℝ)
        (by exact_mod_cast hu_ge1 _) (Nat.cast_le.mpr (by omega))).1
      have hdiv2 : (u n : ℝ) / (u (n + 1) : ℝ) = 2 := by
        have hpos : (0 : ℝ) < (u (n + 1) : ℝ) := Nat.cast_pos.mpr (hu_ge1 _)
        rw [hu_double]; push_cast; field_simp [hpos.ne']
      rw [hdiv2] at hrat_d
      have hdu1_pos : 0 < bondNorm (u (n + 1) : ℝ) :=
        h.critical.bondNorm_pos (u (n + 1) : ℝ) (by exact_mod_cast hu_ge1 _)
      have hdun_pos : 0 < bondNorm (u n : ℝ) :=
        h.critical.bondNorm_pos (u n : ℝ) (by exact_mod_cast hu_ge1 n)
      have hd_step : bondNorm (u (n + 1) : ℝ) ≤ K_d * bondNorm (u n : ℝ) := by
        have hm := (le_div_iff₀ hdu1_pos).mp hrat_d
        have hcpos : 0 < c_d * (2 : ℝ) ^ (-E - ε_E) := by positivity
        refine ((le_div_iff₀' hcpos).mpr hm).trans_eq ?_
        dsimp [K_d, E_exp]
        rw [show -E - ε_E = -(E + ε_E) by ring, Real.rpow_neg zero_le_two]
        field_simp [hc_d.ne', (Real.rpow_pos_of_pos two_pos (E + ε_E)).ne']
      calc |betaCube β (b_fn e) e (u (n + 1)) σ|
          ≤ C_a * (K_d * bondNorm (u n : ℝ)) :=
            ha1.trans (mul_le_mul_of_nonneg_left hd_step (zero_le_one.trans hC_a))
        _ = (C_a * K_d) * bondNorm (u n : ℝ) := by ring
        _ ≤ C_beta * bondNorm (u n : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hdun_pos.le
    · have hEq : n = n₁ := by omega
      rw [hEq]
      have hun1 : u n₁ = 1 := by dsimp [u]; simp
      rw [hun1, Nat.cast_one]
      have h2 : |edgeSpin e σ - b_fn e| ≤ 2 :=
        (abs_sub _ _).trans (by linarith [AppA1Local261GProof.abs_edgeSpin_eq_one e σ, hb_le1 e])
      calc |edgeSpin e σ - b_fn e|
          ≤ (2 / bondNorm 1) * bondNorm 1 := by rw [div_mul_cancel₀ 2 hd1_pos.ne']; exact h2
        _ ≤ C_beta * bondNorm 1 := mul_le_mul_of_nonneg_right (le_max_right _ _) hd1_pos.le
  -- Decompose `ν_exp ((edgeSpin e - b_fn e) * F(S_i))` into `term₀ + ∑ n ≤ n₁, (term₁ n + term₂ n)`:
  let term₀ : ℝ := ν_exp (fun σ => betaCube β (b_fn e) e (u 0) σ * F (R_fn 0 σ))
  let term₁ (n : ℕ) : ℝ := ν_exp (fun σ => beta_n n σ * Y_fn n σ * F' (R_fn n σ))
  let term₂ (n : ℕ) : ℝ :=
    ν_exp (fun σ => beta_n n σ * (F (R_fn (n + 1) σ) - F (R_fn n σ) - Y_fn n σ * F' (R_fn n σ)))
  have hdecomp :
      ν_exp (fun σ => (edgeSpin e σ - b_fn e) * F (S_i σ)) =
      term₀ + ∑ n ∈ Finset.range (n₁ + 1), (term₁ n + term₂ n) := by
    have htele_prod :
        (fun σ : Site → Bool => (edgeSpin e σ - b_fn e) * F (S_i σ)) =
        (fun σ => (edgeSpin e σ - b_fn e) * F (R_fn 0 σ) +
          ∑ n ∈ Finset.range (n₁ + 1),
            (edgeSpin e σ - b_fn e) * (F (R_fn (n + 1) σ) - F (R_fn n σ))) := by
      funext σ
      rw [← hRn1_eq]
      have haux : ∀ m : ℕ, F (R_fn m σ) = F (R_fn 0 σ) +
          ∑ n ∈ Finset.range m, (F (R_fn (n + 1) σ) - F (R_fn n σ)) := by
        intro m; induction m with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih]; ring
      rw [haux (n₁ + 1), mul_add, Finset.mul_sum]
    have hadd_ν : ∀ f g : (Site → Bool) → ℝ,
        ν_exp (fun σ => f σ + g σ) = ν_exp f + ν_exp g := fun f g => by
      dsimp [ν_exp]; unfold boxExpect gibbsMean
      simp_rw [mul_add, Finset.sum_add_distrib, add_div]
    change ν_exp (fun σ => (edgeSpin e σ - b_fn e) * F (S_i σ)) = _
    rw [htele_prod, hadd_ν]
    congr 1
    · exact hcond_um 0 (fun σ => F (R_fn 0 σ)) (Nat.zero_le _)
        (fun τ₁ τ₂ hEq => congrArg F (hR_dep 0 (Nat.zero_le _) τ₁ τ₂ hEq))
    · dsimp [ν_exp]; unfold boxExpect
      rw [gibbsMean_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn_le : n ≤ n₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hstep_cond :
          boxExpect β U (boundaryField β U (fun y => spin (τ_ext y)))
            (fun σ => (edgeSpin e σ - b_fn e) * (F (R_fn (n + 1) σ) - F (R_fn n σ))) =
          ν_exp (fun σ => beta_n n σ * (F (R_fn (n + 1) σ) - F (R_fn n σ))) := by
        dsimp [beta_n]
        by_cases hlt : n < n₁
        · simp only [hlt, ↓reduceIte]
          have hn1 : n + 1 ≤ n₁ := by omega
          have hu_ord : u (n + 1) ≤ u n := by
            dsimp [u]; exact Nat.pow_le_pow_right two_pos (by omega)
          exact hcond_um (n + 1) (fun σ => F (R_fn (n + 1) σ) - F (R_fn n σ)) hn1
            fun τ₁ τ₂ hEq => by
              have hEq_n : ∀ y ∈ U \ closedCube e.1 (u n), τ₁ y = τ₂ y := fun y hy =>
                hEq y (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1,
                  fun hin => (Finset.mem_sdiff.mp hy).2
                    (AppA1Local261GProof.closedCube_mono e.1 hu_ord hin)⟩)
              rw [hR_dep (n + 1) hn1 τ₁ τ₂ hEq, hR_dep n hn_le τ₁ τ₂ hEq_n]
        · simp only [hlt, ↓reduceIte]; rfl
      change boxExpect β U (boundaryField β U (fun y => spin (τ_ext y)))
          (fun σ => (edgeSpin e σ - b_fn e) * (F (R_fn (n + 1) σ) - F (R_fn n σ))) =
        term₁ n + term₂ n
      rw [hstep_cond, ← hadd_ν]
      congr 1; funext σ; ring
  -- 1. Bound `|term₀| ≤ C₀_tel * M_f * d`:
  have hterm₀_le : |term₀| ≤ C₀_tel * M_f * d := by
    have hu0_N : (u 0 : ℝ) ≤ c₀_a * (N : ℝ) := by
      have h1 : (u 0 : ℝ) ≤ ((12 * K₀ * r : ℕ) : ℝ) :=
        Nat.cast_le.mpr (hu0_le_r.trans (by nlinarith))
      exact h1.trans (h12Kr_N.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg N)))
    have hdu0_le : bondNorm (u 0 : ℝ) ≤ K_d * d := by
      have hrat := (hd_ratio (u 0 : ℝ) (r : ℝ) (by exact_mod_cast hu_ge1 0)
        (Nat.cast_le.mpr hu0_le_r)).1
      change c_d * ((r : ℝ) / (u 0 : ℝ)) ^ (-E - ε_E) ≤ d / bondNorm (u 0 : ℝ) at hrat
      have hr2 : (r : ℝ) / (u 0 : ℝ) ≤ 2 := by
        have h1' := hr_div_u_le 0 (Nat.zero_le _)
        dsimp [s] at h1'; simpa using h1'
      have hpow : (2 : ℝ) ^ (-E - ε_E) ≤ ((r : ℝ) / (u 0 : ℝ)) ^ (-E - ε_E) :=
        Real.rpow_le_rpow_of_nonpos (div_pos hr_pos (Nat.cast_pos.mpr (hu_ge1 0))) hr2
          (by dsimp [ε_E]; linarith [h.critical.energy_gt, h.critical.energy_lt])
      have hdu0_pos : 0 < bondNorm (u 0 : ℝ) :=
        h.critical.bondNorm_pos (u 0 : ℝ) (by exact_mod_cast hu_ge1 0)
      have hm := (le_div_iff₀ hdu0_pos).mp ((mul_le_mul_of_nonneg_left hpow hc_d.le).trans hrat)
      have hcpos : 0 < c_d * (2 : ℝ) ^ (-E - ε_E) := by positivity
      refine ((le_div_iff₀' hcpos).mpr hm).trans_eq ?_
      dsimp [K_d, E_exp]
      rw [show -E - ε_E = -(E + ε_E) by ring, Real.rpow_neg zero_le_two]
      field_simp [hc_d.ne', (Real.rpow_pos_of_pos two_pos (E + ε_E)).ne']
    have hpt0 : ∀ σ : Site → Bool,
        |betaCube β (b_fn e) e (u 0) σ * F (R_fn 0 σ)| ≤
        (C_a * K_d * d * M_f) * Real.exp (2 * |R_fn 0 σ| / √A) := fun σ => by
      rw [abs_mul]
      calc |betaCube β (b_fn e) e (u 0) σ| * |F (R_fn 0 σ)|
          ≤ (C_a * (K_d * d)) * (M_f * Real.exp (2 * |R_fn 0 σ| / √A)) :=
            mul_le_mul
              ((hfact_a e (u 0) (hu_ge1 0) hu0_N σ).trans
                (mul_le_mul_of_nonneg_left hdu0_le (zero_le_one.trans hC_a)))
              (hF0 (R_fn 0 σ)) (abs_nonneg _) (by positivity)
        _ = (C_a * K_d * d * M_f) * Real.exp (2 * |R_fn 0 σ| / √A) := by ring
    have habs_ν : ∀ g : (Site → Bool) → ℝ, |ν_exp g| ≤ ν_exp (fun σ => |g σ|) := fun g => by
      dsimp [ν_exp]; unfold boxExpect gibbsMean
      have hZ := partitionFn_pos (fun a b : U => coupling β a.1 b.1)
        (fun x : U => boundaryField β U (fun y => spin (τ_ext y)) x.1)
      rw [abs_div, abs_of_pos hZ]
      exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun ξ _ => by rw [abs_mul, abs_of_pos (weight_pos _ _ ξ)])) hZ.le
    calc |term₀|
        ≤ ν_exp (fun σ => (C_a * K_d * d * M_f) * Real.exp (2 * |R_fn 0 σ| / √A)) :=
          (habs_ν _).trans (gibbsMean_mono _ _ fun ξ => hpt0 (extend U ξ))
      _ = (C_a * K_d * d * M_f) * ν_exp (fun σ => Real.exp (2 * |R_fn 0 σ| / √A)) :=
          gibbsMean_const_mul _ _ _ _
      _ ≤ (C_a * K_d * d * M_f) * C_bc :=
          mul_le_mul_of_nonneg_left (hexp_le_Cbc (S_R 0) 2 (hSR_sub 0) (by norm_num) (by norm_num))
            (by positivity)
      _ = (C_a * K_d * C_bc) * M_f * d := by ring
      _ ≤ C₀_tel * M_f * d :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              ((le_max_left _ _).trans (le_max_right _ _)) hMf) hd_pos.le
  -- Helper: `ν_exp (Y_fn n ^ 2 * exp (4 * |R_fn m| / √A)) ≤ C_bc ^ 2 * (s n) ^ 6 * criticalA (u n)`
  have hY2_exp4 : ∀ n ≤ n₁, ∀ m,
      ν_exp (fun σ => Y_fn n σ ^ 2 * Real.exp (4 * |R_fn m σ| / √A)) ≤
        C_bc ^ 2 * (s n) ^ 6 * criticalA (u n) := by
    intro n hn m
    have hcs := abs_gibbsMean_mul_le_sqrt
      (fun a b : U => coupling β a.1 b.1)
      (fun x : U => boundaryField β U (fun y => spin (τ_ext y)) x.1)
      (fun ξ => Y_fn n (extend U ξ) ^ 2)
      (fun ξ => Real.exp (4 * |R_fn m (extend U ξ)| / √A))
    have hnn : 0 ≤ ν_exp (fun σ => Y_fn n σ ^ 2 * Real.exp (4 * |R_fn m σ| / √A)) :=
      div_nonneg (Finset.sum_nonneg fun ξ _ =>
        mul_nonneg (weight_pos _ _ ξ).le (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))
        (partitionFn_pos _ _).le
    change |ν_exp (fun σ => Y_fn n σ ^ 2 * Real.exp (4 * |R_fn m σ| / √A))| ≤ _ at hcs
    rw [abs_of_nonneg hnn] at hcs
    have hsq_Y2 : (fun ξ : U → Bool => (Y_fn n (extend U ξ) ^ 2) ^ 2) =
        (fun ξ => Y_fn n (extend U ξ) ^ 4) := funext fun _ => by ring
    have hsq_e4 : (fun ξ : U → Bool => (Real.exp (4 * |R_fn m (extend U ξ)| / √A)) ^ 2) =
        (fun ξ => Real.exp (8 * |R_fn m (extend U ξ)| / √A)) := funext fun ξ => by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hsq_Y2, hsq_e4] at hcs
    have hb2 := (hfact_b2 e.1 (u n) (S_Y n) he_in (hu_ge1 n) (hu_le_r n)
      (hSY_sub_r n) (hSY_sub_u n hn)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (hu_div_r_le_s n hn) 6)
          (zero_le_one.trans hC_bc))
        (h.critical.criticalA_pos (u n)).le)
    have hb1 := Real.sqrt_le_sqrt (hexp_le_Cbc (S_R m) 8 (hSR_sub m) (by norm_num) (by norm_num))
    have hsqrt_le_self : √C_bc ≤ C_bc := by
      rw [Real.sqrt_le_left (zero_le_one.trans hC_bc)]
      calc C_bc = 1 * C_bc := (one_mul _).symm
        _ ≤ C_bc * C_bc := mul_le_mul_of_nonneg_right hC_bc (zero_le_one.trans hC_bc)
        _ = C_bc ^ 2 := (sq _).symm
    calc ν_exp (fun σ => Y_fn n σ ^ 2 * Real.exp (4 * |R_fn m σ| / √A))
        ≤ (C_bc * (s n) ^ 6 * criticalA (u n)) * C_bc :=
          hcs.trans (mul_le_mul hb2 (hb1.trans hsqrt_le_self) (Real.sqrt_nonneg _)
            (mul_nonneg (mul_nonneg (zero_le_one.trans hC_bc)
              (pow_nonneg (by dsimp [s]; positivity) 6))
              (h.critical.criticalA_pos (u n)).le))
      _ = C_bc ^ 2 * (s n) ^ 6 * criticalA (u n) := by ring
  -- 2. Bound `|term₂ n| ≤ C₀_tel * M_f * d_s n * (s n)^6 * (A_s n / A)` for `n ≤ n₁`:
  have hterm₂_le : ∀ n ≤ n₁,
      |term₂ n| ≤ C₀_tel * M_f * d_s n * (s n) ^ 6 * (A_s n / A) := by
    intro n hn
    have hd_sn : d_s n = bondNorm (u n : ℝ) := by dsimp [d_s]; simp [hn]
    have hA_sn : A_s n = criticalA (u n) := by dsimp [A_s]; simp [hn]
    rw [hd_sn, hA_sn]
    have hpt : ∀ σ : Site → Bool,
        |beta_n n σ * (F (R_fn (n + 1) σ) - F (R_fn n σ) - Y_fn n σ * F' (R_fn n σ))| ≤
        (C_beta * bondNorm (u n : ℝ) * (M_f / A)) *
          (Y_fn n σ ^ 2 * Real.exp (2 * |R_fn n σ| / √A) +
           Y_fn n σ ^ 2 * Real.exp (2 * |R_fn (n + 1) σ| / √A)) := by
      intro σ
      rw [abs_mul]
      have hrem := hF2_rem (R_fn n σ) (R_fn (n + 1) σ)
      have hsub_Y : R_fn (n + 1) σ - R_fn n σ = Y_fn n σ := by
        rw [hR_add_Y n hn σ]; ring
      rw [hsub_Y] at hrem
      calc |beta_n n σ| * |F (R_fn (n + 1) σ) - F (R_fn n σ) - Y_fn n σ * F' (R_fn n σ)|
          ≤ (C_beta * bondNorm (u n : ℝ)) *
              ((M_f / A) * (Real.exp (2 * |R_fn n σ| / √A) + Real.exp (2 * |R_fn (n + 1) σ| / √A)) *
                Y_fn n σ ^ 2) :=
            mul_le_mul (hbeta_ub n hn σ) hrem (abs_nonneg _)
              (mul_nonneg hC_beta_pos.le (h.critical.bondNorm_pos (u n : ℝ) (by exact_mod_cast hu_ge1 n)).le)
        _ = _ := by ring
    have hexp2_le_4 : ∀ m σ, Real.exp (2 * |R_fn m σ| / √A) ≤ Real.exp (4 * |R_fn m σ| / √A) :=
      fun m σ => Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)) hsqrtA_pos.le)
    have habs_ν : |term₂ n| ≤ ν_exp (fun σ =>
        |beta_n n σ * (F (R_fn (n + 1) σ) - F (R_fn n σ) - Y_fn n σ * F' (R_fn n σ))|) := by
      dsimp [term₂, ν_exp]; unfold boxExpect gibbsMean
      have hZ := partitionFn_pos (fun a b : U => coupling β a.1 b.1)
        (fun x : U => boundaryField β U (fun y => spin (τ_ext y)) x.1)
      rw [abs_div, abs_of_pos hZ]
      exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun ξ _ => by rw [abs_mul, abs_of_pos (weight_pos _ _ ξ)])) hZ.le
    have hsum_e :
        ν_exp (fun σ => Y_fn n σ ^ 2 * Real.exp (2 * |R_fn n σ| / √A) +
          Y_fn n σ ^ 2 * Real.exp (2 * |R_fn (n + 1) σ| / √A)) ≤
        2 * (C_bc ^ 2 * (s n) ^ 6 * criticalA (u n)) := by
      have hadd : ν_exp (fun σ => Y_fn n σ ^ 2 * Real.exp (2 * |R_fn n σ| / √A) +
          Y_fn n σ ^ 2 * Real.exp (2 * |R_fn (n + 1) σ| / √A)) =
          ν_exp (fun σ => Y_fn n σ ^ 2 * Real.exp (2 * |R_fn n σ| / √A)) +
          ν_exp (fun σ => Y_fn n σ ^ 2 * Real.exp (2 * |R_fn (n + 1) σ| / √A)) := by
        dsimp [ν_exp]; unfold boxExpect gibbsMean; simp_rw [mul_add, Finset.sum_add_distrib, add_div]
      rw [hadd]
      have h1 : ν_exp (fun σ => Y_fn n σ ^ 2 * Real.exp (2 * |R_fn n σ| / √A)) ≤
          C_bc ^ 2 * (s n) ^ 6 * criticalA (u n) :=
        (gibbsMean_mono _ _ fun ξ => mul_le_mul_of_nonneg_left (hexp2_le_4 n _) (sq_nonneg _)).trans
          (hY2_exp4 n hn n)
      have h2 : ν_exp (fun σ => Y_fn n σ ^ 2 * Real.exp (2 * |R_fn (n + 1) σ| / √A)) ≤
          C_bc ^ 2 * (s n) ^ 6 * criticalA (u n) :=
        (gibbsMean_mono _ _ fun ξ => mul_le_mul_of_nonneg_left (hexp2_le_4 (n + 1) _) (sq_nonneg _)).trans
          (hY2_exp4 n hn (n + 1))
      exact (add_le_add h1 h2).trans_eq (two_mul _).symm
    have hdun_nn : 0 ≤ bondNorm (u n : ℝ) :=
      (h.critical.bondNorm_pos (u n : ℝ) (by exact_mod_cast hu_ge1 n)).le
    calc |term₂ n|
        ≤ (C_beta * bondNorm (u n : ℝ) * (M_f / A)) *
            (2 * (C_bc ^ 2 * (s n) ^ 6 * criticalA (u n))) := by
          refine habs_ν.trans ((gibbsMean_mono _ _ fun ξ => hpt (extend U ξ)).trans ?_)
          rw [gibbsMean_const_mul]
          exact mul_le_mul_of_nonneg_left hsum_e (by positivity)
      _ = (2 * C_beta * C_bc ^ 2) * M_f * bondNorm (u n : ℝ) * (s n) ^ 6 *
            (criticalA (u n) / A) := by ring
      _ ≤ C₀_tel * M_f * bondNorm (u n : ℝ) * (s n) ^ 6 * (criticalA (u n) / A) := by
          have hc_le : 2 * C_beta * C_bc ^ 2 ≤ C₀_tel := by
            have hfac : 1 ≤ 4 * C_bc * (1 + √K_A) := by
              have h1 : (1 : ℝ) ≤ 4 * 1 * 1 := by norm_num
              refine h1.trans (mul_le_mul
                (mul_le_mul_of_nonneg_left hC_bc (by norm_num))
                (le_add_of_nonneg_right (Real.sqrt_nonneg K_A))
                zero_le_one (mul_nonneg (by norm_num) (zero_le_one.trans hC_bc)))
            have h1 : 2 * C_beta * C_bc ^ 2 ≤ 8 * C_beta * C_bc ^ 3 * (1 + √K_A) := by
              calc 2 * C_beta * C_bc ^ 2
                  = 1 * (2 * C_beta * C_bc ^ 2) := (one_mul _).symm
                _ ≤ (4 * C_bc * (1 + √K_A)) * (2 * C_beta * C_bc ^ 2) :=
                    mul_le_mul_of_nonneg_right hfac (by positivity)
                _ = 8 * C_beta * C_bc ^ 3 * (1 + √K_A) := by ring
            exact h1.trans ((le_max_right _ _).trans (le_max_right _ _))
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hc_le hMf) hdun_nn)
              (by dsimp [s]; positivity))
            (div_nonneg (h.critical.criticalA_pos _).le hA_pos.le)
  -- 3. Bound `|term₁ n| ≤ C₀_tel * M_f * d_s n * (s n)^3 * (1 + ∑ k < n, (s k)^3 * A_s k / A)`:
  have hterm₁_le : ∀ n ≤ n₁,
      |term₁ n| ≤ C₀_tel * M_f * d_s n * (s n) ^ 3 *
        (1 + ∑ k ∈ Finset.range n, (s k) ^ 3 * A_s k / A) := by
    intro n hn
    have hd_sn : d_s n = bondNorm (u n : ℝ) := by dsimp [d_s]; simp [hn]
    rw [hd_sn]
    let Z_n : (Site → Bool) → ℝ := fun σ => beta_n n σ * Y_fn n σ
    -- Check `Z_n` is odd, supported on `closedCube e.1 (u n)`, and bound `√(ν_exp (Z_n^2))`:
    have hZ_odd : ∀ σ : Site → Bool, Z_n (fun x => !σ x) = -Z_n σ := by
      intro σ; dsimp [Z_n, beta_n, Y_fn]
      have hY_odd : (∑ x ∈ S_Y n, w_i x * spin (!σ x)) = -(∑ x ∈ S_Y n, w_i x * spin (σ x)) := by
        simp_rw [spin_not, mul_neg, Finset.sum_neg_distrib]
      rw [hY_odd]
      split_ifs with hlt
      · rw [(betaCube_basic β (b_fn e) e (hu_ge1 _)).2.1 σ]; ring
      · have he_even : edgeSpin e (fun x => !σ x) = edgeSpin e σ := by
          unfold edgeSpin; simp [spin_not]
        rw [he_even]; ring
    have hZ_dep : ∀ τ₁ τ₂ : Site → Bool,
        (∀ x ∈ closedCube e.1 (u n), τ₁ x = τ₂ x) → Z_n τ₁ = Z_n τ₂ := by
      intro τ₁ τ₂ hEq; dsimp [Z_n, beta_n, Y_fn]
      have hY_eq : (∑ x ∈ S_Y n, w_i x * spin (τ₁ x)) = ∑ x ∈ S_Y n, w_i x * spin (τ₂ x) :=
        Finset.sum_congr rfl fun x hx => by rw [hEq x (hSY_sub_u n hn hx)]
      rw [hY_eq]; congr 1
      split_ifs with hlt
      · refine (betaCube_basic β (b_fn e) e (hu_ge1 _)).1 τ₁ τ₂ fun y hy => hEq y ?_
        have hyd := outerBoundary_closedCube_dist e.1 (u (n + 1)) hy
        have hu_double : u n = 2 * u (n + 1) := by
          dsimp [u]
          have : n₁ - n = (n₁ - (n + 1)) + 1 := by omega
          rw [this, Nat.pow_succ, mul_comm]
        have hge1 := hu_ge1 (n + 1)
        exact (mem_closedCube_iff_supDist e.1 y (u n)).mpr (by omega)
      · obtain ⟨he1, he2⟩ := edge_endpoints_mem_closedCube e (hu_ge1 n)
        unfold edgeSpin; rw [hEq e.1 he1, hEq _ he2]
    have hZ_L2 : √(ν_exp (fun σ => Z_n σ ^ 2)) ≤
        C_beta * √C_bc * bondNorm (u n : ℝ) * (s n) ^ 3 * √(criticalA (u n)) := by
      have hdun_nn : 0 ≤ bondNorm (u n : ℝ) :=
        (h.critical.bondNorm_pos (u n : ℝ) (by exact_mod_cast hu_ge1 n)).le
      have hpt : ∀ ξ : U → Bool,
          Z_n (extend U ξ) ^ 2 ≤ (C_beta * bondNorm (u n : ℝ)) ^ 2 * Y_fn n (extend U ξ) ^ 2 := by
        intro ξ; dsimp [Z_n]; rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbeta_ub n hn _) 2
      have hY2_le : ν_exp (fun σ => Y_fn n σ ^ 2) ≤
          C_bc * (s n) ^ 6 * criticalA (u n) := by
        have hcs := gibbsMean_abs_le_sqrt_sq
          (fun a b : U => coupling β a.1 b.1)
          (fun x : U => boundaryField β U (fun y => spin (τ_ext y)) x.1)
          (fun ξ => Y_fn n (extend U ξ) ^ 2)
        have habs : (fun ξ : U → Bool => |Y_fn n (extend U ξ) ^ 2|) =
            (fun ξ => Y_fn n (extend U ξ) ^ 2) := funext fun _ => abs_of_nonneg (sq_nonneg _)
        have hpow4 : (fun ξ : U → Bool => (Y_fn n (extend U ξ) ^ 2) ^ 2) =
            (fun ξ => Y_fn n (extend U ξ) ^ 4) := funext fun _ => by ring
        rw [habs, hpow4] at hcs
        exact hcs.trans ((hfact_b2 e.1 (u n) (S_Y n) he_in (hu_ge1 n) (hu_le_r n)
          (hSY_sub_r n) (hSY_sub_u n hn)).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (hu_div_r_le_s n hn) 6)
              (zero_le_one.trans hC_bc))
            (h.critical.criticalA_pos (u n)).le))
      have hZ2_le : ν_exp (fun σ => Z_n σ ^ 2) ≤
          (C_beta * √C_bc * bondNorm (u n : ℝ) * (s n) ^ 3 * √(criticalA (u n))) ^ 2 := by
        calc ν_exp (fun σ => Z_n σ ^ 2)
            ≤ (C_beta * bondNorm (u n : ℝ)) ^ 2 * (C_bc * (s n) ^ 6 * criticalA (u n)) := by
              refine (gibbsMean_mono _ _ hpt).trans ?_
              rw [gibbsMean_const_mul]
              exact mul_le_mul_of_nonneg_left hY2_le (sq_nonneg _)
          _ = (C_beta * √C_bc * bondNorm (u n : ℝ) * (s n) ^ 3 * √(criticalA (u n))) ^ 2 := by
              have hAu_nn := (h.critical.criticalA_pos (u n)).le
              have hCbc_nn := zero_le_one.trans hC_bc
              calc (C_beta * bondNorm (u n : ℝ)) ^ 2 * (C_bc * (s n) ^ 6 * criticalA (u n))
                  = C_beta ^ 2 * (√C_bc ^ 2) * bondNorm (u n : ℝ) ^ 2 * ((s n) ^ 3) ^ 2 *
                      (√(criticalA (u n)) ^ 2) := by
                    rw [Real.sq_sqrt hCbc_nn, Real.sq_sqrt hAu_nn]; ring
                _ = _ := by ring
      refine (Real.sqrt_le_sqrt hZ2_le).trans_eq (Real.sqrt_sq ?_)
      have : 0 ≤ s n := by dsimp [s]; positivity
      positivity
    -- Telescope `F'(R_fn n σ) = F'(R_fn 0 σ) + ∑ k ∈ range n, (F'(R_fn (k + 1) σ) - F'(R_fn k σ))`:
    have htele_F' :
        term₁ n = ν_exp (fun σ => Z_n σ * F' (R_fn 0 σ)) +
          ∑ k ∈ Finset.range n,
            ν_exp (fun σ => Z_n σ * (F' (R_fn (k + 1) σ) - F' (R_fn k σ))) := by
      have haux : ∀ σ : Site → Bool,
          Z_n σ * F' (R_fn n σ) = Z_n σ * F' (R_fn 0 σ) +
            ∑ k ∈ Finset.range n, Z_n σ * (F' (R_fn (k + 1) σ) - F' (R_fn k σ)) := by
        intro σ
        have ht : ∀ m : ℕ, F' (R_fn m σ) = F' (R_fn 0 σ) +
            ∑ k ∈ Finset.range m, (F' (R_fn (k + 1) σ) - F' (R_fn k σ)) := by
          intro m; induction m with
          | zero => simp
          | succ j ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih]; ring
        rw [ht n, mul_add, Finset.mul_sum]
      change ν_exp (fun σ => Z_n σ * F' (R_fn n σ)) =
        ν_exp (fun σ => Z_n σ * F' (R_fn 0 σ)) +
          ∑ k ∈ Finset.range n,
            ν_exp (fun σ => Z_n σ * (F' (R_fn (k + 1) σ) - F' (R_fn k σ)))
      dsimp [ν_exp]; unfold boxExpect
      simp_rw [haux]
      rw [show gibbsMean (fun a b : U => coupling β a.1 b.1)
            (fun x : U => boundaryField β U (fun y => spin (τ_ext y)) x.1)
            (fun ξ => Z_n (extend U ξ) * F' (R_fn 0 (extend U ξ)) +
              ∑ k ∈ Finset.range n,
                Z_n (extend U ξ) * (F' (R_fn (k + 1) (extend U ξ)) - F' (R_fn k (extend U ξ)))) =
          gibbsMean _ _ (fun ξ => Z_n (extend U ξ) * F' (R_fn 0 (extend U ξ))) +
          gibbsMean _ _ (fun ξ => ∑ k ∈ Finset.range n,
            Z_n (extend U ξ) * (F' (R_fn (k + 1) (extend U ξ)) - F' (R_fn k (extend U ξ)))) from by
        unfold gibbsMean; simp_rw [mul_add]; rw [Finset.sum_add_distrib, add_div]]
      rw [gibbsMean_sum]
    -- Apply Fact (c) to `F'(R_fn 0)`:
    have h0_part : |ν_exp (fun σ => Z_n σ * F' (R_fn 0 σ))| ≤
        (C_beta * C_bc ^ 2 * √K_A) * M_f * bondNorm (u n : ℝ) * (s n) ^ 3 := by
      have hc0 := hfact_c e.1 (u n) (u 0) Z_n (fun σ => F' (R_fn 0 σ))
        he_in (hu_ge1 n) (hu_le_u0 n) hu0_le_r hZ_odd hZ_dep
        (fun τ₁ τ₂ hEq => congrArg F' (hR_dep 0 (Nat.zero_le _) τ₁ τ₂ hEq))
      have hF'0_L2 : √(ν_exp (fun σ => F' (R_fn 0 σ) ^ 2)) ≤ (M_f / √A) * √C_bc := by
        have hpt : ∀ ξ : U → Bool,
            F' (R_fn 0 (extend U ξ)) ^ 2 ≤
            (M_f / √A) ^ 2 * Real.exp (4 * |R_fn 0 (extend U ξ)| / √A) := fun ξ => by
          rw [← sq_abs]
          refine (pow_le_pow_left₀ (abs_nonneg _) (hF1 _) 2).trans_eq ?_
          rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
        have h1 : ν_exp (fun σ => F' (R_fn 0 σ) ^ 2) ≤ ((M_f / √A) * √C_bc) ^ 2 := by
          refine (gibbsMean_mono _ _ hpt).trans ?_
          rw [gibbsMean_const_mul]
          refine (mul_le_mul_of_nonneg_left
            (hexp_le_Cbc (S_R 0) 4 (hSR_sub 0) (by norm_num) (by norm_num))
            (sq_nonneg _)).trans_eq ?_
          rw [mul_pow, Real.sq_sqrt (zero_le_one.trans hC_bc)]
        exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
      have hAu0_le : criticalA (u 0) ≤ K_A * A := by
        have hrat := (div_le_iff₀ hA_pos).mp (hA_ratio (u 0) r (hu_ge1 0) hu0_le_r).2
        have hr2 : (r : ℝ) / (u 0 : ℝ) ≤ 2 := by
          have h1' := hr_div_u_le 0 (Nat.zero_le _); dsimp [s] at h1'; simpa using h1'
        have hpow : ((r : ℝ) / (u 0 : ℝ)) ^ pPlus ≤ (2 : ℝ) ^ pPlus :=
          Real.rpow_le_rpow (by positivity) hr2 (by linarith)
        calc criticalA (u 0) ≤ C_A * (2 : ℝ) ^ pPlus * A :=
              hrat.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC_A.le) hA_pos.le)
          _ = K_A * A := rfl
      have hAun_pos := h.critical.criticalA_pos (u n)
      have hsqrt_cancel :
          √(criticalA (u 0) / criticalA (u n)) * √(criticalA (u n)) * (M_f / √A) ≤ √K_A * M_f := by
        rw [Real.sqrt_div (h.critical.criticalA_pos (u 0)).le,
          div_mul_cancel₀ _ (Real.sqrt_pos.mpr hAun_pos).ne']
        have hsqrt_u0 : √(criticalA (u 0)) ≤ √K_A * √A := by
          rw [← Real.sqrt_mul (by dsimp [K_A]; positivity)]
          exact Real.sqrt_le_sqrt hAu0_le
        calc √(criticalA (u 0)) * (M_f / √A)
            ≤ (√K_A * √A) * (M_f / √A) :=
              mul_le_mul_of_nonneg_right hsqrt_u0 (div_nonneg hMf hsqrtA_pos.le)
          _ = √K_A * M_f := by field_simp [hsqrtA_pos.ne']
      have hCbc_nn := zero_le_one.trans hC_bc
      have hdun_nn := (h.critical.bondNorm_pos (u n : ℝ) (by exact_mod_cast hu_ge1 n)).le
      have hsn_nn : 0 ≤ s n := by dsimp [s]; positivity
      calc |ν_exp (fun σ => Z_n σ * F' (R_fn 0 σ))|
          ≤ C_bc * √(criticalA (u 0) / criticalA (u n)) *
              (C_beta * √C_bc * bondNorm (u n : ℝ) * (s n) ^ 3 * √(criticalA (u n))) *
              ((M_f / √A) * √C_bc) :=
            hc0.trans (mul_le_mul
              (mul_le_mul_of_nonneg_left hZ_L2 (by positivity))
              hF'0_L2 (Real.sqrt_nonneg _) (by positivity))
        _ = (C_beta * C_bc * (√C_bc * √C_bc) * bondNorm (u n : ℝ) * (s n) ^ 3) *
              (√(criticalA (u 0) / criticalA (u n)) * √(criticalA (u n)) * (M_f / √A)) := by ring
        _ ≤ (C_beta * C_bc * C_bc * bondNorm (u n : ℝ) * (s n) ^ 3) * (√K_A * M_f) := by
            rw [Real.mul_self_sqrt hCbc_nn]
            exact mul_le_mul_of_nonneg_left hsqrt_cancel (by positivity)
        _ = (C_beta * C_bc ^ 2 * √K_A) * M_f * bondNorm (u n : ℝ) * (s n) ^ 3 := by ring
    -- Apply Fact (c) to each `k < n`:
    have hk_part : ∀ k ∈ Finset.range n,
        |ν_exp (fun σ => Z_n σ * (F' (R_fn (k + 1) σ) - F' (R_fn k σ)))| ≤
        (8 * C_beta * C_bc ^ 3 * (1 + √K_A)) * M_f * bondNorm (u n : ℝ) * (s n) ^ 3 *
          ((s k) ^ 3 * A_s k / A) := by
      intro k hk
      have hk_lt_n : k < n := Finset.mem_range.mp hk
      have hk1_le_n : k + 1 ≤ n := by omega
      have hk_le_n1 : k ≤ n₁ := by omega
      have hk1_le_n1 : k + 1 ≤ n₁ := by omega
      have hAsk : A_s k = criticalA (u k) := by dsimp [A_s]; simp [hk_le_n1]
      rw [hAsk]
      have hu_n_le_uk1 : u n ≤ u (k + 1) := by
        dsimp [u]; exact Nat.pow_le_pow_right two_pos (by omega)
      have hu_k1_le_uk : u (k + 1) ≤ u k := by
        dsimp [u]; exact Nat.pow_le_pow_right two_pos (by omega)
      let Z'_k : (Site → Bool) → ℝ := fun σ => F' (R_fn (k + 1) σ) - F' (R_fn k σ)
      have hZ'k_dep : ∀ τ₁ τ₂ : Site → Bool,
          (∀ y ∈ U \ closedCube e.1 (u (k + 1)), τ₁ y = τ₂ y) → Z'_k τ₁ = Z'_k τ₂ := by
        intro τ₁ τ₂ hEq; dsimp [Z'_k]
        have hEq_k : ∀ y ∈ U \ closedCube e.1 (u k), τ₁ y = τ₂ y := fun y hy =>
          hEq y (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1,
            fun hin => (Finset.mem_sdiff.mp hy).2
              (AppA1Local261GProof.closedCube_mono e.1 hu_k1_le_uk hin)⟩)
        rw [hR_dep (k + 1) hk1_le_n1 τ₁ τ₂ hEq, hR_dep k hk_le_n1 τ₁ τ₂ hEq_k]
      have hck := hfact_c e.1 (u n) (u (k + 1)) Z_n Z'_k
        he_in (hu_ge1 n) hu_n_le_uk1 (hu_le_r (k + 1)) hZ_odd hZ_dep hZ'k_dep
      -- Bound `√(ν_exp (Z'_k ^ 2)) ≤ 2 * C_bc * (M_f / A) * (s k) ^ 3 * √(criticalA (u k))`:
      have hZ'k_L2 : √(ν_exp (fun σ => Z'_k σ ^ 2)) ≤
          2 * C_bc * (M_f / A) * (s k) ^ 3 * √(criticalA (u k)) := by
        have hpt : ∀ ξ : U → Bool,
            Z'_k (extend U ξ) ^ 2 ≤
            2 * (M_f / A) ^ 2 *
              (Y_fn k (extend U ξ) ^ 2 * Real.exp (4 * |R_fn k (extend U ξ)| / √A) +
               Y_fn k (extend U ξ) ^ 2 * Real.exp (4 * |R_fn (k + 1) (extend U ξ)| / √A)) := by
          intro ξ; dsimp [Z'_k]
          have hd_k := hF1_diff (R_fn k (extend U ξ)) (R_fn (k + 1) (extend U ξ))
          have hsub_Y : R_fn (k + 1) (extend U ξ) - R_fn k (extend U ξ) = Y_fn k (extend U ξ) := by
            rw [hR_add_Y k hk_le_n1 (extend U ξ)]; ring
          rw [hsub_Y] at hd_k
          have hsq1 : |F' (R_fn (k + 1) (extend U ξ)) - F' (R_fn k (extend U ξ))| ^ 2 ≤
              ((M_f / A) * (Real.exp (2 * |R_fn k (extend U ξ)| / √A) +
                Real.exp (2 * |R_fn (k + 1) (extend U ξ)| / √A)) * |Y_fn k (extend U ξ)|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hd_k 2
          rw [sq_abs] at hsq1
          refine hsq1.trans ?_
          set e1 := Real.exp (2 * |R_fn k (extend U ξ)| / √A)
          set e2 := Real.exp (2 * |R_fn (k + 1) (extend U ξ)| / √A)
          have he1_sq : e1 ^ 2 = Real.exp (4 * |R_fn k (extend U ξ)| / √A) := by
            dsimp [e1]; rw [sq, ← Real.exp_add]; congr 1; ring
          have he2_sq : e2 ^ 2 = Real.exp (4 * |R_fn (k + 1) (extend U ξ)| / √A) := by
            dsimp [e2]; rw [sq, ← Real.exp_add]; congr 1; ring
          have h2ab : (e1 + e2) ^ 2 ≤ 2 * (e1 ^ 2 + e2 ^ 2) := by
            have hdiff : 0 ≤ (e1 - e2) ^ 2 := sq_nonneg (e1 - e2)
            have hid : 2 * (e1 ^ 2 + e2 ^ 2) - (e1 + e2) ^ 2 = (e1 - e2) ^ 2 := by ring
            exact sub_nonneg.mp (hid.symm ▸ hdiff)
          have hy_sq : |Y_fn k (extend U ξ)| ^ 2 = Y_fn k (extend U ξ) ^ 2 := sq_abs _
          calc ((M_f / A) * (e1 + e2) * |Y_fn k (extend U ξ)|) ^ 2
              = (M_f / A) ^ 2 * |Y_fn k (extend U ξ)| ^ 2 * (e1 + e2) ^ 2 := by ring
            _ ≤ (M_f / A) ^ 2 * Y_fn k (extend U ξ) ^ 2 * (2 * (e1 ^ 2 + e2 ^ 2)) := by
                rw [hy_sq]
                exact mul_le_mul_of_nonneg_left h2ab (mul_nonneg (sq_nonneg _) (sq_nonneg _))
            _ = _ := by rw [he1_sq, he2_sq]; ring
        have hadd_ν :
            ν_exp (fun σ => Y_fn k σ ^ 2 * Real.exp (4 * |R_fn k σ| / √A) +
              Y_fn k σ ^ 2 * Real.exp (4 * |R_fn (k + 1) σ| / √A)) ≤
            2 * (C_bc ^ 2 * (s k) ^ 6 * criticalA (u k)) := by
          have h1 : ν_exp (fun σ => Y_fn k σ ^ 2 * Real.exp (4 * |R_fn k σ| / √A) +
              Y_fn k σ ^ 2 * Real.exp (4 * |R_fn (k + 1) σ| / √A)) =
              ν_exp (fun σ => Y_fn k σ ^ 2 * Real.exp (4 * |R_fn k σ| / √A)) +
              ν_exp (fun σ => Y_fn k σ ^ 2 * Real.exp (4 * |R_fn (k + 1) σ| / √A)) := by
            dsimp [ν_exp]; unfold boxExpect gibbsMean; simp_rw [mul_add, Finset.sum_add_distrib, add_div]
          rw [h1]
          exact (add_le_add (hY2_exp4 k hk_le_n1 k) (hY2_exp4 k hk_le_n1 (k + 1))).trans_eq
            (two_mul _).symm
        have hsq_ub : ν_exp (fun σ => Z'_k σ ^ 2) ≤
            (2 * C_bc * (M_f / A) * (s k) ^ 3 * √(criticalA (u k))) ^ 2 := by
          refine (gibbsMean_mono _ _ hpt).trans ?_
          rw [gibbsMean_const_mul]
          refine (mul_le_mul_of_nonneg_left hadd_ν (by positivity)).trans_eq ?_
          rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (h.critical.criticalA_pos _).le]
          ring
        refine (Real.sqrt_le_sqrt hsq_ub).trans_eq (Real.sqrt_sq ?_)
        have : 0 ≤ s k := by dsimp [s]; positivity
        positivity
      -- Compare `criticalA (u (k + 1)) ≤ K_A * criticalA (u k)`:
      have hAuk1_le : criticalA (u (k + 1)) ≤ K_A * criticalA (u k) := by
        have hrat := (div_le_iff₀ (h.critical.criticalA_pos (u k))).mp
          (hA_ratio (u (k + 1)) (u k) (hu_ge1 _) hu_k1_le_uk).2
        have hu_double : u k = 2 * u (k + 1) := by
          dsimp [u]
          have : n₁ - k = (n₁ - (k + 1)) + 1 := by omega
          rw [this, Nat.pow_succ, mul_comm]
        have hdiv2 : (u k : ℝ) / (u (k + 1) : ℝ) = 2 := by
          have hpos : (0 : ℝ) < (u (k + 1) : ℝ) := Nat.cast_pos.mpr (hu_ge1 _)
          rw [hu_double]; push_cast; field_simp [hpos.ne']
        rw [hdiv2] at hrat
        simpa [K_A] using hrat
      have hAun_pos := h.critical.criticalA_pos (u n)
      have hAuk_pos := h.critical.criticalA_pos (u k)
      have hsqrt_cancel :
          √(criticalA (u (k + 1)) / criticalA (u n)) * √(criticalA (u n)) * √(criticalA (u k)) ≤
          √K_A * criticalA (u k) := by
        rw [Real.sqrt_div (h.critical.criticalA_pos _).le,
          div_mul_cancel₀ _ (Real.sqrt_pos.mpr hAun_pos).ne']
        have h1 : √(criticalA (u (k + 1))) ≤ √K_A * √(criticalA (u k)) := by
          rw [← Real.sqrt_mul (by dsimp [K_A]; positivity)]
          exact Real.sqrt_le_sqrt hAuk1_le
        calc √(criticalA (u (k + 1))) * √(criticalA (u k))
            ≤ (√K_A * √(criticalA (u k))) * √(criticalA (u k)) :=
              mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
          _ = √K_A * criticalA (u k) := by
              rw [mul_assoc, Real.mul_self_sqrt hAuk_pos.le]
      have hCbc_le_sq : √C_bc ≤ C_bc := by
        rw [Real.sqrt_le_left (zero_le_one.trans hC_bc)]
        calc C_bc = 1 * C_bc := (one_mul _).symm
          _ ≤ C_bc * C_bc := mul_le_mul_of_nonneg_right hC_bc (zero_le_one.trans hC_bc)
          _ = C_bc ^ 2 := (sq _).symm
      have hCbc_nn := zero_le_one.trans hC_bc
      have hdun_nn := (h.critical.bondNorm_pos (u n : ℝ) (by exact_mod_cast hu_ge1 n)).le
      have hsn_nn : 0 ≤ s n := by dsimp [s]; positivity
      calc |ν_exp (fun σ => Z_n σ * Z'_k σ)|
          ≤ C_bc * √(criticalA (u (k + 1)) / criticalA (u n)) *
              (C_beta * C_bc * bondNorm (u n : ℝ) * (s n) ^ 3 * √(criticalA (u n))) *
              (2 * C_bc * (M_f / A) * (s k) ^ 3 * √(criticalA (u k))) := by
            refine hck.trans (mul_le_mul ?_ hZ'k_L2 (Real.sqrt_nonneg _) (by positivity))
            refine mul_le_mul_of_nonneg_left (hZ_L2.trans ?_) (by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hCbc_le_sq hC_beta_pos.le)
                  hdun_nn)
                (pow_nonneg hsn_nn 3))
              (Real.sqrt_nonneg _)
        _ = (2 * C_beta * C_bc ^ 3 * (M_f / A) * bondNorm (u n : ℝ) * (s n) ^ 3 * (s k) ^ 3) *
              (√(criticalA (u (k + 1)) / criticalA (u n)) * √(criticalA (u n)) * √(criticalA (u k))) := by
            ring
        _ ≤ (2 * C_beta * C_bc ^ 3 * (M_f / A) * bondNorm (u n : ℝ) * (s n) ^ 3 * (s k) ^ 3) *
              (√K_A * criticalA (u k)) :=
            mul_le_mul_of_nonneg_left hsqrt_cancel
              (by have : 0 ≤ s k := by dsimp [s]; positivity
                  positivity)
        _ = (2 * C_beta * C_bc ^ 3 * √K_A) * M_f * bondNorm (u n : ℝ) * (s n) ^ 3 *
              ((s k) ^ 3 * criticalA (u k) / A) := by ring
        _ ≤ (8 * C_beta * C_bc ^ 3 * (1 + √K_A)) * M_f * bondNorm (u n : ℝ) * (s n) ^ 3 *
              ((s k) ^ 3 * criticalA (u k) / A) := by
            have hc_le : 2 * C_beta * C_bc ^ 3 * √K_A ≤ 8 * C_beta * C_bc ^ 3 * (1 + √K_A) := by
              have h1 : √K_A ≤ 4 * (1 + √K_A) := by
                have hnn : 0 ≤ √K_A := Real.sqrt_nonneg K_A
                linarith only [hnn]
              calc 2 * C_beta * C_bc ^ 3 * √K_A
                  = (2 * C_beta * C_bc ^ 3) * √K_A := by ring
                _ ≤ (2 * C_beta * C_bc ^ 3) * (4 * (1 + √K_A)) :=
                    mul_le_mul_of_nonneg_left h1 (by positivity)
                _ = 8 * C_beta * C_bc ^ 3 * (1 + √K_A) := by ring
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hc_le hMf)
                  hdun_nn)
                (by dsimp [s]; positivity))
              (div_nonneg (mul_nonneg (by dsimp [s]; positivity) hAuk_pos.le) hA_pos.le)
    -- Sum `h0_part` and `hk_part`:
    have hc0_le : C_beta * C_bc ^ 2 * √K_A ≤ C₀_tel := by
      have h1 : C_beta * C_bc ^ 2 * √K_A ≤ 8 * C_beta * C_bc ^ 3 * (1 + √K_A) := by
        have hfac : √K_A ≤ 8 * C_bc * (1 + √K_A) := by
          have hnn : 0 ≤ √K_A := Real.sqrt_nonneg K_A
          have hle1 : √K_A ≤ 1 * (1 + √K_A) := by linarith only [hnn]
          have hle2 : (1 : ℝ) ≤ 8 * C_bc := by linarith only [hC_bc]
          exact hle1.trans (mul_le_mul_of_nonneg_right hle2 (by linarith only [hnn]))
        calc C_beta * C_bc ^ 2 * √K_A
            = (C_beta * C_bc ^ 2) * √K_A := by ring
          _ ≤ (C_beta * C_bc ^ 2) * (8 * C_bc * (1 + √K_A)) :=
              mul_le_mul_of_nonneg_left hfac (by positivity)
          _ = 8 * C_beta * C_bc ^ 3 * (1 + √K_A) := by ring
      exact h1.trans ((le_max_right _ _).trans (le_max_right _ _))
    have hck_le : 8 * C_beta * C_bc ^ 3 * (1 + √K_A) ≤ C₀_tel :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hdun_nn := (h.critical.bondNorm_pos (u n : ℝ) (by exact_mod_cast hu_ge1 n)).le
    have hsn_nn : 0 ≤ (s n) ^ 3 := by dsimp [s]; positivity
    rw [htele_F']
    refine (abs_add_le _ _).trans ?_
    calc |ν_exp (fun σ => Z_n σ * F' (R_fn 0 σ))| +
          |∑ k ∈ Finset.range n, ν_exp (fun σ => Z_n σ * (F' (R_fn (k + 1) σ) - F' (R_fn k σ)))|
        ≤ C₀_tel * M_f * bondNorm (u n : ℝ) * (s n) ^ 3 +
          ∑ k ∈ Finset.range n,
            C₀_tel * M_f * bondNorm (u n : ℝ) * (s n) ^ 3 * ((s k) ^ 3 * A_s k / A) := by
          refine add_le_add
            (h0_part.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc0_le hMf) hdun_nn) hsn_nn))
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_))
          have hk_le_n1 : k ≤ n₁ := by have := Finset.mem_range.mp hk; omega
          have hAsk_nn : 0 ≤ (s k) ^ 3 * A_s k / A :=
            div_nonneg (mul_nonneg (by dsimp [s]; positivity) (hA_s_bnd k).1) hA_pos.le
          exact (hk_part k hk).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hck_le hMf)
                hdun_nn)
              hsn_nn)
            hAsk_nn)
      _ = C₀_tel * M_f * bondNorm (u n : ℝ) * (s n) ^ 3 *
            (1 + ∑ k ∈ Finset.range n, (s k) ^ 3 * A_s k / A) := by
          rw [← Finset.mul_sum]; ring
  -- Call `AppA2BlockChiCore.lem_A_11_dyadic_telescope`!
  rw [hdecomp]
  refine (abs_add_le _ _).trans
    ((add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)).trans ?_)
  have hsum_abs :
      |term₀| + ∑ n ∈ Finset.range (n₁ + 1), |term₁ n + term₂ n| ≤
      |term₀| + ∑ n ∈ Finset.range (n₁ + 1), (|term₁ n| + |term₂ n|) :=
    add_le_add le_rfl (Finset.sum_le_sum fun n _ => abs_add_le _ _)
  exact (hsum_abs.trans (htel n₁ A d M_f d_s A_s term₁ term₂ term₀
    hA_pos hd_pos hMf hd_s_bnd hA_s_bnd hterm₀_le hterm₁_le hterm₂_le)).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) hMf) hd_pos.le)

/-- **Lemma A.11 (`order:own`, version 3 TeX lines 783–821):**
Let `p_i` (`w_i` supported on `closedCube c r`, `0 ≤ w_i x ≤ C_p / r^3`) be an island,
`S_i = σ(p_i)`, `U = closedCube c (6 * K₀ * r)` (`4 ≤ K₀`), `ν` the zero-field law on `U` given
arbitrary spins `τ_ext` outside `U`, `|a| * √(criticalA r) ≤ 1`, and `ν_a` the tilt of `ν` by
`exp(a S_i)` (`boxExpect β U (boundaryField β U (spin ∘ τ_ext) + a • w_i)`).
For every bond `e` with `e.1 ∈ closedCube c (5 * K₀ * r + 1)`, the deterministic number
`b_e = couplingMean (coupling β) (edgeSpin e)` (independent of `a` and of `τ_ext`!) satisfies:
  `|ν_a(S_i)| ≤ C_own * √(criticalA r)`,
  `|ν_a(B_e - b_e)| ≤ C_own * bondNorm r`, and
  `|ν_a((B_e - b_e) * S_i)| ≤ C_own * √(criticalA r) * bondNorm r`. -/
theorem lem_A_11_order_own {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    {K₀ : ℕ} (hK₀ : 4 ≤ K₀) {C_p : ℝ} (hCp : 0 < C_p) :
    ∃ c₀_own C_own : ℝ, 0 < c₀_own ∧ 1 ≤ C_own ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        let N := firstExcessScale β δ
        let b_fn (e : Site × Fin 3) : ℝ := couplingMean (coupling β) (edgeSpin e)
        ∀ (c : Site) (r : ℕ) (w_i : Site → ℝ) (τ_ext : Site → Bool)
          (e : Site × Fin 3) (a : ℝ),
          1 ≤ r → ((12 * K₀ * r : ℕ) : ℝ) ≤ c₀_own * (N : ℝ) →
          e.1 ∈ closedCube c (5 * K₀ * r + 1) →
          (∀ x, 0 ≤ w_i x) →
          (∀ x, x ∉ closedCube c r → w_i x = 0) →
          (∀ x, w_i x ≤ C_p / (r : ℝ) ^ 3) →
          |a| * √(criticalA r) ≤ 1 →
          let U := closedCube c (6 * K₀ * r)
          let ν_a : ((Site → Bool) → ℝ) → ℝ :=
            boxExpect β U (fun x => boundaryField β U (fun y => spin (τ_ext y)) x + a * w_i x)
          let S_i : (Site → Bool) → ℝ := fun σ => ∑ x ∈ closedCube c r, w_i x * spin (σ x)
          |ν_a S_i| ≤ C_own * √(criticalA r) ∧
          |ν_a (fun σ => edgeSpin e σ - b_fn e)| ≤ C_own * bondNorm (r : ℝ) ∧
          |ν_a (fun σ => (edgeSpin e σ - b_fn e) * S_i σ)| ≤
            C_own * √(criticalA r) * bondNorm (r : ℝ) := by
  obtain ⟨c₀_own, C_cl, hc₀, hC_cl, hev_cl⟩ := lem_A_11_smooth_claim h hK₀ hCp
  let C_own : ℝ := 4 * C_cl ^ 2
  refine ⟨c₀_own, C_own, hc₀, by dsimp [C_own]; nlinarith, ?_⟩
  filter_upwards [hev_cl] with β hcl
  intro N b_fn c r w_i τ_ext e a hr1 h12Kr_N he_in hw_nn hw_supp hw_dens ha_le U ν_a S_i
  obtain ⟨hexp_Si, hclaim⟩ := hcl.2 c r w_i τ_ext e hr1 h12Kr_N he_in hw_nn hw_supp hw_dens
  let ν_exp : ((Site → Bool) → ℝ) → ℝ :=
    boxExpect β U (boundaryField β U (fun y => spin (τ_ext y)))
  set A := criticalA r
  set d := bondNorm (r : ℝ)
  have hA_pos : 0 < A := h.critical.criticalA_pos r
  have hsqrtA_pos : 0 < √A := Real.sqrt_pos.mpr hA_pos
  have hd_pos : 0 < d := h.critical.bondNorm_pos (r : ℝ) (by exact_mod_cast hr1)
  have ha_div : |a| ≤ 1 / √A := (le_div_iff₀ hsqrtA_pos).mpr ha_le
  -- Relate `ν_a G` to `ν_exp (G * exp(a * S_i)) / ν_exp (exp(a * S_i))`:
  have hcr_U : closedCube c r ⊆ U := AppA1Local261GProof.closedCube_mono c (by nlinarith)
  have hSi_lin : ∀ ξ : U → Bool,
      S_i (extend U ξ) = ∑ q : U, w_i q.1 * spin (ξ q) := by
    intro ξ; dsimp [S_i]
    symm
    trans (∑ q ∈ U.attach, w_i q.1 * spin (extend U ξ q.1))
    · exact Finset.sum_congr rfl fun q _ => by simp [extend, q.2]
    · rw [Finset.sum_attach U (fun x => w_i x * spin (extend U ξ x))]
      refine (Finset.sum_subset hcr_U fun x _ hx_not => ?_).symm
      rw [hw_supp x hx_not, zero_mul]
  have hνa_ratio : ∀ G : (Site → Bool) → ℝ,
      ν_a G = ν_exp (fun σ => G σ * Real.exp (a * S_i σ)) /
        ν_exp (fun σ => Real.exp (a * S_i σ)) := by
    intro G
    dsimp [ν_a, ν_exp]; unfold boxExpect gibbsMean partitionFn
    have hw_tilt : ∀ ξ : U → Bool,
        weight (fun u v : U => coupling β u.1 v.1)
          (fun x : U => boundaryField β U (fun y => spin (τ_ext y)) x.1 + a * w_i x.1) ξ =
        weight (fun u v : U => coupling β u.1 v.1)
          (fun x : U => boundaryField β U (fun y => spin (τ_ext y)) x.1) ξ *
          Real.exp (a * S_i (extend U ξ)) := by
      intro ξ
      rw [weight, weight, ← Real.exp_add]
      congr 1; unfold interaction; dsimp only
      have hsplit_u :
          (∑ x : U, (boundaryField β U (fun y => spin (τ_ext y)) x.1 + a * w_i x.1) * spin (ξ x)) =
          (∑ x : U, boundaryField β U (fun y => spin (τ_ext y)) x.1 * spin (ξ x)) +
          a * (∑ q : U, w_i q.1 * spin (ξ q)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hSi_lin ξ, hsplit_u]
      ring
    have hZ0 := (partitionFn_pos (fun u v : U => coupling β u.1 v.1)
      (fun x : U => boundaryField β U (fun y => spin (τ_ext y)) x.1)).ne'
    unfold partitionFn at hZ0
    rw [div_div_div_cancel_right₀ hZ0]
    congr 1 <;> refine Finset.sum_congr rfl fun ξ _ => ?_
    · rw [hw_tilt ξ]; ring
    · exact hw_tilt ξ
  -- Lower bound `ν_exp (exp(a * S_i)) ≥ C_cl⁻¹ > 0` via Cauchy–Schwarz:
  have hden_pos : 0 < ν_exp (fun σ => Real.exp (a * S_i σ)) :=
    div_pos (Finset.sum_pos (fun ξ _ => mul_pos (weight_pos _ _ ξ) (Real.exp_pos _))
      Finset.univ_nonempty) (partitionFn_pos _ _)
  have hden_lb : C_cl⁻¹ ≤ ν_exp (fun σ => Real.exp (a * S_i σ)) := by
    have hcs := gibbsMean_mul_sq_le
      (fun u v : U => coupling β u.1 v.1)
      (fun x : U => boundaryField β U (fun y => spin (τ_ext y)) x.1)
      (fun ξ => Real.exp ((a / 2) * S_i (extend U ξ)))
      (fun ξ => Real.exp (-(a / 2) * S_i (extend U ξ)))
    have h1 : (fun ξ : U → Bool =>
        Real.exp ((a / 2) * S_i (extend U ξ)) * Real.exp (-(a / 2) * S_i (extend U ξ))) =
        fun _ => 1 := funext fun ξ => by
      rw [← Real.exp_add]; convert Real.exp_zero; ring
    have h2 : (fun ξ : U → Bool => (Real.exp ((a / 2) * S_i (extend U ξ))) ^ 2) =
        (fun ξ => Real.exp (a * S_i (extend U ξ))) := funext fun ξ => by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have h3 : (fun ξ : U → Bool => (Real.exp (-(a / 2) * S_i (extend U ξ))) ^ 2) =
        (fun ξ => Real.exp (-a * S_i (extend U ξ))) := funext fun ξ => by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [h1, gibbsMean_const, one_pow, h2, h3] at hcs
    have hneg_ub : ν_exp (fun σ => Real.exp (-a * S_i σ)) ≤ C_cl := by
      have hpt : ∀ ξ : U → Bool,
          Real.exp (-a * S_i (extend U ξ)) ≤
          Real.exp (8 * |S_i (extend U ξ)| / √A) := fun ξ => by
        refine Real.exp_le_exp.mpr ?_
        calc -a * S_i (extend U ξ)
            ≤ |-a * S_i (extend U ξ)| := le_abs_self _
          _ = |a| * |S_i (extend U ξ)| := by rw [abs_mul, abs_neg]
          _ ≤ (1 / √A) * |S_i (extend U ξ)| :=
              mul_le_mul_of_nonneg_right ha_div (abs_nonneg _)
          _ ≤ 8 * |S_i (extend U ξ)| / √A := by
              rw [one_div_mul_eq_div]
              exact div_le_div_of_nonneg_right (by linarith [abs_nonneg (S_i (extend U ξ))]) hsqrtA_pos.le
      exact (gibbsMean_mono _ _ hpt).trans hexp_Si
    have hCcl_pos : 0 < C_cl := lt_of_lt_of_le zero_lt_one hC_cl
    rw [inv_eq_one_div, div_le_iff₀ hCcl_pos]
    exact hcs.trans (mul_le_mul_of_nonneg_left hneg_ub hden_pos.le)
  have hinv_den_ub : (ν_exp (fun σ => Real.exp (a * S_i σ)))⁻¹ ≤ C_cl :=
    inv_le_of_inv_le₀ (lt_of_lt_of_le zero_lt_one hC_cl) hden_lb
  -- Bound 1: `|ν_a S_i| ≤ C_own * √A` (since `|x| / √A * exp(a x) ≤ exp(2 |x| / √A) ≤ exp(8 |x| / √A)`!)
  have hbound1 : |ν_a S_i| ≤ C_own * √A := by
    rw [hνa_ratio S_i, abs_div, abs_of_pos hden_pos, div_eq_mul_inv]
    have hnum_le : |ν_exp (fun σ => S_i σ * Real.exp (a * S_i σ))| ≤ √A * C_cl := by
      have hpt : ∀ ξ : U → Bool,
          |S_i (extend U ξ) * Real.exp (a * S_i (extend U ξ))| ≤
          √A * Real.exp (8 * |S_i (extend U ξ)| / √A) := fun ξ => by
        set x := S_i (extend U ξ)
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have ht : |x| / √A ≤ Real.exp (|x| / √A) := by
          linarith [Real.add_one_le_exp (|x| / √A)]
        have hx : |x| ≤ √A * Real.exp (|x| / √A) := by
          have hm := mul_le_mul_of_nonneg_left ht hsqrtA_pos.le
          rwa [mul_div_cancel₀ _ hsqrtA_pos.ne'] at hm
        have hax : Real.exp (a * x) ≤ Real.exp (|x| / √A) := by
          refine Real.exp_le_exp.mpr ?_
          calc a * x ≤ |a * x| := le_abs_self _
            _ = |a| * |x| := abs_mul a x
            _ ≤ (1 / √A) * |x| := mul_le_mul_of_nonneg_right ha_div (abs_nonneg x)
            _ = |x| / √A := one_div_mul_eq_div _ _
        calc |x| * Real.exp (a * x)
            ≤ (√A * Real.exp (|x| / √A)) * Real.exp (|x| / √A) :=
              mul_le_mul hx hax (Real.exp_pos _).le (by positivity)
          _ = √A * Real.exp (2 * |x| / √A) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ √A * Real.exp (8 * |x| / √A) :=
              mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
                  (by linarith [abs_nonneg x]) hsqrtA_pos.le))
                hsqrtA_pos.le
      have habs_ν : |ν_exp (fun σ => S_i σ * Real.exp (a * S_i σ))| ≤
          ν_exp (fun σ => |S_i σ * Real.exp (a * S_i σ)|) := by
        dsimp [ν_exp]; unfold boxExpect gibbsMean
        have hZ := partitionFn_pos (fun u v : U => coupling β u.1 v.1)
          (fun x : U => boundaryField β U (fun y => spin (τ_ext y)) x.1)
        rw [abs_div, abs_of_pos hZ]
        exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun ξ _ => by rw [abs_mul, abs_of_pos (weight_pos _ _ ξ)])) hZ.le
      refine habs_ν.trans ((gibbsMean_mono _ _ hpt).trans ?_)
      rw [gibbsMean_const_mul]
      exact mul_le_mul_of_nonneg_left hexp_Si hsqrtA_pos.le
    calc |ν_exp (fun σ => S_i σ * Real.exp (a * S_i σ))| *
          (ν_exp (fun σ => Real.exp (a * S_i σ)))⁻¹
        ≤ (√A * C_cl) * C_cl := mul_le_mul hnum_le hinv_den_ub (inv_nonneg.mpr hden_pos.le) (by positivity)
      _ = C_cl ^ 2 * √A := by ring
      _ ≤ C_own * √A := mul_le_mul_of_nonneg_right (by dsimp [C_own]; nlinarith) hsqrtA_pos.le
  -- Bound 2: `|ν_a (B_e - b_e)| ≤ C_own * d` via `F₁(x) = exp(a x)` (`M_f = 3`)!
  have hbound2 : |ν_a (fun σ => edgeSpin e σ - b_fn e)| ≤ C_own * d := by
    rw [hνa_ratio, abs_div, abs_of_pos hden_pos, div_eq_mul_inv]
    let F₁ (x : ℝ) : ℝ := Real.exp (a * x)
    let F₁' (x : ℝ) : ℝ := a * Real.exp (a * x)
    let F₁'' (x : ℝ) : ℝ := a ^ 2 * Real.exp (a * x)
    have hd1_1 : ∀ x, HasDerivAt F₁ (F₁' x) x := fun x => by
      have h1 : HasDerivAt (fun y : ℝ => a * y) (a * 1) x := (hasDerivAt_id x).const_mul a
      simpa [F₁, F₁', mul_comm] using h1.exp
    have hd2_1 : ∀ x, HasDerivAt F₁' (F₁'' x) x := fun x => by
      have h1 := (hd1_1 x).const_mul a
      simpa [F₁', F₁'', sq, mul_assoc] using h1
    have hbnd_1 : ∀ x, |F₁ x| + √A * |F₁' x| + A * |F₁'' x| ≤ 3 * Real.exp (2 * |x| / √A) := by
      intro x
      dsimp [F₁, F₁', F₁'']
      rw [abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (Real.exp_pos _),
        abs_mul, abs_of_nonneg (sq_nonneg a), abs_of_pos (Real.exp_pos _)]
      have ha2 : A * a ^ 2 ≤ 1 := by
        have h1 : (|a| * √A) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) ha_le 2
        rw [mul_pow, sq_abs, Real.sq_sqrt hA_pos.le, one_pow] at h1
        linarith
      have hexp_le : Real.exp (a * x) ≤ Real.exp (2 * |x| / √A) := by
        refine Real.exp_le_exp.mpr ?_
        calc a * x ≤ |a| * |x| := (le_abs_self _).trans_eq (abs_mul a x)
          _ ≤ (1 / √A) * |x| := mul_le_mul_of_nonneg_right ha_div (abs_nonneg x)
          _ ≤ 2 * |x| / √A := by
              rw [one_div_mul_eq_div]
              exact div_le_div_of_nonneg_right (by linarith [abs_nonneg x]) hsqrtA_pos.le
      have hcoeff : 1 + √A * |a| + A * a ^ 2 ≤ 3 := by linarith [ha_le, ha2]
      calc Real.exp (a * x) + √A * (|a| * Real.exp (a * x)) + A * (a ^ 2 * Real.exp (a * x))
          = (1 + √A * |a| + A * a ^ 2) * Real.exp (a * x) := by ring
        _ ≤ 3 * Real.exp (2 * |x| / √A) :=
            mul_le_mul hcoeff hexp_le (Real.exp_pos _).le (by norm_num)
    have hcl_1 := hclaim F₁ F₁' F₁'' 3 (by norm_num) hd1_1 hd2_1 hbnd_1
    calc |ν_exp (fun σ => (edgeSpin e σ - b_fn e) * Real.exp (a * S_i σ))| *
          (ν_exp (fun σ => Real.exp (a * S_i σ)))⁻¹
        ≤ (C_cl * 3 * d) * C_cl :=
          mul_le_mul hcl_1 hinv_den_ub (inv_nonneg.mpr hden_pos.le) (by positivity)
      _ = (3 * C_cl ^ 2) * d := by ring
      _ ≤ C_own * d := mul_le_mul_of_nonneg_right (by dsimp [C_own]; nlinarith) hd_pos.le
  -- Bound 3: `|ν_a ((B_e - b_e) * S_i)| ≤ C_own * √A * d` via `F₂(x) = x * exp(a x)` (`M_f = 4 * √A`)!
  refine ⟨hbound1, hbound2, ?_⟩
  rw [hνa_ratio, abs_div, abs_of_pos hden_pos, div_eq_mul_inv]
  let F₂ (x : ℝ) : ℝ := x * Real.exp (a * x)
  let F₂' (x : ℝ) : ℝ := (1 + a * x) * Real.exp (a * x)
  let F₂'' (x : ℝ) : ℝ := (2 * a + a ^ 2 * x) * Real.exp (a * x)
  have hd_exp : ∀ x, HasDerivAt (fun y : ℝ => Real.exp (a * y)) (a * Real.exp (a * x)) x := fun x => by
    have h1 : HasDerivAt (fun y : ℝ => a * y) (a * 1) x := (hasDerivAt_id x).const_mul a
    simpa [mul_comm] using h1.exp
  have hd1_2 : ∀ x, HasDerivAt F₂ (F₂' x) x := fun x => by
    have h1 := (hasDerivAt_id x).mul (hd_exp x)
    exact h1.congr_deriv (by dsimp [F₂']; ring)
  have hd2_2 : ∀ x, HasDerivAt F₂' (F₂'' x) x := fun x => by
    have hlin : HasDerivAt (fun y : ℝ => 1 + a * y) (0 + a * 1) x :=
      (hasDerivAt_const x 1).add ((hasDerivAt_id x).const_mul a)
    have h1 := hlin.mul (hd_exp x)
    exact h1.congr_deriv (by dsimp [F₂'']; ring)
  have hbnd_2 : ∀ x, |F₂ x| + √A * |F₂' x| + A * |F₂'' x| ≤
      (4 * √A) * Real.exp (2 * |x| / √A) := by
    intro x
    dsimp [F₂, F₂', F₂'']
    set t := |x| / √A
    have ht_nn : 0 ≤ t := div_nonneg (abs_nonneg x) hsqrtA_pos.le
    have h1t_exp : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have ht_exp : t ≤ Real.exp t := by linarith
    have hx_eq : |x| = √A * t := by dsimp [t]; rw [mul_comm, div_mul_cancel₀ _ hsqrtA_pos.ne']
    have hax_le_t : |a * x| ≤ t := by
      rw [abs_mul, hx_eq]
      calc |a| * (√A * t) = (|a| * √A) * t := by ring
        _ ≤ 1 * t := mul_le_mul_of_nonneg_right ha_le ht_nn
        _ = t := one_mul t
    have hexp_t : Real.exp (a * x) ≤ Real.exp t :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans hax_le_t)
    have hexp_2t : Real.exp t * Real.exp t = Real.exp (2 * |x| / √A) := by
      rw [← Real.exp_add]; dsimp [t]; congr 1; ring
    have hterm1 : |x * Real.exp (a * x)| ≤ √A * Real.exp (2 * |x| / √A) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), ← hexp_2t, hx_eq]
      calc (√A * t) * Real.exp (a * x)
          ≤ (√A * Real.exp t) * Real.exp t :=
            mul_le_mul (mul_le_mul_of_nonneg_left ht_exp hsqrtA_pos.le) hexp_t
              (Real.exp_pos _).le (by positivity)
        _ = √A * (Real.exp t * Real.exp t) := by ring
    have hterm2 : √A * |(1 + a * x) * Real.exp (a * x)| ≤ √A * Real.exp (2 * |x| / √A) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), ← hexp_2t]
      have h1ax : |1 + a * x| ≤ 1 + t :=
        (abs_add_le 1 (a * x)).trans (by rw [abs_one]; linarith)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (h1ax.trans h1t_exp) hexp_t (Real.exp_pos _).le (Real.exp_pos _).le)
        hsqrtA_pos.le
    have hterm3 : A * |(2 * a + a ^ 2 * x) * Real.exp (a * x)| ≤
        2 * √A * Real.exp (2 * |x| / √A) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), ← hexp_2t]
      have ha2 : A * a ^ 2 ≤ 1 := by
        have h1 : (|a| * √A) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) ha_le 2
        rw [mul_pow, sq_abs, Real.sq_sqrt hA_pos.le, one_pow] at h1; linarith
      have hA_eq : A = √A * √A := (Real.mul_self_sqrt hA_pos.le).symm
      have h2a : A * |2 * a + a ^ 2 * x| ≤ 2 * √A * (1 + t) := by
        have htri : |2 * a + a ^ 2 * x| ≤ 2 * |a| + a ^ 2 * |x| :=
          (abs_add_le _ _).trans (by
            rw [abs_mul, abs_of_pos two_pos, abs_mul, abs_of_nonneg (sq_nonneg a)])
        have hid : A * (2 * |a| + a ^ 2 * |x|) =
            2 * √A * (|a| * √A) + (A * a ^ 2) * (√A * t) := by
          rw [hx_eq, mul_add]
          conv_lhs => arg 1; rw [hA_eq]
          ring
        have hstep1 : A * |2 * a + a ^ 2 * x| ≤ 2 * √A * (|a| * √A) + (A * a ^ 2) * (√A * t) :=
          (mul_le_mul_of_nonneg_left htri hA_pos.le).trans_eq hid
        have hstep2 : 2 * √A * (|a| * √A) + (A * a ^ 2) * (√A * t) ≤
            2 * √A * 1 + 1 * (√A * t) :=
          add_le_add
            (mul_le_mul_of_nonneg_left ha_le (by positivity))
            (mul_le_mul_of_nonneg_right ha2 (by positivity))
        have hstep3 : 2 * √A * 1 + 1 * (√A * t) ≤ 2 * √A * (1 + t) := by
          nlinarith [mul_nonneg hsqrtA_pos.le ht_nn]
        exact (hstep1.trans hstep2).trans hstep3
      have hmul_step :
          (A * |2 * a + a ^ 2 * x|) * Real.exp (a * x) ≤
          (2 * √A * Real.exp t) * Real.exp t :=
        mul_le_mul
          (h2a.trans (mul_le_mul_of_nonneg_left h1t_exp (by positivity)))
          hexp_t (Real.exp_pos _).le (by positivity)
      linarith [hmul_step]
    linarith
  have hcl_2 := hclaim F₂ F₂' F₂'' (4 * √A) (by positivity) hd1_2 hd2_2 hbnd_2
  have hmul_assoc_eq : (fun σ : Site → Bool => ((edgeSpin e σ - b_fn e) * S_i σ) * Real.exp (a * S_i σ)) =
      (fun σ => (edgeSpin e σ - b_fn e) * F₂ (S_i σ)) := funext fun _ => by dsimp [F₂]; ring
  rw [hmul_assoc_eq]
  calc |ν_exp (fun σ => (edgeSpin e σ - b_fn e) * F₂ (S_i σ))| *
        (ν_exp (fun σ => Real.exp (a * S_i σ)))⁻¹
      ≤ (C_cl * (4 * √A) * d) * C_cl :=
        mul_le_mul hcl_2 hinv_den_ub (inv_nonneg.mpr hden_pos.le) (by positivity)
    _ = C_own * √A * d := by dsimp [C_own]; ring

/-- **Box-Covariance Corollary of Lemma A.11 (version 3 Prop A.12 Step 3 eq. `(A.23)` second bound):**
On ANY finite box `Λ` containing `closedCube c (6 * K₀ * r + 1)` with ANY field `g_out : Site → ℝ`
that vanishes on `closedCube c (6 * K₀ * r)` (e.g. arbitrary plus boundary fields and tilts on
other islands) plus own-island tilt `a * w_i` (`|a| * √(criticalA r) ≤ 1`), for every bond `e` with
`e.1 ∈ closedCube c (5 * K₀ * r + 1)`:
  `|Cov_{Λ, g_out + a • w_i}(B_e, S_i)| ≤ (C_own + C_own^2) * √(criticalA r) * bondNorm r`. -/
theorem lem_A_11_order_own_cov_box {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    {K₀ : ℕ} (hK₀ : 4 ≤ K₀) {C_p : ℝ} (hCp : 0 < C_p) :
    ∃ c₀_own C_cov : ℝ, 0 < c₀_own ∧ 1 ≤ C_cov ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        let N := firstExcessScale β δ
        ∀ (Λ : Finset Site) (c : Site) (r : ℕ) (w_i g_out : Site → ℝ)
          (e : Site × Fin 3) (a : ℝ),
          1 ≤ r → ((12 * K₀ * r : ℕ) : ℝ) ≤ c₀_own * (N : ℝ) →
          closedCube c (6 * K₀ * r + 1) ⊆ Λ →
          e.1 ∈ closedCube c (5 * K₀ * r + 1) →
          (∀ x, 0 ≤ w_i x) →
          (∀ x, x ∉ closedCube c r → w_i x = 0) →
          (∀ x, w_i x ≤ C_p / (r : ℝ) ^ 3) →
          (∀ x ∈ closedCube c (6 * K₀ * r), g_out x = 0) →
          |a| * √(criticalA r) ≤ 1 →
          let S_i : (Site → Bool) → ℝ := fun σ => ∑ x ∈ closedCube c r, w_i x * spin (σ x)
          |gibbsCov (fun u v : Λ => coupling β u.1 v.1)
              (fun u : Λ => g_out u.1 + a * w_i u.1)
              (fun ξ => edgeSpin e (extend Λ ξ))
              (fun ξ => S_i (extend Λ ξ))| ≤
            C_cov * √(criticalA r) * bondNorm (r : ℝ) := by
  obtain ⟨c₀_own, C_own, hc₀, hC_own, hev⟩ := lem_A_11_order_own h hK₀ hCp
  refine ⟨c₀_own, C_own + C_own ^ 2, hc₀, by nlinarith, ?_⟩
  filter_upwards [hev] with β hown
  intro N Λ c r w_i g_out e a hr1 h12Kr_N hU1_Λ he_in hw_nn hw_supp hw_dens hg_out0 ha_le S_i
  let U := closedCube c (6 * K₀ * r)
  let b_e : ℝ := couplingMean (coupling β) (edgeSpin e)
  have hU_Λ : U ⊆ Λ :=
    (AppA1Local261GProof.closedCube_mono c (Nat.le_succ _)).trans hU1_Λ
  have hnb_U : ∀ x ∈ U, neighbours x ⊆ Λ := fun x hx =>
    (closedCube_neighbours_subset c (6 * K₀ * r) hx).trans hU1_Λ
  have hcr_U : closedCube c r ⊆ U := AppA1Local261GProof.closedCube_mono c (by nlinarith)
  have he_U : e.1 ∈ U ∧ e.1 + Pi.single e.2 1 ∈ U := by
    obtain ⟨h1, h2⟩ := edge_endpoints_mem_closedCube e hr1
    have hsub : closedCube e.1 r ⊆ U := by
      refine closedCube_subset_of_supDist ?_
      have := (mem_closedCube_iff_supDist c e.1 (5 * K₀ * r + 1)).mp he_in
      nlinarith
    exact ⟨hsub h1, hsub h2⟩
  -- Express expectation on `Λ` under `g_out + a * w_i` as conditional expectation over `η : {u : Λ // u.1 ∉ U} → Bool`:
  let p : Λ → Prop := fun u => u.1 ∈ U
  let emb : U ≃ {u : Λ // p u} :=
    { toFun := fun q => ⟨⟨q.1, hU_Λ q.2⟩, q.2⟩
      invFun := fun u => ⟨u.1.1, u.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hJ_symm : ∀ u v : Λ, coupling β u.1 v.1 = coupling β v.1 u.1 := fun u v => by
    unfold coupling
    have hadj : Adjacent u.1 v.1 ↔ Adjacent v.1 u.1 := by
      unfold Adjacent
      rw [show (∑ i : Fin 3, |u.1 i - v.1 i|) = ∑ i : Fin 3, |v.1 i - u.1 i| from
        Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _]
    exact if_congr hadj rfl rfl
  let τ_out (η : {u : Λ // ¬ p u} → Bool) : Site → Bool :=
    fun y => if hy : y ∈ Λ then (if hp : y ∈ U then true else η ⟨⟨y, hy⟩, hp⟩) else true
  -- Any observable `Ψ` depending only on `U` with `|ν_a Ψ| ≤ B` for all `τ_ext` has `|boxExpect β Λ (g_out + a * w_i) Ψ| ≤ B`:
  have hcond_bound : ∀ (Ψ : (Site → Bool) → ℝ) {B : ℝ},
      (∀ τ₁ τ₂ : Site → Bool, (∀ x ∈ U, τ₁ x = τ₂ x) → Ψ τ₁ = Ψ τ₂) →
      (∀ τ_ext : Site → Bool,
        |boxExpect β U (fun x => boundaryField β U (fun y => spin (τ_ext y)) x + a * w_i x) Ψ| ≤ B) →
      |gibbsMean (fun u v : Λ => coupling β u.1 v.1)
        (fun u : Λ => g_out u.1 + a * w_i u.1)
        (fun ξ => Ψ (extend Λ ξ))| ≤ B := by
    intro Ψ B hΨ_dep hB
    let F_in : ({u : Λ // p u} → Bool) → ℝ :=
      fun ζ => Ψ (fun x => if hx : x ∈ U then ζ (emb ⟨x, hx⟩) else true)
    have hΨ_eq : ∀ ξ : Λ → Bool, Ψ (extend Λ ξ) = F_in (fun u => ξ u.1) := fun ξ =>
      hΨ_dep _ _ fun x hx => by
        have hxΛ : x ∈ Λ := hU_Λ hx
        dsimp [F_in, emb]; simp [extend, hx, hxΛ]
    have hind_eq : ∀ (η : {u : Λ // ¬ p u} → Bool) (q : U),
        boundaryField β U (fun y => spin (τ_out η y)) q.1 + a * w_i q.1 =
        inducedField p (fun u v : Λ => coupling β u.1 v.1)
          (fun u : Λ => g_out u.1 + a * w_i u.1) η (emb q) := by
      intro η q
      unfold inducedField boundaryField
      simp only [emb, Equiv.coe_fn_mk]
      rw [hg_out0 q.1 q.2, zero_add, add_comm (a * w_i q.1), Finset.mul_sum]
      congr 1
      have h1 : (∑ v : {u : Λ // ¬ p u}, coupling β q.1 v.1.1 * spin (η v)) =
          ∑ v ∈ Finset.univ.filter (fun v : {u : Λ // ¬ p u} => Adjacent q.1 v.1.1),
            β * spin (η v) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ => ?_
        unfold coupling; split_ifs <;> ring
      rw [h1]
      refine Finset.sum_bij
        (fun (y : Site) (hy : y ∈ neighbours q.1 \ U) =>
          have hyΛ : y ∈ Λ := hnb_U q.1 q.2 (Finset.mem_sdiff.mp hy).1
          (⟨⟨y, hyΛ⟩, (Finset.mem_sdiff.mp hy).2⟩ : {u : Λ // ¬ p u}))
        (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (AppA1Local261GProof.mem_neighbours_iff_adjacent q.1 y).mp (Finset.mem_sdiff.mp hy).1⟩)
        (fun y₁ _ y₂ _ heq => congrArg (fun v => v.1.1) heq)
        (fun v hv => ⟨v.1.1, Finset.mem_sdiff.mpr
          ⟨(AppA1Local261GProof.mem_neighbours_iff_adjacent q.1 v.1.1).mpr
            (Finset.mem_filter.mp hv).2, v.2⟩, rfl⟩)
        (fun y hy => by
          obtain ⟨hy_nb, hy_notU⟩ := Finset.mem_sdiff.mp hy
          have hyΛ : y ∈ Λ := hnb_U q.1 q.2 hy_nb
          dsimp [τ_out]; simp [hyΛ, hy_notU])
    have hcond_η : ∀ η : {u : Λ // ¬ p u} → Bool,
        |gibbsMean (fun u v : {u : Λ // p u} => coupling β u.1.1 v.1.1)
          (inducedField p (fun u v : Λ => coupling β u.1 v.1)
            (fun u : Λ => g_out u.1 + a * w_i u.1) η) F_in| ≤ B := by
      intro η
      have hrel := gibbsMean_relabel emb
        (fun q₁ q₂ : U => coupling β q₁.1 q₂.1)
        (fun u v : {u : Λ // p u} => coupling β u.1.1 v.1.1)
        (fun q : U => boundaryField β U (fun y => spin (τ_out η y)) q.1 + a * w_i q.1)
        (inducedField p (fun u v : Λ => coupling β u.1 v.1)
          (fun u : Λ => g_out u.1 + a * w_i u.1) η)
        (fun _ _ => rfl) (hind_eq η) F_in
      rw [← hrel]
      have heq_box :
          gibbsMean (fun q₁ q₂ : U => coupling β q₁.1 q₂.1)
            (fun q : U => boundaryField β U (fun y => spin (τ_out η y)) q.1 + a * w_i q.1)
            (fun ζ => F_in fun w => ζ (emb.symm w)) =
          boxExpect β U (fun x => boundaryField β U (fun y => spin (τ_out η y)) x + a * w_i x) Ψ := by
        unfold boxExpect; rfl
      rw [heq_box]
      exact hB (τ_out η)
    simp_rw [hΨ_eq]
    rw [abs_le]
    exact ⟨le_gibbsMean_of_conditional p _ hJ_symm _ F_in (-B) fun η => (abs_le.mp (hcond_η η)).1,
      gibbsMean_le_of_conditional p _ hJ_symm _ F_in B fun η => (abs_le.mp (hcond_η η)).2⟩
  -- Rewrite `gibbsCov (edgeSpin e) S_i = gibbsCov (edgeSpin e - b_e) S_i` and apply the 3 bounds:
  have hcov_shift :
      gibbsCov (fun u v : Λ => coupling β u.1 v.1) (fun u : Λ => g_out u.1 + a * w_i u.1)
        (fun ξ => edgeSpin e (extend Λ ξ)) (fun ξ => S_i (extend Λ ξ)) =
      gibbsMean (fun u v : Λ => coupling β u.1 v.1) (fun u : Λ => g_out u.1 + a * w_i u.1)
        (fun ξ => (edgeSpin e (extend Λ ξ) - b_e) * S_i (extend Λ ξ)) -
      gibbsMean (fun u v : Λ => coupling β u.1 v.1) (fun u : Λ => g_out u.1 + a * w_i u.1)
        (fun ξ => edgeSpin e (extend Λ ξ) - b_e) *
      gibbsMean (fun u v : Λ => coupling β u.1 v.1) (fun u : Λ => g_out u.1 + a * w_i u.1)
        (fun ξ => S_i (extend Λ ξ)) := by
    unfold gibbsCov gibbsMean
    have hZ := (partitionFn_pos (fun u v : Λ => coupling β u.1 v.1)
      (fun u : Λ => g_out u.1 + a * w_i u.1)).ne'
    have hsum_Z : ∑ ξ : Λ → Bool, weight (fun u v : Λ => coupling β u.1 v.1)
        (fun u : Λ => g_out u.1 + a * w_i u.1) ξ =
        partitionFn (fun u v : Λ => coupling β u.1 v.1)
          (fun u : Λ => g_out u.1 + a * w_i u.1) := rfl
    have h1 : (∑ ξ : Λ → Bool, weight (fun u v : Λ => coupling β u.1 v.1)
        (fun u : Λ => g_out u.1 + a * w_i u.1) ξ *
          ((edgeSpin e (extend Λ ξ) - b_e) * S_i (extend Λ ξ))) =
        (∑ ξ : Λ → Bool, weight (fun u v : Λ => coupling β u.1 v.1)
          (fun u : Λ => g_out u.1 + a * w_i u.1) ξ *
            (edgeSpin e (extend Λ ξ) * S_i (extend Λ ξ))) -
        b_e * (∑ ξ : Λ → Bool, weight (fun u v : Λ => coupling β u.1 v.1)
          (fun u : Λ => g_out u.1 + a * w_i u.1) ξ * S_i (extend Λ ξ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have h2 : (∑ ξ : Λ → Bool, weight (fun u v : Λ => coupling β u.1 v.1)
        (fun u : Λ => g_out u.1 + a * w_i u.1) ξ * (edgeSpin e (extend Λ ξ) - b_e)) =
        (∑ ξ : Λ → Bool, weight (fun u v : Λ => coupling β u.1 v.1)
          (fun u : Λ => g_out u.1 + a * w_i u.1) ξ * edgeSpin e (extend Λ ξ)) -
        b_e * partitionFn (fun u v : Λ => coupling β u.1 v.1)
          (fun u : Λ => g_out u.1 + a * w_i u.1) := by
      rw [← hsum_Z, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, h2]
    field_simp [hZ]; ring
  rw [hcov_shift]
  have hb1 : |gibbsMean (fun u v : Λ => coupling β u.1 v.1) (fun u : Λ => g_out u.1 + a * w_i u.1)
      (fun ξ => S_i (extend Λ ξ))| ≤ C_own * √(criticalA r) :=
    hcond_bound S_i
      (fun τ₁ τ₂ hEq => Finset.sum_congr rfl fun x hx => by rw [hEq x (hcr_U hx)])
      (fun τ_ext => (hown c r w_i τ_ext e a hr1 h12Kr_N he_in hw_nn hw_supp hw_dens ha_le).1)
  have hb2 : |gibbsMean (fun u v : Λ => coupling β u.1 v.1) (fun u : Λ => g_out u.1 + a * w_i u.1)
      (fun ξ => edgeSpin e (extend Λ ξ) - b_e)| ≤ C_own * bondNorm (r : ℝ) :=
    hcond_bound (fun σ => edgeSpin e σ - b_e)
      (fun τ₁ τ₂ hEq => by unfold edgeSpin; rw [hEq e.1 he_U.1, hEq _ he_U.2])
      (fun τ_ext => (hown c r w_i τ_ext e a hr1 h12Kr_N he_in hw_nn hw_supp hw_dens ha_le).2.1)
  have hb3 : |gibbsMean (fun u v : Λ => coupling β u.1 v.1) (fun u : Λ => g_out u.1 + a * w_i u.1)
      (fun ξ => (edgeSpin e (extend Λ ξ) - b_e) * S_i (extend Λ ξ))| ≤
      C_own * √(criticalA r) * bondNorm (r : ℝ) :=
    hcond_bound (fun σ => (edgeSpin e σ - b_e) * S_i σ)
      (fun τ₁ τ₂ hEq => by
        unfold edgeSpin; rw [hEq e.1 he_U.1, hEq _ he_U.2]
        congr 1; exact Finset.sum_congr rfl fun x hx => by rw [hEq x (hcr_U hx)])
      (fun τ_ext => (hown c r w_i τ_ext e a hr1 h12Kr_N he_in hw_nn hw_supp hw_dens ha_le).2.2)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  calc |gibbsMean _ _ (fun ξ => (edgeSpin e (extend Λ ξ) - b_e) * S_i (extend Λ ξ))| +
        |gibbsMean _ _ (fun ξ => edgeSpin e (extend Λ ξ) - b_e)| *
        |gibbsMean _ _ (fun ξ => S_i (extend Λ ξ))|
      ≤ C_own * √(criticalA r) * bondNorm (r : ℝ) +
        (C_own * bondNorm (r : ℝ)) * (C_own * √(criticalA r)) :=
        add_le_add hb3 (mul_le_mul hb2 hb1 (abs_nonneg _)
          (mul_nonneg (zero_le_one.trans hC_own)
            (h.critical.bondNorm_pos (r : ℝ) (by exact_mod_cast hr1)).le))
    _ = (C_own + C_own ^ 2) * √(criticalA r) * bondNorm (r : ℝ) := by ring

/-! ### 5. Shared `J`-Interval Setting, Islands, Cells, and Proposition A.12 (`order:block`) -/

/-- Lift an `𝓝[>] criticalCoupling` property uniformly to `[criticalCoupling + t, criticalCoupling + 2 * t]`
for all sufficiently small `t > 0`. -/
lemma eventually_Icc_of_nhdsWithin {P : ℝ → Prop}
    (hP : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, P β) :
    ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ),
      ∀ β ∈ Icc (criticalCoupling + t) (criticalCoupling + 2 * t), P β := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hP ⊢
  obtain ⟨ε, hε, hball⟩ := hP
  refine ⟨ε / 3, by positivity, fun t ht_dist ht_pos β hβ => ?_⟩
  have ht0 : 0 < t := ht_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos ht0] at ht_dist
  refine hball ?_ (show criticalCoupling < β by linarith [hβ.1])
  rw [Real.dist_eq, abs_of_pos (by linarith [hβ.1])]
  linarith [hβ.2]

private lemma mvt_le_of_deriv_le {f f' B B' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hB : ∀ x ∈ Icc a b, HasDerivAt B (B' x) x)
    (hfa : f a ≤ B a)
    (hle : ∀ x ∈ Icc a b, f' x ≤ B' x) :
    f b ≤ B b :=
  image_le_of_deriv_right_le_deriv_boundary
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    hfa
    (fun x hx => (hB x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hB x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (fun x hx => hle x (Ico_subset_Icc_self hx))
    ⟨hab, le_rfl⟩

private lemma mvt_sub_le {f f' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hle : ∀ x ∈ Icc a b, f' x ≤ M) :
    f b - f a ≤ M * (b - a) := by
  have h1 := mvt_le_of_deriv_le hab hf
    (B := fun x => f a + M * (x - a)) (B' := fun _ => M)
    (fun x _ => by
      have hd := (hasDerivAt_const x (f a)).add (((hasDerivAt_id x).sub_const a).const_mul M)
      exact hd.congr_deriv (by ring))
    (by ring_nf; exact le_rfl)
    hle
  linarith

private lemma mvt_le_sub {f f' : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hge : ∀ x ∈ Icc a b, m ≤ f' x) :
    m * (b - a) ≤ f b - f a := by
  have h1 := mvt_sub_le (f := fun x => -f x) (f' := fun x => -f' x) (M := -m) hab
    (fun x hx => (hf x hx).neg) (fun x hx => neg_le_neg (hge x hx))
  linarith

private lemma mvt_abs_sub_le {f f' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hbnd : ∀ x ∈ Icc a b, |f' x| ≤ M) :
    |f b - f a| ≤ M * (b - a) := by
  rw [abs_le]
  refine ⟨?_, mvt_sub_le hab hf fun x hx => (abs_le.mp (hbnd x hx)).2⟩
  have h1 := mvt_le_sub hab hf (m := -M) fun x hx => (abs_le.mp (hbnd x hx)).1
  linarith

/-- **Plus-box covariance monotonicity (`U ⊆ W` with `neighbours U ⊆ W`):**
freezing `W \ U` to `+1` corresponds to raising a nonnegative field on `W \ U` to `+∞`, so by
`ghs_cov_antitone_field`, `plusBoxCov β U x y ≤ plusBoxCov β W x y`. -/
lemma plusBoxCov_mono {β : ℝ} (hβ : 0 ≤ β) {U W : Finset Site}
    (hUW : U ⊆ W) (hnb : ∀ q ∈ U, neighbours q ⊆ W)
    {x y : Site} (hx : x ∈ U) (hy : y ∈ U) :
    plusBoxCov β U x y ≤ plusBoxCov β W x y := by
  classical
  let p : W → Prop := fun a => a.1 ∈ U
  let J_W : W → W → ℝ := fun a b => coupling β a.1 b.1
  let g_0 : W → ℝ := fun a => boundaryField β W (fun _ => 1) a.1
  let h_M (M : ℝ) : W → ℝ := fun a => if a.1 ∈ U then 0 else M
  have hJW_symm : ∀ a b : W, J_W a b = J_W b a := fun a b => by
    dsimp [J_W]; unfold coupling
    have hadj : Adjacent a.1 b.1 ↔ Adjacent b.1 a.1 := by
      unfold Adjacent
      rw [show (∑ i : Fin 3, |a.1 i - b.1 i|) = ∑ i : Fin 3, |b.1 i - a.1 i| from
        Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _]
    exact if_congr hadj rfl rfl
  have hJW_nn : ∀ a b : W, 0 ≤ J_W a b := fun a b => by
    dsimp [J_W]; unfold coupling; split_ifs; exact hβ; exact le_rfl
  have hg0_nn : ∀ a : W, 0 ≤ g_0 a := fun a => by
    dsimp [g_0]; unfold boundaryField
    exact mul_nonneg hβ (Finset.sum_nonneg fun _ _ => zero_le_one)
  let emb : U ≃ {a : W // p a} :=
    { toFun := fun q => ⟨⟨q.1, hUW q.2⟩, q.2⟩
      invFun := fun a => ⟨a.1.1, a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let η_t : {v : W // ¬ p v} → Bool := fun _ => true
  have hind_t : ∀ q : U,
      boundaryField β U (fun _ => 1) q.1 = inducedField p J_W g_0 η_t (emb q) := by
    intro q
    unfold inducedField boundaryField
    have hg0_q : g_0 ⟨q.1, hUW q.2⟩ = 0 := by
      dsimp [g_0]; unfold boundaryField
      rw [Finset.sdiff_eq_empty_iff_subset.mpr (hnb q.1 q.2), Finset.sum_empty, mul_zero]
    simp only [emb, Equiv.coe_fn_mk, hg0_q, zero_add, η_t, spin, ↓reduceIte, mul_one]
    rw [Finset.mul_sum]
    have h1 : (∑ v : {v : W // ¬ p v}, J_W ⟨q.1, hUW q.2⟩ v.1) =
        ∑ v ∈ Finset.univ.filter (fun v : {v : W // ¬ p v} => Adjacent q.1 v.1.1), β := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp [J_W]; unfold coupling; split_ifs <;> rfl
    rw [h1]
    refine Finset.sum_bij
      (fun (z : Site) (hz : z ∈ neighbours q.1 \ U) =>
        (⟨⟨z, hnb q.1 q.2 (Finset.mem_sdiff.mp hz).1⟩, (Finset.mem_sdiff.mp hz).2⟩ :
          {v : W // ¬ p v}))
      (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (AppA1Local261GProof.mem_neighbours_iff_adjacent q.1 z).mp (Finset.mem_sdiff.mp hz).1⟩)
      (fun z₁ _ z₂ _ hEq => congrArg (fun v => v.1.1) hEq)
      (fun v hv => ⟨v.1.1, Finset.mem_sdiff.mpr
        ⟨(AppA1Local261GProof.mem_neighbours_iff_adjacent q.1 v.1.1).mpr
          (Finset.mem_filter.mp hv).2, v.2⟩, rfl⟩)
      (fun _ _ => by ring)
  -- Show `gibbsMean J_W (g_0 + h_M M)` converges to `gibbsMean J_U (boundaryField β U 1)` as `M → ∞`:
  have hlim_mean : ∀ (F_U : (U → Bool) → ℝ),
      Tendsto (fun M : ℝ =>
        gibbsMean J_W (fun a => g_0 a + h_M M a)
          (fun σ => F_U (fun q => σ ⟨q.1, hUW q.2⟩)))
        atTop
        (𝓝 (gibbsMean (fun a b : U => coupling β a.1 b.1)
          (fun a : U => boundaryField β U (fun _ => 1) a.1) F_U)) := by
    intro F_U
    let k : ℝ := (Fintype.card {v : W // ¬ p v} : ℝ)
    have hnum_split : ∀ (G_U : (U → Bool) → ℝ) (M : ℝ),
        (∑ σ : W → Bool, weight J_W (fun a => g_0 a + h_M M a) σ *
          G_U (fun q => σ ⟨q.1, hUW q.2⟩)) * Real.exp (-(M * k)) =
        ∑ η : {v : W // ¬ p v} → Bool,
          (outerWeight p J_W g_0 η *
            (∑ ξ : {v : W // p v} → Bool,
              weight (fun u v : {v : W // p v} => J_W u.1 v.1) (inducedField p J_W g_0 η) ξ *
                G_U (fun q => ξ (emb q)))) *
          Real.exp (M * ∑ u : {v : W // ¬ p v}, (spin (η u) - 1)) := by
      intro G_U M
      let G_in : ({v : W // p v} → Bool) → ℝ := fun ξ => G_U (fun q => ξ (emb q))
      have hsp := sum_weight_split p J_W hJW_symm (fun a => g_0 a + h_M M a) G_in (fun _ => 1)
      simp only [mul_one, one_mul] at hsp
      have hobs_eq : (∑ σ : W → Bool, weight J_W (fun a => g_0 a + h_M M a) σ *
          G_U (fun q => σ ⟨q.1, hUW q.2⟩)) =
        (∑ σ : W → Bool, weight J_W (fun a => g_0 a + h_M M a) σ * G_in (fun v => σ v.1)) := rfl
      rw [hobs_eq, hsp, Finset.sum_mul]
      refine Finset.sum_congr rfl fun η _ => ?_
      have hind_eq : inducedField p J_W (fun a => g_0 a + h_M M a) η =
          inducedField p J_W g_0 η := by
        funext u; unfold inducedField; dsimp [h_M]
        have hu : u.1.1 ∈ U := u.2
        rw [if_pos hu, add_zero]
      have hout_eq :
          outerWeight p J_W (fun a => g_0 a + h_M M a) η * Real.exp (-(M * k)) =
          outerWeight p J_W g_0 η * Real.exp (M * ∑ u : {v : W // ¬ p v}, (spin (η u) - 1)) := by
        unfold outerWeight
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        have h1 : ∀ u : {v : W // ¬ p v}, h_M M u.1 = M := fun u => by
          dsimp [h_M]; exact if_neg u.2
        simp_rw [h1]
        have hk_eq : k = ∑ _u : {v : W // ¬ p v}, (1 : ℝ) := by
          dsimp [k]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        rw [hk_eq]
        have hsum_out :
            (∑ u : {v : W // ¬ p v}, (g_0 u.1 + M) * spin (η u)) + -(M * ∑ _u : {v : W // ¬ p v}, (1 : ℝ)) =
            (∑ u : {v : W // ¬ p v}, g_0 u.1 * spin (η u)) +
            M * ∑ u : {v : W // ¬ p v}, (spin (η u) - 1) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        linarith [hsum_out]
      rw [hind_eq]
      calc (outerWeight p J_W (fun a => g_0 a + h_M M a) η *
              ∑ ξ, weight (fun u v : {v : W // p v} => J_W u.1 v.1)
                (inducedField p J_W g_0 η) ξ * G_in ξ) * Real.exp (-(M * k))
          = (outerWeight p J_W (fun a => g_0 a + h_M M a) η * Real.exp (-(M * k))) *
              ∑ ξ, weight (fun u v : {v : W // p v} => J_W u.1 v.1)
                (inducedField p J_W g_0 η) ξ * G_in ξ := by ring
        _ = _ := by rw [hout_eq]; ring
    have hexp_lim : ∀ η : {v : W // ¬ p v} → Bool,
        Tendsto (fun M : ℝ => Real.exp (M * ∑ u : {v : W // ¬ p v}, (spin (η u) - 1)))
          atTop (𝓝 (if η = η_t then 1 else 0)) := by
      intro η
      by_cases hη : η = η_t
      · subst hη
        simp only [↓reduceIte, η_t, spin, sub_self, Finset.sum_const_zero, mul_zero, Real.exp_zero]
        exact tendsto_const_nhds
      · simp only [hη, ↓reduceIte]
        have hex_f : ∃ u₀ : {v : W // ¬ p v}, η u₀ = false := by
          by_contra hall
          push Not at hall
          apply hη; funext u
          cases hval : η u
          · exact absurd hval (hall u)
          · rfl
        obtain ⟨u₀, hu₀⟩ := hex_f
        have hc_le : (∑ u : {v : W // ¬ p v}, (spin (η u) - 1)) ≤ -2 := by
          have h1 : (2 : ℝ) ≤ ∑ u : {v : W // ¬ p v}, (1 - spin (η u)) := by
            have h0 : 1 - spin (η u₀) = 2 := by rw [hu₀]; norm_num [spin]
            rw [← h0]
            exact Finset.single_le_sum (f := fun u : {v : W // ¬ p v} => 1 - spin (η u))
              (fun u _ => by cases η u <;> norm_num [spin]) (Finset.mem_univ u₀)
          have h2 : (∑ u : {v : W // ¬ p v}, (spin (η u) - 1)) =
              -(∑ u : {v : W // ¬ p v}, (1 - spin (η u))) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
          linarith
        have hinv_zero : Tendsto (fun M : ℝ => (1 + M)⁻¹) atTop (𝓝 0) :=
          Metric.tendsto_atTop.mpr fun ε hε => ⟨1 / ε, fun M hM => by
            have hM0 : 0 ≤ M := le_trans (by positivity) hM
            rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr (by linarith)), inv_eq_one_div,
              div_lt_iff₀ (by linarith)]
            have h1 : 1 ≤ ε * M := (div_le_iff₀' hε).mp hM
            linarith⟩
        refine squeeze_zero' (Eventually.of_forall fun _ => (Real.exp_pos _).le) ?_ hinv_zero
        filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with M hM0
        have hMc : M * (∑ u : {v : W // ¬ p v}, (spin (η u) - 1)) ≤ -M := by nlinarith
        calc Real.exp (M * ∑ u : {v : W // ¬ p v}, (spin (η u) - 1))
            ≤ Real.exp (-M) := Real.exp_le_exp.mpr hMc
          _ = (Real.exp M)⁻¹ := Real.exp_neg M
          _ ≤ (1 + M)⁻¹ := inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp M])
    have hsum_lim : ∀ (G_U : (U → Bool) → ℝ),
        Tendsto (fun M : ℝ =>
          (∑ σ : W → Bool, weight J_W (fun a => g_0 a + h_M M a) σ *
            G_U (fun q => σ ⟨q.1, hUW q.2⟩)) * Real.exp (-(M * k)))
          atTop
          (𝓝 (outerWeight p J_W g_0 η_t *
            ∑ ξ : {v : W // p v} → Bool,
              weight (fun u v : {v : W // p v} => J_W u.1 v.1) (inducedField p J_W g_0 η_t) ξ *
                G_U (fun q => ξ (emb q)))) := by
      intro G_U
      simp_rw [hnum_split G_U]
      have ht := tendsto_finset_sum Finset.univ fun η _ =>
        (hexp_lim η).const_mul
          (outerWeight p J_W g_0 η *
            ∑ ξ : {v : W // p v} → Bool,
              weight (fun u v : {v : W // p v} => J_W u.1 v.1) (inducedField p J_W g_0 η) ξ *
                G_U (fun q => ξ (emb q)))
      have hlim_eq :
          (outerWeight p J_W g_0 η_t *
            ∑ ξ : {v : W // p v} → Bool,
              weight (fun u v : {v : W // p v} => J_W u.1 v.1) (inducedField p J_W g_0 η_t) ξ *
                G_U (fun q => ξ (emb q))) =
          ∑ η : {v : W // ¬ p v} → Bool,
            (outerWeight p J_W g_0 η *
              ∑ ξ : {v : W // p v} → Bool,
                weight (fun u v : {v : W // p v} => J_W u.1 v.1) (inducedField p J_W g_0 η) ξ *
                  G_U (fun q => ξ (emb q))) *
              (if η = η_t then 1 else 0) := by
        symm
        rw [Finset.sum_eq_single η_t
          (fun η _ hne => by simp [hne])
          (fun h0 => absurd (Finset.mem_univ _) h0)]
        simp
      rw [hlim_eq]
      exact ht
    have hout_pos : 0 < outerWeight p J_W g_0 η_t := Real.exp_pos _
    have hZ_in_pos : 0 < ∑ ξ : {v : W // p v} → Bool,
        weight (fun u v : {v : W // p v} => J_W u.1 v.1) (inducedField p J_W g_0 η_t) ξ * 1 :=
      Finset.sum_pos (fun ξ _ => by rw [mul_one]; exact weight_pos _ _ ξ) Finset.univ_nonempty
    have hquot := (hsum_lim F_U).div (hsum_lim (fun _ => 1))
      (mul_pos hout_pos hZ_in_pos).ne'
    change Tendsto
        (fun M : ℝ =>
          ((∑ σ : W → Bool, weight J_W (fun a => g_0 a + h_M M a) σ *
              F_U (fun q => σ ⟨q.1, hUW q.2⟩)) * Real.exp (-(M * k))) /
          ((∑ σ : W → Bool, weight J_W (fun a => g_0 a + h_M M a) σ * 1) *
              Real.exp (-(M * k))))
        atTop _ at hquot
    have hfun_eq :
        (fun M : ℝ =>
          ((∑ σ : W → Bool, weight J_W (fun a => g_0 a + h_M M a) σ *
              F_U (fun q => σ ⟨q.1, hUW q.2⟩)) * Real.exp (-(M * k))) /
          ((∑ σ : W → Bool, weight J_W (fun a => g_0 a + h_M M a) σ * 1) *
              Real.exp (-(M * k)))) =
        (fun M : ℝ =>
          gibbsMean J_W (fun a => g_0 a + h_M M a)
            (fun σ => F_U (fun q => σ ⟨q.1, hUW q.2⟩))) := by
      funext M
      rw [mul_div_mul_right _ _ (Real.exp_pos _).ne']
      simp only [mul_one]; rfl
    rw [hfun_eq, mul_div_mul_left _ _ hout_pos.ne'] at hquot
    have hrel := gibbsMean_relabel emb
      (fun a b : U => coupling β a.1 b.1)
      (fun u v : {v : W // p v} => J_W u.1 v.1)
      (fun a : U => boundaryField β U (fun _ => 1) a.1)
      (inducedField p J_W g_0 η_t)
      (fun _ _ => rfl) hind_t
      (fun ξ => F_U (fun q => ξ (emb q)))
    have hrel' :
        (∑ ξ : {v : W // p v} → Bool,
          weight (fun u v : {v : W // p v} => J_W u.1 v.1) (inducedField p J_W g_0 η_t) ξ *
            F_U (fun q => ξ (emb q))) /
        (∑ ξ : {v : W // p v} → Bool,
          weight (fun u v : {v : W // p v} => J_W u.1 v.1) (inducedField p J_W g_0 η_t) ξ * 1) =
        gibbsMean (fun a b : U => coupling β a.1 b.1)
          (fun a : U => boundaryField β U (fun _ => 1) a.1) F_U := by
      simp only [mul_one]
      change gibbsMean (fun u v : {v : W // p v} => J_W u.1 v.1) (inducedField p J_W g_0 η_t)
          (fun ξ => F_U (fun q => ξ (emb q))) = _
      rw [← hrel]
      congr 1
    rwa [hrel'] at hquot
  have hcov_lim :
      Tendsto (fun M : ℝ =>
        gibbsCov J_W (fun a => g_0 a + h_M M a)
          (fun σ => spin (σ ⟨x, hUW hx⟩)) (fun σ => spin (σ ⟨y, hUW hy⟩)))
        atTop (𝓝 (plusBoxCov β U x y)) := by
    have h1 := hlim_mean (fun ξ => spin (ξ ⟨x, hx⟩) * spin (ξ ⟨y, hy⟩))
    have h2 := hlim_mean (fun ξ => spin (ξ ⟨x, hx⟩))
    have h3 := hlim_mean (fun ξ => spin (ξ ⟨y, hy⟩))
    have hsub := h1.sub (h2.mul h3)
    have htarget :
        gibbsMean (fun a b : U => coupling β a.1 b.1)
          (fun a : U => boundaryField β U (fun _ => 1) a.1)
          (fun ξ => spin (ξ ⟨x, hx⟩) * spin (ξ ⟨y, hy⟩)) -
        gibbsMean (fun a b : U => coupling β a.1 b.1)
          (fun a : U => boundaryField β U (fun _ => 1) a.1) (fun ξ => spin (ξ ⟨x, hx⟩)) *
        gibbsMean (fun a b : U => coupling β a.1 b.1)
          (fun a : U => boundaryField β U (fun _ => 1) a.1) (fun ξ => spin (ξ ⟨y, hy⟩)) =
        plusBoxCov β U x y := by
      unfold plusBoxCov plusBoxExpect boxExpect
      simp [extend, hx, hy]
    rw [htarget] at hsub
    exact hsub
  refine le_of_tendsto hcov_lim ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with M hM0
  have hghs := ghs_cov_antitone_field J_W hJW_nn g_0 (h_M M) hg0_nn
    (fun a => by dsimp [h_M]; split_ifs <;> linarith) ⟨x, hUW hx⟩ ⟨y, hUW hy⟩
  have hrhs : gibbsCov J_W g_0 (fun σ => spin (σ ⟨x, hUW hx⟩)) (fun σ => spin (σ ⟨y, hUW hy⟩)) =
      plusBoxCov β W x y := by
    unfold plusBoxCov plusBoxExpect boxExpect gibbsCov
    simp [extend, hUW hx, hUW hy, J_W, g_0]
  rwa [hrhs] at hghs

/-- **Section A.2 Fact (b) finite-box covariance bound (`plusBoxCov β Λ x y ≤ truncPair β x y`):** -/
theorem plusBoxCov_le_truncPair {β : ℝ} (hβ : 0 ≤ β)
    (hplus : Tendsto (fun n : ℕ => plusBoxLaw β (cube n) 0) atTop (𝓝 (plusState β)))
    (htrans : ∀ z : Site,
      (plusState β : Measure (Site → Bool)).map (fun σ y => σ (y + z)) =
        (plusState β : Measure (Site → Bool)))
    (Λ : Finset Site) {x y : Site} (hx : x ∈ Λ) (hy : y ∈ Λ) :
    plusBoxCov β Λ x y ≤ truncPair β x y := by
  have hcube_eq : ∀ m : ℕ, cube m = closedCube 0 m := fun m => by unfold cube closedCube; simp
  have ht_xy : Tendsto (fun n : ℕ => plusBoxExpect β (cube n) (fun σ => spin (σ x) * spin (σ y)))
      atTop (𝓝 (plusPair β x y)) := by
    have ht := tendsto_integral_of_bounded (F := fun σ => spin (σ x) * spin (σ y)) hplus
      ((continuous_spin_at x).mul (continuous_spin_at y))
      (fun σ => by rw [abs_mul, abs_spin_eq_one, abs_spin_eq_one, mul_one])
    simp_rw [integral_plusBoxLaw_eq] at ht
    exact ht
  have ht_x : Tendsto (fun n : ℕ => plusBoxExpect β (cube n) (fun σ => spin (σ x)))
      atTop (𝓝 (spontMag β)) := by
    have ht := tendsto_integral_of_bounded hplus (continuous_spin_at x)
      (fun σ => by rw [abs_spin_eq_one])
    simp_rw [integral_plusBoxLaw_eq] at ht
    have hm : (∫ σ, spin (σ x) ∂(plusState β : Measure (Site → Bool))) = spontMag β :=
      plusExpect_spin_eq_spontMag htrans x
    rwa [hm] at ht
  have ht_y : Tendsto (fun n : ℕ => plusBoxExpect β (cube n) (fun σ => spin (σ y)))
      atTop (𝓝 (spontMag β)) := by
    have ht := tendsto_integral_of_bounded hplus (continuous_spin_at y)
      (fun σ => by rw [abs_spin_eq_one])
    simp_rw [integral_plusBoxLaw_eq] at ht
    have hm : (∫ σ, spin (σ y) ∂(plusState β : Measure (Site → Bool))) = spontMag β :=
      plusExpect_spin_eq_spontMag htrans y
    rwa [hm] at ht
  have ht_cov : Tendsto (fun n : ℕ => plusBoxCov β (cube n) x y) atTop (𝓝 (truncPair β x y)) := by
    have h1 := ht_xy.sub (ht_x.mul ht_y)
    unfold truncPair
    rw [sq]
    exact h1
  let N₀ : ℕ := Λ.sup supNorm + 2
  refine ge_of_tendsto ht_cov ?_
  filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
  have hΛ_sub1 : Λ ⊆ closedCube 0 (n - 1) := by
    intro q hq
    refine (mem_closedCube_iff_supDist 0 q (n - 1)).mpr ?_
    have hle : supNorm q ≤ Λ.sup supNorm := Finset.le_sup hq
    have hd : supDist q 0 = supNorm q := by simp [supDist]
    omega
  have hΛ_sub : Λ ⊆ cube n := by
    rw [hcube_eq]
    exact hΛ_sub1.trans (AppA1Local261GProof.closedCube_mono 0 (Nat.sub_le n 1))
  have hnb_n : ∀ q ∈ Λ, neighbours q ⊆ cube n := by
    intro q hq
    rw [hcube_eq]
    have h1 := closedCube_neighbours_subset 0 (n - 1) (hΛ_sub1 hq)
    rwa [show n - 1 + 1 = n by omega] at h1
  exact plusBoxCov_mono hβ hΛ_sub hnb_n hx hy

/-- **Uniform density-parameterized `truncPair` average bound (`C_U` universally quantified inside `𝓝[>] β_c`):**
for any probability weight `w` on `S` with `w y ≤ C_U / r^3` (`1 ≤ r ≤ N(β, δ)`),
`∑_{y ∈ S} w y * truncPair β x y ≤ C_tp * (1 + C_U) * criticalA r`. -/
lemma weighted_truncPair_le_of_density {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ) :
    ∃ C_tp : ℝ, 1 ≤ C_tp ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        ∀ (r : ℕ) (S : Finset Site) (w : Site → ℝ) (C_U : ℝ),
          1 ≤ r → r ≤ firstExcessScale β δ → 0 ≤ C_U →
          (∀ y, 0 ≤ w y) → (∑ y ∈ S, w y = 1) →
          (∀ y ∈ S, w y ≤ C_U / (r : ℝ) ^ 3) →
          ∀ x : Site, ∑ y ∈ S, w y * truncPair β x y ≤ C_tp * (1 + C_U) * criticalA r := by
  let pMinus : ℝ := (1 + 2 * Δ) / 2
  let pPlus : ℝ := (2 * Δ + 3 / 2) / 2
  have hpM1 : 1 < pMinus := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpM2 : pMinus < 2 * Δ := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpP1 : 2 * Δ < pPlus := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  have hpP2 : pPlus < 3 / 2 := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  obtain ⟨_, C_A, _, hC_A, _, hA_ratio⟩ :=
    h.critical.critical_pair_bounds pMinus pPlus hpM1 hpM2 hpP1 hpP2
  obtain ⟨_, C_G, _, hC_G, hG_near⟩ := h.upstream.pair_near_critical
  obtain ⟨C_LT, hC_LT, hLT_decay⟩ := h.lowtemp_decay_inv_dist
  have hA1_pos : 0 < criticalA 1 := h.critical.criticalA_pos 1
  let C_tp : ℝ := 1 + C_A / criticalA 1 + 26 * C_G * C_A + C_LT
  have hdiv_A1 : 0 < C_A / criticalA 1 := div_pos hC_A hA1_pos
  refine ⟨C_tp, by dsimp [C_tp]; linarith [hdiv_A1, mul_pos hC_G hC_A, hC_LT], ?_⟩
  filter_upwards [hG_near, hLT_decay, h.upstream.plus_trans_inv, h.upstream.truncPair_nonneg] with
    β hGβ hLTβ htrans hT_nn
  intro r S w C_U hr1 hrN hCU hw_nn hw_sum hw_dens x
  have hAr_pos : 0 < criticalA r := h.critical.criticalA_pos r
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  let S0 := S.filter fun y => supDist y x = 0
  let S1 := S.filter fun y => 1 ≤ supDist y x ∧ supDist y x < r
  let S2 := S.filter fun y => r ≤ supDist y x
  have hcov : S ⊆ S0 ∪ (S1 ∪ S2) := by
    intro y hy
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter]
    by_cases h0 : supDist y x = 0
    · exact Or.inl ⟨hy, h0⟩
    · by_cases h1 : supDist y x < r
      · exact Or.inr (Or.inl ⟨hy, by omega, h1⟩)
      · exact Or.inr (Or.inr ⟨hy, by omega⟩)
  have hsplit : ∑ y ∈ S, w y * truncPair β x y ≤
      (∑ y ∈ S0, w y * truncPair β x y) +
      (∑ y ∈ S1, w y * truncPair β x y) +
      (∑ y ∈ S2, w y * truncPair β x y) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hcov fun y _ _ =>
      mul_nonneg (hw_nn y) (hT_nn x y)).trans ?_
    have hu : ∀ A B : Finset Site,
        ∑ y ∈ A ∪ B, w y * truncPair β x y ≤
          (∑ y ∈ A, w y * truncPair β x y) + (∑ y ∈ B, w y * truncPair β x y) := by
      intro A B; rw [← Finset.sum_union_inter]
      linarith [Finset.sum_nonneg (s := A ∩ B) fun y _ => mul_nonneg (hw_nn y) (hT_nn x y)]
    linarith [hu S0 (S1 ∪ S2), hu S1 S2]
  have htrunc_le1 : ∀ u v : Site, truncPair β u v ≤ 1 := fun u v => by
    have hp1 : plusPair β u v ≤ 1 := by
      unfold plusPair plusExpect
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun σ => ?_)).trans_eq ?_
      · rw [Real.norm_eq_abs]; cases σ u <;> cases σ v <;> norm_num [spin]
      · simp [probReal_univ]
    unfold truncPair; linarith [hp1, sq_nonneg (spontMag β)]
  have hS0 : ∑ y ∈ S0, w y * truncPair β x y ≤ C_U * (C_A / criticalA 1) * criticalA r := by
    have hsub0 : S0 ⊆ {x} := by
      intro y hy
      have hd0 : supDist y x = 0 := (Finset.mem_filter.mp hy).2
      rw [Finset.mem_singleton]; funext i
      have hi : ((y - x) i).natAbs ≤ 0 :=
        (Finset.le_sup (f := fun j : Fin 3 => ((y - x) j).natAbs) (Finset.mem_univ i)).trans hd0.le
      have hsub : y i - x i = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hi)
      omega
    by_cases hxS : x ∈ S
    · calc ∑ y ∈ S0, w y * truncPair β x y
          ≤ ∑ _y ∈ ({x} : Finset Site), (C_U / (r : ℝ) ^ 3) * 1 := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg hsub0 fun y _ _ =>
              mul_nonneg (hw_nn y) (hT_nn x y)).trans (Finset.sum_le_sum fun y hy => ?_)
            have hyx : y = x := Finset.mem_singleton.mp hy; subst hyx
            exact mul_le_mul (hw_dens y hxS) (htrunc_le1 y y) (hT_nn y y) (by positivity)
        _ = C_U / (r : ℝ) ^ 3 := by simp
        _ ≤ C_U * (C_A / criticalA 1) * criticalA r := by
            have hA1r := (hA_ratio 1 r le_rfl hr1).2
            simp only [Nat.cast_one, div_one] at hA1r
            have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
            have hpow_le : (r : ℝ) ^ pPlus ≤ (r : ℝ) ^ (3 : ℕ) := by
              rw [← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le hr_ge1 (by push_cast; linarith)
            rw [div_le_iff₀ (pow_pos hr_pos 3)]
            have h2 : criticalA 1 ≤ C_A * (r : ℝ) ^ 3 * criticalA r :=
              ((div_le_iff₀ hAr_pos).mp hA1r).trans
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hC_A.le) hAr_pos.le)
            have h3 := mul_le_mul_of_nonneg_left h2 (div_nonneg hCU hA1_pos.le)
            have hlhs : (C_U / criticalA 1) * criticalA 1 = C_U := div_mul_cancel₀ _ hA1_pos.ne'
            have hrhs : (C_U / criticalA 1) * (C_A * (r : ℝ) ^ 3 * criticalA r) =
                C_U * (C_A / criticalA 1) * criticalA r * (r : ℝ) ^ 3 := by field_simp [hA1_pos.ne']
            linarith
    · have h0 : S0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy =>
        hxS ((Finset.mem_singleton.mp (hsub0 hy)) ▸ (Finset.mem_filter.mp hy).1)
      rw [h0, Finset.sum_empty]; positivity
  have hS1 : ∑ y ∈ S1, w y * truncPair β x y ≤ C_U * (26 * C_G * C_A) * criticalA r := by
    have hmaps1 : ∀ y ∈ S1, supDist y x ∈ Finset.Ico 1 r := fun y hy =>
      Finset.mem_Ico.mpr (Finset.mem_filter.mp hy).2
    rw [← Finset.sum_fiberwise_of_maps_to hmaps1]
    have hshell : ∀ k ∈ Finset.Ico 1 r,
        (∑ y ∈ S1.filter (fun y => supDist y x = k), w y * truncPair β x y) ≤
        (C_U / (r : ℝ) ^ 3) * (26 * C_G * C_A * (r : ℝ) ^ 2 * criticalA r) := by
      intro k hk
      obtain ⟨hk1, hkr⟩ := Finset.mem_Ico.mp hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsub_k : S1.filter (fun y => supDist y x = k) ⊆
          (closedCube x k).filter (fun y => supDist y x = k) := fun y hy =>
        Finset.mem_filter.mpr
          ⟨(mem_closedCube_iff_supDist x y k).mpr (Finset.mem_filter.mp hy).2.le,
            (Finset.mem_filter.mp hy).2⟩
      have hterm_k : ∀ y ∈ S1.filter (fun y => supDist y x = k),
          w y * truncPair β x y ≤
          (C_U / (r : ℝ) ^ 3) * (C_G * C_A * ((r : ℝ) / (k : ℝ)) ^ pPlus * criticalA r) := by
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
          unfold truncPair; linarith [htr, sq_nonneg (spontMag β)]
        have hG_yx := (hGβ (y - x) hyx_ne).2
        have hnorm_yx : supNorm (y - x) = k := hdist
        rw [hnorm_yx, Nat.min_eq_left (hkr.le.trans hrN)] at hG_yx
        have hA_kr := (div_le_iff₀ hAr_pos).mp (hA_ratio k r hk1 hkr.le).2
        have hT_ub : truncPair β x y ≤ C_G * C_A * ((r : ℝ) / (k : ℝ)) ^ pPlus * criticalA r :=
          (hT_le_G.trans hG_yx).trans ((mul_le_mul_of_nonneg_left hA_kr hC_G.le).trans_eq (by ring))
        exact mul_le_mul (hw_dens y hyS) hT_ub (hT_nn x y) (by positivity)
      calc ∑ y ∈ S1.filter (fun y => supDist y x = k), w y * truncPair β x y
          ≤ ∑ _y ∈ S1.filter (fun y => supDist y x = k),
              (C_U / (r : ℝ) ^ 3) * (C_G * C_A * ((r : ℝ) / (k : ℝ)) ^ pPlus * criticalA r) :=
            Finset.sum_le_sum hterm_k
        _ ≤ (26 * (k : ℝ) ^ 2) *
              ((C_U / (r : ℝ) ^ 3) * (C_G * C_A * ((r : ℝ) / (k : ℝ)) ^ pPlus * criticalA r)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              ((Nat.cast_le.mpr (Finset.card_le_card hsub_k)).trans (card_shell_supDist_le x hk1))
              (by positivity)
        _ = (C_U / (r : ℝ) ^ 3) * (26 * C_G * C_A * criticalA r) *
              ((r : ℝ) ^ pPlus * (k : ℝ) ^ (2 - pPlus)) := by
            rw [Real.div_rpow hr_pos.le hk_pos.le, div_eq_mul_inv ((r : ℝ) ^ pPlus),
              ← Real.rpow_neg hk_pos.le]
            have hk2 : (k : ℝ) ^ (2 : ℕ) * (k : ℝ) ^ (-pPlus) = (k : ℝ) ^ (2 - pPlus) := by
              rw [← Real.rpow_natCast, ← Real.rpow_add hk_pos]; congr 1
            calc (26 * (k : ℝ) ^ 2) * ((C_U / (r : ℝ) ^ 3) *
                    (C_G * C_A * ((r : ℝ) ^ pPlus * (k : ℝ) ^ (-pPlus)) * criticalA r))
                = (C_U / (r : ℝ) ^ 3) * (26 * C_G * C_A * criticalA r) *
                    ((r : ℝ) ^ pPlus * ((k : ℝ) ^ (2 : ℕ) * (k : ℝ) ^ (-pPlus))) := by ring
              _ = _ := by rw [hk2]
        _ ≤ (C_U / (r : ℝ) ^ 3) * (26 * C_G * C_A * criticalA r) *
              ((r : ℝ) ^ pPlus * (r : ℝ) ^ (2 - pPlus)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow hk_pos.le (Nat.cast_le.mpr hkr.le) (by linarith))
                (by positivity))
              (by positivity)
        _ = (C_U / (r : ℝ) ^ 3) * (26 * C_G * C_A * (r : ℝ) ^ 2 * criticalA r) := by
            rw [← Real.rpow_add hr_pos, show pPlus + (2 - pPlus) = ((2 : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_natCast]; ring
    calc ∑ k ∈ Finset.Ico 1 r, ∑ y ∈ S1.filter (fun y => supDist y x = k), w y * truncPair β x y
        ≤ ∑ _k ∈ Finset.Ico 1 r,
            (C_U / (r : ℝ) ^ 3) * (26 * C_G * C_A * (r : ℝ) ^ 2 * criticalA r) :=
          Finset.sum_le_sum hshell
      _ ≤ (r : ℝ) * ((C_U / (r : ℝ) ^ 3) * (26 * C_G * C_A * (r : ℝ) ^ 2 * criticalA r)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le r 1
      _ = C_U * (26 * C_G * C_A) * criticalA r := by field_simp [hr_pos.ne']
  have hS2 : ∑ y ∈ S2, w y * truncPair β x y ≤ C_LT * criticalA r := by
    have hterm2 : ∀ y ∈ S2, w y * truncPair β x y ≤ w y * (C_LT * criticalA r) := by
      intro y hy
      have hge : r ≤ supDist y x := (Finset.mem_filter.mp hy).2
      have htr := (htrans 0 (y - x) x).2
      rw [zero_add, sub_add_cancel] at htr
      have hlt := hLTβ r (y - x) hr1 hrN hge
      rw [← htr] at hlt
      have hr_le_dist : (r : ℝ) ≤ (supNorm (y - x) : ℝ) := Nat.cast_le.mpr hge
      have hT_ub : truncPair β x y ≤ C_LT * criticalA r := by
        refine hlt.trans ?_
        calc C_LT * (r : ℝ) * criticalA r / (supNorm (y - x) : ℝ)
            ≤ C_LT * (r : ℝ) * criticalA r / (r : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hr_pos hr_le_dist
          _ = C_LT * criticalA r := by field_simp [hr_pos.ne']
      exact mul_le_mul_of_nonneg_left hT_ub (hw_nn y)
    calc ∑ y ∈ S2, w y * truncPair β x y
        ≤ ∑ y ∈ S2, w y * (C_LT * criticalA r) := Finset.sum_le_sum hterm2
      _ = (∑ y ∈ S2, w y) * (C_LT * criticalA r) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (C_LT * criticalA r) :=
          mul_le_mul_of_nonneg_right
            ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
              fun y _ _ => hw_nn y).trans_eq hw_sum) (by positivity)
      _ = C_LT * criticalA r := one_mul _
  have hsum_ub :
      C_U * (C_A / criticalA 1) * criticalA r +
      C_U * (26 * C_G * C_A) * criticalA r +
      C_LT * criticalA r ≤ C_tp * (1 + C_U) * criticalA r := by
    dsimp [C_tp]
    have h1 : 0 ≤ C_A / criticalA 1 := by positivity
    have h2 : 0 ≤ 26 * C_G * C_A := by positivity
    nlinarith [mul_nonneg h1 hAr_pos.le, mul_nonneg h2 hAr_pos.le,
      mul_nonneg hC_LT.le (mul_nonneg hCU hAr_pos.le)]
  linarith [hsplit, hS0, hS1, hS2, hsum_ub]

/-- **Shared `J = [β_c + t, β_c + 2 t]` scale and sub-power magnetization setup (Sec A.2 "Setting"):** -/
theorem order_setting_on_J {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) :
    ∃ (K_N : ℝ), 1 ≤ K_N ∧
      ∀ (c₀ C₅ : ℝ) (R_min : ℕ),
        0 < c₀ → c₀ ≤ 1 / (2 * K_N) → 1 ≤ C₅ → 1 ≤ R_min →
        ∃ (c_W C_W : ℝ), 0 < c_W ∧ 0 < C_W ∧
          ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ),
            let r : ℕ := ⌊c₀ * (firstExcessScale (criticalCoupling + 2 * t) δ : ℝ)⌋₊
            R_min ≤ r ∧
            c_W ≤ t * energyResponse r ∧
            t * energyResponse r ≤ C_W ∧
            ∀ β' ∈ Icc (criticalCoupling + t) (criticalCoupling + 2 * t),
              criticalCoupling < β' ∧
              0 < spontMag β' ∧
              (r : ℝ) ≤ (c₀ * K_N) * (firstExcessScale β' δ : ℝ) ∧
              r ≤ firstExcessScale β' δ ∧
              (criticalA r / spontMag β' ^ 2) ^ C₅ ≤ (r : ℝ) := by
  obtain ⟨c_p41, C_p41, hc_p41, hC_p41, hp41_ev⟩ := h.p261G_prop41.part_i
  obtain ⟨c_E, C_E, hc_E, hC_E, hE_growth⟩ := h.critical.energyResponse_growth
  let pMinus : ℝ := (1 + 2 * Δ) / 2
  let pPlus : ℝ := (2 * Δ + 3 / 2) / 2
  have hpM1 : 1 < pMinus := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpM2 : pMinus < 2 * Δ := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpP1 : 2 * Δ < pPlus := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  have hpP2 : pPlus < 3 / 2 := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  obtain ⟨_, C_A, _, hC_A, _, hA_ratio⟩ :=
    h.critical.critical_pair_bounds pMinus pPlus hpM1 hpM2 hpP1 hpP2
  let K_N : ℝ := max 1 ((2 * C_p41 / (c_p41 * c_E)) ^ (1 / (0.28 : ℝ)))
  have hKN1 : 1 ≤ K_N := le_max_left _ _
  have hKN_pos : 0 < K_N := lt_of_lt_of_le zero_lt_one hKN1
  refine ⟨K_N, hKN1, ?_⟩
  intro c₀ C₅ R_min hc₀ hc₀_ub hC₅ hR_min
  have hC₅_pos : 0 < C₅ := lt_of_lt_of_le zero_lt_one hC₅
  let ε_sub : ℝ := 1 / (2 * C₅)
  have hε_pos : 0 < ε_sub := by dsimp [ε_sub]; positivity
  let M_rat : ℝ := 2 * K_N / c₀
  have hM_rat_pos : 0 < M_rat := by dsimp [M_rat]; positivity
  let C_H : ℝ := C_A * M_rat ^ pPlus * M_rat ^ ε_sub
  have hCH_pos : 0 < C_H := by dsimp [C_H]; positivity
  let R_need : ℝ := max (max 2 (R_min : ℝ)) ((max 1 (C_H ^ C₅)) ^ (2 : ℝ))
  let c_W : ℝ := (c_p41 / 2) / (C_E * (2 / c₀) ^ (2.01 : ℝ))
  let C_W : ℝ := C_p41 / (2 * c_E)
  refine ⟨c_W, C_W, by dsimp [c_W]; positivity, by dsimp [C_W]; positivity, ?_⟩
  have hev_J := eventually_Icc_of_nhdsWithin
    (hp41_ev.and ((h.upstream.mag_subpower_lower ε_sub hε_pos).and
      (h.upstream.firstExcess_atTop.eventually_ge_atTop (max 1 ((R_need + 1) / c₀)))))
  filter_upwards [self_mem_nhdsWithin, hev_J] with t ht_pos hJ
  have ht0 : 0 < t := ht_pos
  set β2 := criticalCoupling + 2 * t
  have hβ2_mem : β2 ∈ Icc (criticalCoupling + t) (criticalCoupling + 2 * t) :=
    ⟨by dsimp [β2]; linarith, le_rfl⟩
  obtain ⟨hp41_2, _, hN2_big⟩ := hJ β2 hβ2_mem
  set N2 := firstExcessScale β2 δ
  have hN2_ge1_r : (1 : ℝ) ≤ (N2 : ℝ) := (le_max_left _ _).trans hN2_big
  have hN2_ge1 : 1 ≤ N2 := by exact_mod_cast hN2_ge1_r
  have hN2_pos : (0 : ℝ) < (N2 : ℝ) := lt_of_lt_of_le zero_lt_one hN2_ge1_r
  have hcN2_big : R_need + 1 ≤ c₀ * (N2 : ℝ) := by
    have h1 : (R_need + 1) / c₀ ≤ (N2 : ℝ) := (le_max_right _ _).trans hN2_big
    have hm := mul_le_mul_of_nonneg_left h1 hc₀.le
    rwa [mul_div_cancel₀ _ hc₀.ne'] at hm
  set r : ℕ := ⌊c₀ * (N2 : ℝ)⌋₊
  have hr_ge_Rneed : R_need ≤ (r : ℝ) := by
    have hlt := Nat.lt_floor_add_one (c₀ * (N2 : ℝ))
    linarith
  have hr_ge2_r : (2 : ℝ) ≤ (r : ℝ) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hr_ge_Rneed
  have hr_ge_Rmin : R_min ≤ r := by
    have h1 : (R_min : ℝ) ≤ (r : ℝ) :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hr_ge_Rneed
    exact_mod_cast h1
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ (r : ℝ) := by linarith
    exact_mod_cast this
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_le_cN2 : (r : ℝ) ≤ c₀ * (N2 : ℝ) := Nat.floor_le (by positivity)
  have hcN2_le_2r : (c₀ / 2) * (N2 : ℝ) ≤ (r : ℝ) := by
    have hlt := Nat.lt_floor_add_one (c₀ * (N2 : ℝ))
    linarith
  have hc₀_le_half : c₀ ≤ 1 / 2 :=
    hc₀_ub.trans (div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith))
  have hr_le_N2 : r ≤ N2 := by
    have : (r : ℝ) ≤ (N2 : ℝ) :=
      hr_le_cN2.trans ((mul_le_mul_of_nonneg_right hc₀_le_half hN2_pos.le).trans
        (by linarith))
    exact_mod_cast this
  -- Energy-response bounds `c_W ≤ t * W(r) ≤ C_W`:
  have hWr_pos : 0 < energyResponse r :=
    mul_pos (pow_pos hr_pos 3) (h.critical.bondNorm_pos (r : ℝ) (by exact_mod_cast hr1))
  have hWN2_pos : 0 < energyResponse N2 :=
    mul_pos (pow_pos hN2_pos 3) (h.critical.bondNorm_pos (N2 : ℝ) hN2_ge1_r)
  have htWN2_lb : c_p41 / 2 ≤ t * energyResponse N2 := by
    have h1 := hp41_2.1
    have hsub : β2 - criticalCoupling = 2 * t := by dsimp [β2]; ring
    rw [hsub] at h1; linarith
  have htWN2_ub : t * energyResponse N2 ≤ C_p41 / 2 := by
    have h1 := hp41_2.2.1
    have hsub : β2 - criticalCoupling = 2 * t := by dsimp [β2]; ring
    rw [hsub] at h1; linarith
  have hN2_div_r : (N2 : ℝ) / (r : ℝ) ≤ 2 / c₀ := by
    rw [div_le_iff₀ hr_pos]
    calc (N2 : ℝ) = (2 / c₀) * ((c₀ / 2) * (N2 : ℝ)) := by field_simp [hc₀.ne']
      _ ≤ (2 / c₀) * (r : ℝ) := mul_le_mul_of_nonneg_left hcN2_le_2r (by positivity)
  have hW_ratio := hE_growth r N2 hr1 hr_le_N2
  have hcW_le : c_W ≤ t * energyResponse r := by
    have h1 : energyResponse N2 / energyResponse r ≤ C_E * (2 / c₀) ^ (2.01 : ℝ) :=
      hW_ratio.2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hN2_div_r (by norm_num)) hC_E.le)
    have h2 : energyResponse N2 ≤ (C_E * (2 / c₀) ^ (2.01 : ℝ)) * energyResponse r :=
      (div_le_iff₀ hWr_pos).mp h1
    dsimp [c_W]
    rw [div_le_iff₀ (by positivity)]
    calc c_p41 / 2 ≤ t * energyResponse N2 := htWN2_lb
      _ ≤ t * ((C_E * (2 / c₀) ^ (2.01 : ℝ)) * energyResponse r) :=
          mul_le_mul_of_nonneg_left h2 ht0.le
      _ = t * energyResponse r * (C_E * (2 / c₀) ^ (2.01 : ℝ)) := by ring
  have hCW_ge : t * energyResponse r ≤ C_W := by
    have hge1 : (1 : ℝ) ≤ (N2 : ℝ) / (r : ℝ) :=
      (one_le_div hr_pos).mpr (Nat.cast_le.mpr hr_le_N2)
    have h1 : c_E ≤ energyResponse N2 / energyResponse r :=
      (le_mul_of_one_le_right hc_E.le (Real.one_le_rpow hge1 (by norm_num))).trans hW_ratio.1
    have h2 : c_E * energyResponse r ≤ energyResponse N2 := (le_div_iff₀ hWr_pos).mp h1
    dsimp [C_W]
    rw [le_div_iff₀ (by positivity)]
    calc t * energyResponse r * (2 * c_E)
        = 2 * (t * (c_E * energyResponse r)) := by ring
      _ ≤ 2 * (t * energyResponse N2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 ht0.le) zero_le_two
      _ ≤ C_p41 := by linarith
  refine ⟨hr_ge_Rmin, hcW_le, hCW_ge, ?_⟩
  intro β' hβ'
  have hβ'_gt : criticalCoupling < β' := by linarith [hβ'.1]
  obtain ⟨hp41', hsub_mag, hN'_big⟩ := hJ β' hβ'
  set N' := firstExcessScale β' δ
  have hN'_ge1_r : (1 : ℝ) ≤ (N' : ℝ) := (le_max_left _ _).trans hN'_big
  have hN'_ge1 : 1 ≤ N' := by exact_mod_cast hN'_ge1_r
  have hN'_pos : (0 : ℝ) < (N' : ℝ) := lt_of_lt_of_le zero_lt_one hN'_ge1_r
  have hWN'_pos : 0 < energyResponse N' :=
    mul_pos (pow_pos hN'_pos 3) (h.critical.bondNorm_pos (N' : ℝ) hN'_ge1_r)
  -- Compare `N2` and `N'` within factor `K_N`:
  have ht_diff_lb : t ≤ β' - criticalCoupling := by linarith [hβ'.1]
  have ht_diff_ub : β' - criticalCoupling ≤ 2 * t := by linarith [hβ'.2]
  have hWN'_lb : c_p41 / (2 * t) ≤ energyResponse N' := by
    rw [div_le_iff₀' (by positivity)]
    calc c_p41 ≤ (β' - criticalCoupling) * energyResponse N' := hp41'.1
      _ ≤ (2 * t) * energyResponse N' := mul_le_mul_of_nonneg_right ht_diff_ub hWN'_pos.le
  have hWN'_ub : energyResponse N' ≤ C_p41 / t := by
    rw [le_div_iff₀' ht0]
    calc t * energyResponse N'
        ≤ (β' - criticalCoupling) * energyResponse N' :=
          mul_le_mul_of_nonneg_right ht_diff_lb hWN'_pos.le
      _ ≤ C_p41 := hp41'.2.1
  have hN_cmp : (N2 : ℝ) ≤ K_N * (N' : ℝ) ∧ (N' : ℝ) ≤ K_N * (N2 : ℝ) := by
    have hpow_le : ∀ {u v : ℕ}, 1 ≤ u → u ≤ v →
        energyResponse v / energyResponse u ≤ 2 * C_p41 / c_p41 →
        (v : ℝ) ≤ K_N * (u : ℝ) := by
      intro u v hu1 huv hrat_W
      have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 := (hE_growth u v hu1 huv).1.trans hrat_W
      have h2 : ((v : ℝ) / (u : ℝ)) ^ (0.28 : ℝ) ≤ 2 * C_p41 / (c_p41 * c_E) := by
        rw [le_div_iff₀' (mul_pos hc_p41 hc_E)]
        have hm := (le_div_iff₀' hc_p41).mp h1
        linarith
      have h3 := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 1 / (0.28 : ℝ))
      rw [← Real.rpow_mul (by positivity),
        show (0.28 : ℝ) * (1 / (0.28 : ℝ)) = 1 by norm_num, Real.rpow_one] at h3
      have h4 : (v : ℝ) / (u : ℝ) ≤ K_N := h3.trans (le_max_right _ _)
      exact (div_le_iff₀ hu_pos).mp h4
    rcases le_total N' N2 with hle | hle
    · refine ⟨hpow_le hN'_ge1 hle ?_, ?_⟩
      · have hWN2_ub : energyResponse N2 ≤ C_p41 / (2 * t) := by
          rw [le_div_iff₀' (by positivity)]; linarith [htWN2_ub]
        calc energyResponse N2 / energyResponse N'
            ≤ (C_p41 / (2 * t)) / (c_p41 / (2 * t)) :=
              div_le_div₀ (by positivity) hWN2_ub (by positivity) hWN'_lb
          _ = C_p41 / c_p41 := by field_simp [ht0.ne']
          _ ≤ 2 * C_p41 / c_p41 :=
              div_le_div_of_nonneg_right (by linarith) hc_p41.le
      · calc (N' : ℝ) ≤ 1 * (N2 : ℝ) := by rw [one_mul]; exact Nat.cast_le.mpr hle
          _ ≤ K_N * (N2 : ℝ) := mul_le_mul_of_nonneg_right hKN1 hN2_pos.le
    · refine ⟨?_, hpow_le hN2_ge1 hle ?_⟩
      · calc (N2 : ℝ) ≤ 1 * (N' : ℝ) := by rw [one_mul]; exact Nat.cast_le.mpr hle
          _ ≤ K_N * (N' : ℝ) := mul_le_mul_of_nonneg_right hKN1 hN'_pos.le
      · have hWN2_lb : c_p41 / (2 * t) ≤ energyResponse N2 := by
          rw [div_le_iff₀' (by positivity)]; linarith [htWN2_lb]
        calc energyResponse N' / energyResponse N2
            ≤ (C_p41 / t) / (c_p41 / (2 * t)) :=
              div_le_div₀ (by positivity) hWN'_ub (by positivity) hWN2_lb
          _ = 2 * C_p41 / c_p41 := by field_simp [ht0.ne']
  have hr_le_cKN : (r : ℝ) ≤ (c₀ * K_N) * (N' : ℝ) := by
    calc (r : ℝ) ≤ c₀ * (N2 : ℝ) := hr_le_cN2
      _ ≤ c₀ * (K_N * (N' : ℝ)) := mul_le_mul_of_nonneg_left hN_cmp.1 hc₀.le
      _ = (c₀ * K_N) * (N' : ℝ) := by ring
  have hcKN_le1 : c₀ * K_N ≤ 1 := by
    have h1 : c₀ * (2 * K_N) ≤ 1 := (le_div_iff₀ (by positivity)).mp hc₀_ub
    linarith [mul_pos hc₀ hKN_pos]
  have hr_le_N' : r ≤ N' := by
    have : (r : ℝ) ≤ (N' : ℝ) :=
      hr_le_cKN.trans ((mul_le_mul_of_nonneg_right hcKN_le1 hN'_pos.le).trans_eq (one_mul _))
    exact_mod_cast this
  -- Positivity of `spontMag β'` and `(criticalA r / spontMag β' ^ 2) ^ C₅ ≤ (r : ℝ)`:
  have hAN'_pos : 0 < criticalA N' := h.critical.criticalA_pos N'
  have hAr_pos : 0 < criticalA r := h.critical.criticalA_pos r
  have hm_sq_pos : 0 < spontMag β' ^ 2 :=
    lt_of_lt_of_le (mul_pos hAN'_pos (Real.rpow_pos_of_pos hN'_pos _)) hsub_mag
  have hm_pos : 0 < spontMag β' := by
    have hnn := h.upstream.mag_nonneg β' hβ'_gt
    rcases eq_or_lt_of_le hnn with heq | hlt
    · exfalso; rw [← heq] at hm_sq_pos; norm_num at hm_sq_pos
    · exact hlt
  have hN'_div_r : (N' : ℝ) / (r : ℝ) ≤ M_rat := by
    rw [div_le_iff₀ hr_pos]
    dsimp [M_rat]
    calc (N' : ℝ) ≤ K_N * (N2 : ℝ) := hN_cmp.2
      _ = (2 * K_N / c₀) * ((c₀ / 2) * (N2 : ℝ)) := by field_simp [hc₀.ne']
      _ ≤ (2 * K_N / c₀) * (r : ℝ) := mul_le_mul_of_nonneg_left hcN2_le_2r (by positivity)
  have hAr_le_AN' : criticalA r ≤ C_A * M_rat ^ pPlus * criticalA N' := by
    have h1 := (hA_ratio r N' hr1 hr_le_N').2
    have h2 : criticalA r / criticalA N' ≤ C_A * M_rat ^ pPlus :=
      h1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hN'_div_r (by linarith)) hC_A.le)
    exact (div_le_iff₀ hAN'_pos).mp h2
  have hH_ub : criticalA r / spontMag β' ^ 2 ≤ C_H * (r : ℝ) ^ ε_sub := by
    rw [div_le_iff₀ hm_sq_pos]
    have h1 : (N' : ℝ) ^ ε_sub * (criticalA N' * (N' : ℝ) ^ (-ε_sub)) = criticalA N' := by
      calc (N' : ℝ) ^ ε_sub * (criticalA N' * (N' : ℝ) ^ (-ε_sub))
          = criticalA N' * ((N' : ℝ) ^ ε_sub * (N' : ℝ) ^ (-ε_sub)) := by ring
        _ = criticalA N' * (N' : ℝ) ^ (ε_sub + -ε_sub) := by rw [← Real.rpow_add hN'_pos]
        _ = criticalA N' := by simp
    have hAN'_le : criticalA N' ≤ (N' : ℝ) ^ ε_sub * spontMag β' ^ 2 := by
      rw [← h1]
      exact mul_le_mul_of_nonneg_left hsub_mag (Real.rpow_nonneg hN'_pos.le _)
    have hN'_eps : (N' : ℝ) ^ ε_sub ≤ M_rat ^ ε_sub * (r : ℝ) ^ ε_sub := by
      have hNr : (N' : ℝ) ≤ M_rat * (r : ℝ) := (div_le_iff₀ hr_pos).mp hN'_div_r
      calc (N' : ℝ) ^ ε_sub ≤ (M_rat * (r : ℝ)) ^ ε_sub :=
            Real.rpow_le_rpow hN'_pos.le hNr hε_pos.le
        _ = M_rat ^ ε_sub * (r : ℝ) ^ ε_sub := Real.mul_rpow hM_rat_pos.le hr_pos.le
    calc criticalA r
        ≤ C_A * M_rat ^ pPlus * criticalA N' := hAr_le_AN'
      _ ≤ C_A * M_rat ^ pPlus * ((N' : ℝ) ^ ε_sub * spontMag β' ^ 2) :=
          mul_le_mul_of_nonneg_left hAN'_le (by positivity)
      _ ≤ C_A * M_rat ^ pPlus * ((M_rat ^ ε_sub * (r : ℝ) ^ ε_sub) * spontMag β' ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hN'_eps hm_sq_pos.le) (by positivity)
      _ = C_H * (r : ℝ) ^ ε_sub * spontMag β' ^ 2 := by dsimp [C_H]; ring
  have hHC5_le : (criticalA r / spontMag β' ^ 2) ^ C₅ ≤ (r : ℝ) := by
    have hH_pos : 0 < criticalA r / spontMag β' ^ 2 := div_pos hAr_pos hm_sq_pos
    have h1 := Real.rpow_le_rpow hH_pos.le hH_ub hC₅_pos.le
    rw [Real.mul_rpow hCH_pos.le (Real.rpow_nonneg hr_pos.le _),
      ← Real.rpow_mul hr_pos.le,
      show ε_sub * C₅ = (1 / 2 : ℝ) by dsimp [ε_sub]; field_simp [hC₅_pos.ne']] at h1
    have hCH_sq : (max 1 (C_H ^ C₅)) ^ (2 : ℝ) ≤ (r : ℝ) :=
      (le_max_right _ _).trans hr_ge_Rneed
    have hCH_half : C_H ^ C₅ ≤ (r : ℝ) ^ (1 / 2 : ℝ) := by
      have h2 := Real.rpow_le_rpow (by positivity) hCH_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_mul (by positivity),
        show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
      exact (le_max_right _ _).trans h2
    calc (criticalA r / spontMag β' ^ 2) ^ C₅
        ≤ C_H ^ C₅ * (r : ℝ) ^ (1 / 2 : ℝ) := h1
      _ ≤ (r : ℝ) ^ (1 / 2 : ℝ) * (r : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hCH_half (Real.rpow_nonneg hr_pos.le _)
      _ = (r : ℝ) ^ ((1 / 2 : ℝ) + (1 / 2 : ℝ)) := (Real.rpow_add hr_pos _ _).symm
      _ = (r : ℝ) := by norm_num
  exact ⟨hβ'_gt, hm_pos, hr_le_cKN, hr_le_N', hHC5_le⟩

/-! #### 5.1 Island Definitions (`V_L`, `S_L`) and Basic Geometry -/

/-- Center `(10 * K₀ * r) • m` of island `m : Site`. -/
def islandCenter (K₀ r : ℕ) (m : Site) : Site :=
  fun d => ((10 * K₀ * r : ℕ) : ℤ) * m d

/-- Sites `Q_r((10 * K₀ * r) • m)` of island `m : Site`. -/
def islandCube (K₀ r : ℕ) (m : Site) : Finset Site :=
  closedCube (islandCenter K₀ r m) r

/-- Grid half-width `M_isl K₀ L = ⌊L / (20 * K₀)⌋₊` of islands contained in `Q_{L r}(0)`. -/
noncomputable def M_isl (K₀ : ℕ) (L : ℝ) : ℕ :=
  ⌊L / (20 * (K₀ : ℝ))⌋₊

/-- Island index grid `cube (M_isl K₀ L)`. -/
noncomputable def islandGrid (K₀ : ℕ) (L : ℝ) : Finset Site :=
  cube (M_isl K₀ L)

/-- Union of all island cubes `islandCube K₀ r m` for `m ∈ islandGrid K₀ L`. -/
noncomputable def islandSites (K₀ r : ℕ) (L : ℝ) : Finset Site :=
  (islandGrid K₀ L).biUnion (islandCube K₀ r)

/-- Uniform probability weight `V_L` on `islandSites K₀ r L`. -/
noncomputable def islandWeight (K₀ r : ℕ) (L : ℝ) : Site → ℝ :=
  uniformWeight (islandSites K₀ r L)

/-- Averaged spin observable `S_L = σ(V_L)` over the islands in `Q_{L r}(0)`. -/
noncomputable def islandSpin (K₀ r : ℕ) (L : ℝ) (σ : Site → Bool) : ℝ :=
  ∑ x ∈ islandSites K₀ r L, islandWeight K₀ r L x * spin (σ x)

lemma islandCenter_sep {K₀ r : ℕ} {m₁ m₂ : Site} (hne : m₁ ≠ m₂) :
    10 * K₀ * r ≤ supDist (islandCenter K₀ r m₁) (islandCenter K₀ r m₂) := by
  have hex : ∃ d : Fin 3, m₁ d ≠ m₂ d := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨d, hd⟩ := hex
  have h1 : 1 ≤ (m₁ d - m₂ d).natAbs :=
    Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hd))
  have hcoord : 10 * K₀ * r ≤ ((islandCenter K₀ r m₁ - islandCenter K₀ r m₂) d).natAbs := by
    have heq : (islandCenter K₀ r m₁ - islandCenter K₀ r m₂) d =
        ((10 * K₀ * r : ℕ) : ℤ) * (m₁ d - m₂ d) := by
      simp [islandCenter, mul_sub]
    rw [heq, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_right _ h1
  exact hcoord.trans
    (Finset.le_sup (f := fun i : Fin 3 =>
      ((islandCenter K₀ r m₁ - islandCenter K₀ r m₂) i).natAbs) (Finset.mem_univ d))

lemma islandCube_disjoint_of_ne {K₀ r : ℕ} (hK₀ : 1 ≤ K₀) (hr : 1 ≤ r)
    {m₁ m₂ : Site} (hne : m₁ ≠ m₂) :
    Disjoint (islandCube K₀ r m₁) (closedCube (islandCenter K₀ r m₂) (6 * K₀ * r)) := by
  refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
  have hd1 := (mem_closedCube_iff_supDist _ x r).mp hx1
  have hd2 := (mem_closedCube_iff_supDist _ x (6 * K₀ * r)).mp hx2
  have hsep := islandCenter_sep (K₀ := K₀) (r := r) hne
  have htri := supDist_triangle (islandCenter K₀ r m₁) x (islandCenter K₀ r m₂)
  rw [supDist_symm (islandCenter K₀ r m₁) x] at htri
  nlinarith

lemma islandGrid_properties {K₀ r : ℕ} {L : ℝ}
    (hK₀ : 1000 ≤ K₀) (hr : 1 ≤ r) (hL : 40 * (K₀ : ℝ) ≤ L) :
    (islandGrid K₀ L).Nonempty ∧
    (islandSites K₀ r L).Nonempty ∧
    (islandSites K₀ r L).card = (islandGrid K₀ L).card * (2 * r + 1) ^ 3 ∧
    (L / (20 * (K₀ : ℝ))) ^ 3 ≤ ((islandGrid K₀ L).card : ℝ) ∧
    ((islandGrid K₀ L).card : ℝ) ≤ (L / (5 * (K₀ : ℝ))) ^ 3 ∧
    islandSites K₀ r L ⊆ cube ⌊L * (r : ℝ)⌋₊ ∧
    (∀ x, 0 ≤ islandWeight K₀ r L x) ∧
    (∀ x, x ∉ islandSites K₀ r L → islandWeight K₀ r L x = 0) ∧
    (∑ x ∈ islandSites K₀ r L, islandWeight K₀ r L x = 1) ∧
    (∀ x, islandWeight K₀ r L x ≤ (20 * (K₀ : ℝ)) ^ 3 / (L * (r : ℝ)) ^ 3) ∧
    (∀ f : Site → ℝ,
      ∑ x ∈ islandSites K₀ r L, islandWeight K₀ r L x * f x =
        ((islandGrid K₀ L).card : ℝ)⁻¹ *
          ∑ m ∈ islandGrid K₀ L,
            ∑ x ∈ islandCube K₀ r m, uniformWeight (islandCube K₀ r m) x * f x) := by
  have hK₀_1 : 1 ≤ K₀ := by omega
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : 0 < L := by linarith
  have hcube_eq : ∀ n : ℕ, cube n = closedCube 0 n := fun n => by unfold cube closedCube; simp
  have hM_ge2 : 2 ≤ M_isl K₀ L := by
    unfold M_isl
    refine Nat.le_floor ?_
    rw [le_div_iff₀ (by positivity)]
    push_cast; linarith
  have hgrid_card : (islandGrid K₀ L).card = (2 * M_isl K₀ L + 1) ^ 3 := by
    unfold islandGrid
    rw [hcube_eq, card_closedCube_eq]
  have hgrid_ne : (islandGrid K₀ L).Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [hgrid_card]; positivity
  have hpw_disj : Set.PairwiseDisjoint (islandGrid K₀ L : Set Site) (islandCube K₀ r) := by
    intro m₁ _ m₂ _ hne
    exact (islandCube_disjoint_of_ne hK₀_1 hr hne).mono_right
      (AppA1Local261GProof.closedCube_mono _ (by nlinarith))
  have hsites_card : (islandSites K₀ r L).card = (islandGrid K₀ L).card * (2 * r + 1) ^ 3 := by
    unfold islandSites
    rw [Finset.card_biUnion hpw_disj]
    have hpt : ∀ m ∈ islandGrid K₀ L, (islandCube K₀ r m).card = (2 * r + 1) ^ 3 :=
      fun m _ => card_closedCube_eq _ r
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul]
  have hsites_ne : (islandSites K₀ r L).Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [hsites_card]
    exact mul_pos (Finset.card_pos.mpr hgrid_ne) (by positivity)
  have hM_fl_lt : L / (20 * (K₀ : ℝ)) < (M_isl K₀ L : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hM_fl_le : (M_isl K₀ L : ℝ) ≤ L / (20 * (K₀ : ℝ)) :=
    Nat.floor_le (by positivity)
  have h2M1_lb : L / (20 * (K₀ : ℝ)) ≤ 2 * (M_isl K₀ L : ℝ) + 1 := by
    have h2 : (2 : ℝ) ≤ L / (20 * (K₀ : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have h2M1_ub : 2 * (M_isl K₀ L : ℝ) + 1 ≤ L / (5 * (K₀ : ℝ)) := by
    have h2 : (2 : ℝ) ≤ L / (20 * (K₀ : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hdiv5 : L / (5 * (K₀ : ℝ)) = 4 * (L / (20 * (K₀ : ℝ))) := by
      have h20_ne : (20 : ℝ) * (K₀ : ℝ) ≠ 0 := by positivity
      calc L / (5 * (K₀ : ℝ))
          = ((L / (20 * (K₀ : ℝ))) * (20 * (K₀ : ℝ))) / (5 * (K₀ : ℝ)) := by
              rw [div_mul_cancel₀ L h20_ne]
        _ = (4 * (L / (20 * (K₀ : ℝ))) * (5 * (K₀ : ℝ))) / (5 * (K₀ : ℝ)) := by ring
        _ = 4 * (L / (20 * (K₀ : ℝ))) :=
              mul_div_cancel_right₀ _ (by positivity : (5 : ℝ) * (K₀ : ℝ) ≠ 0)
    linarith
  have hgrid_lb : (L / (20 * (K₀ : ℝ))) ^ 3 ≤ ((islandGrid K₀ L).card : ℝ) := by
    rw [hgrid_card]; push_cast
    exact pow_le_pow_left₀ (by positivity) h2M1_lb 3
  have hgrid_ub : ((islandGrid K₀ L).card : ℝ) ≤ (L / (5 * (K₀ : ℝ))) ^ 3 := by
    rw [hgrid_card]; push_cast
    exact pow_le_pow_left₀ (by positivity) h2M1_ub 3
  have hsub_cube : islandSites K₀ r L ⊆ cube ⌊L * (r : ℝ)⌋₊ := by
    intro x hx
    obtain ⟨m, hm, hxm⟩ := Finset.mem_biUnion.mp hx
    simp only [islandGrid, cube, Fintype.mem_piFinset, Finset.mem_Icc] at hm ⊢
    simp only [islandCube, closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hxm
    intro d
    have hmd : |m d| ≤ (M_isl K₀ L : ℤ) := abs_le.mpr (hm d)
    have hxd : |x d - islandCenter K₀ r m d| ≤ (r : ℤ) :=
      abs_le.mpr ⟨by linarith [(hxm d).1], by linarith [(hxm d).2]⟩
    have hc_abs : |islandCenter K₀ r m d| ≤
        ((10 * K₀ * r : ℕ) : ℤ) * (M_isl K₀ L : ℤ) := by
      dsimp [islandCenter]
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left hmd (Nat.cast_nonneg _)
    have hx_abs_z : |x d| ≤ ((10 * K₀ * r * M_isl K₀ L + r : ℕ) : ℤ) := by
      have htri : |x d| ≤ |x d - islandCenter K₀ r m d| + |islandCenter K₀ r m d| := by
        have : x d = (x d - islandCenter K₀ r m d) + islandCenter K₀ r m d := by ring
        conv_lhs => rw [this]
        exact abs_add_le _ _
      have hcast_m : ((10 * K₀ * r * M_isl K₀ L + r : ℕ) : ℤ) =
          ((10 * K₀ * r : ℕ) : ℤ) * (M_isl K₀ L : ℤ) + (r : ℤ) := by
        rw [Nat.cast_add, Nat.cast_mul]
      rw [hcast_m]
      linarith
    have hnat_le : 10 * K₀ * r * M_isl K₀ L + r ≤ ⌊L * (r : ℝ)⌋₊ := by
      refine Nat.le_floor ?_
      push_cast
      have h1 : (10 : ℝ) * (K₀ : ℝ) * (r : ℝ) * (M_isl K₀ L : ℝ) ≤ (L / 2) * (r : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hM_fl_le
          (by positivity : (0 : ℝ) ≤ 10 * (K₀ : ℝ) * (r : ℝ))
        have hrhs : 10 * (K₀ : ℝ) * (r : ℝ) * (L / (20 * (K₀ : ℝ))) = (L / 2) * (r : ℝ) := by
          have h20_ne : (20 : ℝ) * (K₀ : ℝ) ≠ 0 := by positivity
          calc 10 * (K₀ : ℝ) * (r : ℝ) * (L / (20 * (K₀ : ℝ)))
              = ((L / (20 * (K₀ : ℝ))) * (20 * (K₀ : ℝ))) / 2 * (r : ℝ) := by ring
            _ = (L / 2) * (r : ℝ) := by rw [div_mul_cancel₀ L h20_ne]
        linarith
      have hL4 : (4 : ℝ) ≤ L := by
        have : (1000 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀
        linarith
      nlinarith
    have hz_le : |x d| ≤ (⌊L * (r : ℝ)⌋₊ : ℤ) :=
      hx_abs_z.trans (by exact_mod_cast hnat_le)
    exact abs_le.mp hz_le
  have hw_nn : ∀ x, 0 ≤ islandWeight K₀ r L x := fun x => by
    unfold islandWeight uniformWeight
    split_ifs <;> positivity
  have hw_supp : ∀ x, x ∉ islandSites K₀ r L → islandWeight K₀ r L x = 0 := fun x hx => by
    unfold islandWeight uniformWeight; simp [hx]
  have hw_sum : ∑ x ∈ islandSites K₀ r L, islandWeight K₀ r L x = 1 := by
    unfold islandWeight uniformWeight
    have hpt : ∀ x ∈ islandSites K₀ r L,
        (if x ∈ islandSites K₀ r L then ((islandSites K₀ r L).card : ℝ)⁻¹ else 0) =
        ((islandSites K₀ r L).card : ℝ)⁻¹ := fun x hx => if_pos hx
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hsites_ne)).ne'
  have hw_dens : ∀ x, islandWeight K₀ r L x ≤ (20 * (K₀ : ℝ)) ^ 3 / (L * (r : ℝ)) ^ 3 := by
    intro x
    unfold islandWeight uniformWeight
    split_ifs with hx
    · have hcard_lb : (L * (r : ℝ) / (20 * (K₀ : ℝ))) ^ 3 ≤ ((islandSites K₀ r L).card : ℝ) := by
        rw [hsites_card, Nat.cast_mul, Nat.cast_pow]
        have hr_le : (r : ℝ) ^ 3 ≤ ((2 * r + 1 : ℕ) : ℝ) ^ 3 :=
          pow_le_pow_left₀ hr_pos.le (by push_cast; linarith) 3
        calc (L * (r : ℝ) / (20 * (K₀ : ℝ))) ^ 3
            = (L / (20 * (K₀ : ℝ))) ^ 3 * (r : ℝ) ^ 3 := by
              rw [mul_div_right_comm, mul_pow]
          _ ≤ ((islandGrid K₀ L).card : ℝ) * ((2 * r + 1 : ℕ) : ℝ) ^ 3 :=
              mul_le_mul hgrid_lb hr_le (by positivity) (by positivity)
      have h1 := inv_anti₀ (by positivity) hcard_lb
      refine h1.trans_eq ?_
      rw [div_pow, inv_div]
    · positivity
  have hdecomp : ∀ f : Site → ℝ,
      ∑ x ∈ islandSites K₀ r L, islandWeight K₀ r L x * f x =
        ((islandGrid K₀ L).card : ℝ)⁻¹ *
          ∑ m ∈ islandGrid K₀ L,
            ∑ x ∈ islandCube K₀ r m, uniformWeight (islandCube K₀ r m) x * f x := by
    intro f
    unfold islandSites
    rw [Finset.sum_biUnion hpw_disj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hxm => ?_
    have hx_in : x ∈ islandSites K₀ r L := Finset.mem_biUnion.mpr ⟨m, hm, hxm⟩
    unfold islandWeight uniformWeight
    have hcard_m : (islandCube K₀ r m).card = (2 * r + 1) ^ 3 := card_closedCube_eq _ r
    simp only [hx_in, hxm, ↓reduceIte, hsites_card, hcard_m, Nat.cast_mul, mul_inv_rev]
    ring
  exact ⟨hgrid_ne, hsites_ne, hsites_card, hgrid_lb, hgrid_ub, hsub_cube,
    hw_nn, hw_supp, hw_sum, hw_dens, hdecomp⟩

/-! #### 5.2 Proposition A.12 (`order:block`) Steps 4 & 5: Cell Grid & Discrete Coarea -/

def cellCorner (M_half w_cell : ℕ) (p : Fin 3 → Fin (2 * M_half)) : Site :=
  fun d => (((p d).val : ℤ) - (M_half : ℤ)) * (w_cell : ℤ)

def cellSet (M_half w_cell : ℕ) (p : Fin 3 → Fin (2 * M_half)) : Finset Site :=
  Fintype.piFinset fun d : Fin 3 =>
    Finset.Ico (cellCorner M_half w_cell p d) (cellCorner M_half w_cell p d + (w_cell : ℤ))

lemma cellSet_properties {M_half w_cell : ℕ} (hM : 1 ≤ M_half) (hw : 1 ≤ w_cell) :
    (∀ p : Fin 3 → Fin (2 * M_half),
      (cellSet M_half w_cell p).card = w_cell ^ 3 ∧
      cellCorner M_half w_cell p ∈ cellSet M_half w_cell p ∧
      ∀ x ∈ cellSet M_half w_cell p, supDist x (cellCorner M_half w_cell p) ≤ w_cell) ∧
    (∀ p₁ p₂ : Fin 3 → Fin (2 * M_half), p₁ ≠ p₂ →
      Disjoint (cellSet M_half w_cell p₁) (cellSet M_half w_cell p₂)) ∧
    (∀ (p₁ p₂ : Fin 3 → Fin (2 * M_half)),
      DiscreteIsoperimetry.CubeAdj p₁ p₂ →
      ∀ z ∈ cellSet M_half w_cell p₁, ∀ y ∈ cellSet M_half w_cell p₂,
        supDist y z ≤ 2 * w_cell) ∧
    (∀ p₁ : Fin 3 → Fin (2 * M_half),
      ((Finset.univ.filter fun p₂ : Fin 3 → Fin (2 * M_half) =>
        DiscreteIsoperimetry.CubeAdj p₁ p₂).card : ℝ) ≤ 6) ∧
    (∀ (c : Site) (R : ℕ),
      w_cell ≤ R →
      closedCube c R ⊆ cube ((M_half - 1) * w_cell) →
      let inner := Finset.univ.filter fun p : Fin 3 → Fin (2 * M_half) =>
        cellSet M_half w_cell p ⊆ closedCube c R
      closedCube c (R - w_cell) ⊆ inner.biUnion (cellSet M_half w_cell)) := by
  have hw_z : (0 : ℤ) < (w_cell : ℤ) := by exact_mod_cast hw
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p
    have hcard : (cellSet M_half w_cell p).card = w_cell ^ 3 := by
      unfold cellSet
      rw [Fintype.card_piFinset]
      have h1 : ∀ d : Fin 3,
          (Finset.Ico (cellCorner M_half w_cell p d)
            (cellCorner M_half w_cell p d + (w_cell : ℤ))).card = w_cell := fun d => by
        rw [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast]
      simp [h1]
    have hcorner : cellCorner M_half w_cell p ∈ cellSet M_half w_cell p := by
      simp only [cellSet, Fintype.mem_piFinset, Finset.mem_Ico]
      intro d; omega
    refine ⟨hcard, hcorner, fun x hx => ?_⟩
    simp only [cellSet, Fintype.mem_piFinset, Finset.mem_Ico] at hx
    unfold supDist supNorm
    refine Finset.sup_le fun d _ => ?_
    have hd := hx d
    have habs : |(x - cellCorner M_half w_cell p) d| ≤ (w_cell : ℤ) := by
      simp only [Pi.sub_apply]; rw [abs_le]; omega
    exact Int.ofNat_le.mp ((Int.abs_eq_natAbs _).symm.trans_le habs)
  · intro p₁ p₂ hne
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    apply hne; funext d
    simp only [cellSet, Fintype.mem_piFinset, Finset.mem_Ico, cellCorner] at hx1 hx2
    have h1 := hx1 d
    have h2 := hx2 d
    ext
    by_contra hval
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · have hle : ((p₁ d).val : ℤ) + 1 ≤ ((p₂ d).val : ℤ) := by omega
      have hm := mul_le_mul_of_nonneg_right
        (show ((p₁ d).val : ℤ) - (M_half : ℤ) + 1 ≤ ((p₂ d).val : ℤ) - (M_half : ℤ) by omega)
        hw_z.le
      nlinarith
    · have hle : ((p₂ d).val : ℤ) + 1 ≤ ((p₁ d).val : ℤ) := by omega
      have hm := mul_le_mul_of_nonneg_right
        (show ((p₂ d).val : ℤ) - (M_half : ℤ) + 1 ≤ ((p₁ d).val : ℤ) - (M_half : ℤ) by omega)
        hw_z.le
      nlinarith
  · intro p₁ p₂ hadj z hz y hy
    obtain ⟨i, hsame, hstep⟩ := hadj
    simp only [cellSet, Fintype.mem_piFinset, Finset.mem_Ico] at hz hy
    unfold supDist supNorm
    refine Finset.sup_le fun d _ => ?_
    have hzd := hz d
    have hyd := hy d
    have habs : |(y - z) d| ≤ ((2 * w_cell : ℕ) : ℤ) := by
      simp only [Pi.sub_apply]; push_cast
      by_cases hdi : d = i
      · subst hdi
        dsimp [cellCorner] at hzd hyd
        rcases hstep with h1 | h1
        · have hc : (((p₂ d).val : ℤ) - (M_half : ℤ)) * (w_cell : ℤ) =
              (((p₁ d).val : ℤ) - (M_half : ℤ)) * (w_cell : ℤ) + (w_cell : ℤ) := by
            have : ((p₂ d).val : ℤ) = ((p₁ d).val : ℤ) + 1 := by exact_mod_cast h1.symm
            rw [this]; ring
          rw [abs_le]; omega
        · have hc : (((p₁ d).val : ℤ) - (M_half : ℤ)) * (w_cell : ℤ) =
              (((p₂ d).val : ℤ) - (M_half : ℤ)) * (w_cell : ℤ) + (w_cell : ℤ) := by
            have : ((p₁ d).val : ℤ) = ((p₂ d).val : ℤ) + 1 := by exact_mod_cast h1.symm
            rw [this]; ring
          rw [abs_le]; omega
      · have heq_c : cellCorner M_half w_cell p₁ d = cellCorner M_half w_cell p₂ d := by
          dsimp [cellCorner]; rw [hsame d hdi]
        rw [abs_le]; omega
    exact Int.ofNat_le.mp ((Int.abs_eq_natAbs _).symm.trans_le habs)
  · intro p₁
    -- Map each adjacent `p₂` injectively into `Fin 3 × Bool`:
    let dirFn (p₂ : Fin 3 → Fin (2 * M_half)) : Fin 3 × Bool :=
      if p₂ 0 ≠ p₁ 0 then (0, decide ((p₁ 0).val < (p₂ 0).val))
      else if p₂ 1 ≠ p₁ 1 then (1, decide ((p₁ 1).val < (p₂ 1).val))
      else (2, decide ((p₁ 2).val < (p₂ 2).val))
    have hinj : Set.InjOn dirFn
        (Finset.univ.filter fun p₂ : Fin 3 → Fin (2 * M_half) =>
          DiscreteIsoperimetry.CubeAdj p₁ p₂) := by
      intro p₂ hp₂ p₃ hp₃ hEq
      have hadj₂ := (Finset.mem_filter.mp hp₂).2
      have hadj₃ := (Finset.mem_filter.mp hp₃).2
      obtain ⟨i₂, hsame₂, hstep₂⟩ := hadj₂
      obtain ⟨i₃, hsame₃, hstep₃⟩ := hadj₃
      have hdir : ∀ (q : Fin 3 → Fin (2 * M_half)) (i : Fin 3),
          (∀ j ≠ i, p₁ j = q j) →
          ((p₁ i).val + 1 = (q i).val ∨ (q i).val + 1 = (p₁ i).val) →
          dirFn q = (i, decide ((p₁ i).val < (q i).val)) := by
        intro q i hs hst
        have hne_i : q i ≠ p₁ i := by intro h; rw [h] at hst; omega
        fin_cases i
        · change dirFn q = (0, decide ((p₁ 0).val < (q 0).val))
          change q 0 ≠ p₁ 0 at hne_i
          dsimp [dirFn]; rw [if_pos hne_i]
        · change dirFn q = (1, decide ((p₁ 1).val < (q 1).val))
          change q 1 ≠ p₁ 1 at hne_i
          have h0 : ¬ (q 0 ≠ p₁ 0) := not_not.mpr (hs 0 (by decide)).symm
          dsimp [dirFn]; rw [if_neg h0, if_pos hne_i]
        · change dirFn q = (2, decide ((p₁ 2).val < (q 2).val))
          have h0 : ¬ (q 0 ≠ p₁ 0) := not_not.mpr (hs 0 (by decide)).symm
          have h1 : ¬ (q 1 ≠ p₁ 1) := not_not.mpr (hs 1 (by decide)).symm
          dsimp [dirFn]; rw [if_neg h0, if_neg h1]
      rw [hdir p₂ i₂ hsame₂ hstep₂, hdir p₃ i₃ hsame₃ hstep₃] at hEq
      have hi : i₂ = i₃ := congrArg Prod.fst hEq
      subst hi
      have hb : decide ((p₁ i₂).val < (p₂ i₂).val) = decide ((p₁ i₂).val < (p₃ i₂).val) :=
        congrArg Prod.snd hEq
      funext j
      by_cases hji : j = i₂
      · subst hji; ext
        rcases hstep₂ with h2 | h2 <;> rcases hstep₃ with h3 | h3
        · omega
        · exfalso; simp [show (p₁ j).val < (p₂ j).val by omega,
            show ¬ ((p₁ j).val < (p₃ j).val) by omega] at hb
        · exfalso; simp [show ¬ ((p₁ j).val < (p₂ j).val) by omega,
            show (p₁ j).val < (p₃ j).val by omega] at hb
        · omega
      · rw [← hsame₂ j hji, ← hsame₃ j hji]
    have hcard_le := Finset.card_le_card_of_injOn dirFn (fun _ _ => Finset.mem_univ _) hinj
    have h6 : (Finset.univ : Finset (Fin 3 × Bool)).card = 6 := by decide
    rw [h6] at hcard_le
    exact_mod_cast hcard_le
  · intro c R hwR hsub_M inner x hx
    have hxR : x ∈ closedCube c R :=
      AppA1Local261GProof.closedCube_mono c (Nat.sub_le R w_cell) hx
    have hxM := hsub_M hxR
    simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc] at hxM
    -- Construct `p : Fin 3 → Fin (2 * M_half)` containing `x`:
    have hcoord_p : ∀ d : Fin 3,
        0 ≤ x d + (M_half : ℤ) * (w_cell : ℤ) ∧
        x d + (M_half : ℤ) * (w_cell : ℤ) < ((2 * M_half : ℕ) : ℤ) * (w_cell : ℤ) := by
      intro d
      have hd := hxM d
      have h1 : (((M_half - 1) * w_cell : ℕ) : ℤ) =
          (M_half : ℤ) * (w_cell : ℤ) - (w_cell : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_sub hM, Nat.cast_one]; ring
      rw [h1] at hd
      have h2m : ((2 * M_half : ℕ) : ℤ) * (w_cell : ℤ) =
          2 * ((M_half : ℤ) * (w_cell : ℤ)) := by push_cast; ring
      rw [h2m]
      omega
    let idx (d : Fin 3) : ℕ := ((x d + (M_half : ℤ) * (w_cell : ℤ)) / (w_cell : ℤ)).toNat
    have hidx_lt : ∀ d : Fin 3, idx d < 2 * M_half := by
      intro d
      obtain ⟨h0, hlt⟩ := hcoord_p d
      have hdiv_nn : 0 ≤ (x d + (M_half : ℤ) * (w_cell : ℤ)) / (w_cell : ℤ) :=
        Int.ediv_nonneg h0 hw_z.le
      have hdiv_lt : (x d + (M_half : ℤ) * (w_cell : ℤ)) / (w_cell : ℤ) < ((2 * M_half : ℕ) : ℤ) :=
        Int.ediv_lt_of_lt_mul hw_z hlt
      have hcast : ((idx d : ℕ) : ℤ) = (x d + (M_half : ℤ) * (w_cell : ℤ)) / (w_cell : ℤ) :=
        Int.toNat_of_nonneg hdiv_nn
      exact Int.ofNat_lt.mp (hcast.trans_lt hdiv_lt)
    let p : Fin 3 → Fin (2 * M_half) := fun d => ⟨idx d, hidx_lt d⟩
    have hxp : x ∈ cellSet M_half w_cell p := by
      simp only [cellSet, Fintype.mem_piFinset, Finset.mem_Ico, cellCorner, p]
      intro d
      obtain ⟨h0, _⟩ := hcoord_p d
      have hdiv_nn : 0 ≤ (x d + (M_half : ℤ) * (w_cell : ℤ)) / (w_cell : ℤ) :=
        Int.ediv_nonneg h0 hw_z.le
      have hcast : ((idx d : ℕ) : ℤ) = (x d + (M_half : ℤ) * (w_cell : ℤ)) / (w_cell : ℤ) :=
        Int.toNat_of_nonneg hdiv_nn
      rw [hcast]
      have hmod0 : 0 ≤ (x d + (M_half : ℤ) * (w_cell : ℤ)) % (w_cell : ℤ) :=
        Int.emod_nonneg _ hw_z.ne'
      have hmod1 : (x d + (M_half : ℤ) * (w_cell : ℤ)) % (w_cell : ℤ) < (w_cell : ℤ) :=
        Int.emod_lt_of_pos _ hw_z
      have hediv := Int.mul_ediv_add_emod (x d + (M_half : ℤ) * (w_cell : ℤ)) (w_cell : ℤ)
      have hmul_c :
          (((x d + (M_half : ℤ) * (w_cell : ℤ)) / (w_cell : ℤ) - (M_half : ℤ)) * (w_cell : ℤ)) =
          (w_cell : ℤ) * ((x d + (M_half : ℤ) * (w_cell : ℤ)) / (w_cell : ℤ)) -
            (M_half : ℤ) * (w_cell : ℤ) := by ring
      rw [hmul_c]
      omega
    have hp_inner : p ∈ inner := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, fun y hy => ?_⟩
      simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
      simp only [cellSet, Fintype.mem_piFinset, Finset.mem_Ico] at hxp hy
      intro d
      have h1 := hx d
      have h2 := hxp d
      have h3 := hy d
      have hsub_cast : ((R - w_cell : ℕ) : ℤ) = (R : ℤ) - (w_cell : ℤ) := Nat.cast_sub hwR
      rw [hsub_cast] at h1
      omega
    exact Finset.mem_biUnion.mpr ⟨p, hp_inner, hxp⟩

set_option maxHeartbeats 800000 in
/-- **Proposition A.12 (`order:block`) Steps 4 & 5 combinatorial & coarea reduction:** -/
lemma prop_A_12_cells_and_surface
    {K₀ r M_half w_cell : ℕ} {L L' ϱ m : ℝ}
    (hK₀ : 1000 ≤ K₀) (hr1 : 1 ≤ r) (hM_half : 1 ≤ M_half)
    (hw_cell : 1 ≤ w_cell) (hw_le_r2 : 2 * w_cell ≤ r)
    (hL_big : 40 * (K₀ : ℝ) ≤ L) (hLL' : L ≤ L')
    (hϱ_pos : 0 < ϱ) (hϱ_small : 3 * ϱ ≤ (1 / 3200 : ℝ))
    (hw_lb : (1 / 2 : ℝ) * (ϱ * (r : ℝ)) ≤ (w_cell : ℝ))
    (hw_ub : (w_cell : ℝ) ≤ ϱ * (r : ℝ))
    (hm_pos : 0 < m)
    (hsub_M : cube ⌊L' * (r : ℝ)⌋₊ ⊆ cube ((M_half - 1) * w_cell))
    (ρ_site : Site → ℝ) (q_cell : (Fin 3 → Fin (2 * M_half)) → ℝ)
    (hq_nn : ∀ p, 0 ≤ q_cell p)
    (hdens_L : (1 / 800 : ℝ) ≤
      ∑ x ∈ (islandSites K₀ r L).filter (fun x => ρ_site x ≤ 1 - (1 / 200 : ℝ)),
        islandWeight K₀ r L x)
    (hdens_L' : (1 / 3 : ℝ) ≤
      ∑ x ∈ (islandSites K₀ r L').filter (fun x => 1 - (1 / 1000 : ℝ) ≤ ρ_site x),
        islandWeight K₀ r L' x)
    (hloc_in : ∀ (p : Fin 3 → Fin (2 * M_half)) (E_sub : Finset Site),
      E_sub ⊆ cellSet M_half w_cell p →
      ((1 / 3200 : ℝ) * (w_cell ^ 3 : ℝ) ≤ (E_sub.card : ℝ)) →
      m ^ 2 * |(∑ x ∈ E_sub, uniformWeight E_sub x * ρ_site x) -
          (∑ y ∈ cellSet M_half w_cell p, uniformWeight (cellSet M_half w_cell p) y * ρ_site y)| ≤
        q_cell p)
    (hloc_adj : ∀ p₁ p₂ : Fin 3 → Fin (2 * M_half),
      DiscreteIsoperimetry.CubeAdj p₁ p₂ →
      m ^ 2 * |(∑ x ∈ cellSet M_half w_cell p₁, uniformWeight (cellSet M_half w_cell p₁) x * ρ_site x) -
          (∑ y ∈ cellSet M_half w_cell p₂, uniformWeight (cellSet M_half w_cell p₂) y * ρ_site y)| ≤
        q_cell p₁) :
    let c_cell : ℝ := (1 / 1600 : ℝ) * (20 * (K₀ : ℝ)) ^ (-(3 : ℝ))
    let c₂ : ℝ := min ((1 / 4000 : ℝ) * c_cell) ((1 / 36000 : ℝ) * (c_cell / 2) ^ ((2 : ℝ) / 3))
    c₂ * m ^ 2 * ϱ ^ (-(2 : ℝ)) * L ^ 2 ≤
      ∑ p : Fin 3 → Fin (2 * M_half), q_cell p := by
  intro c_cell c₂
  obtain ⟨hcell_basic, hcell_disj, _, hcell_deg, hcell_inner⟩ :=
    cellSet_properties hM_half hw_cell
  have hL_pos : 0 < L := by
    have : (1000 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀
    linarith
  have hL'_big : 40 * (K₀ : ℝ) ≤ L' := hL_big.trans hLL'
  have hprop_L := islandGrid_properties (r := r) hK₀ hr1 hL_big
  have hprop_L' := islandGrid_properties (r := r) hK₀ hr1 hL'_big
  have hcube_mono_LL' : cube ⌊L * (r : ℝ)⌋₊ ⊆ cube ⌊L' * (r : ℝ)⌋₊ := by
    have hfl : ⌊L * (r : ℝ)⌋₊ ≤ ⌊L' * (r : ℝ)⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right hLL' (Nat.cast_nonneg r))
    intro x hx
    simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
    intro d; exact ⟨by linarith [(hx d).1, Int.ofNat_le.mpr hfl],
      by linarith [(hx d).2, Int.ofNat_le.mpr hfl]⟩
  let ρ_bar (p : Fin 3 → Fin (2 * M_half)) : ℝ :=
    ∑ y ∈ cellSet M_half w_cell p, uniformWeight (cellSet M_half w_cell p) y * ρ_site y
  let innerCells (m_i : Site) : Finset (Fin 3 → Fin (2 * M_half)) :=
    Finset.univ.filter fun p => cellSet M_half w_cell p ⊆ islandCube K₀ r m_i
  have hw_le_r : w_cell ≤ r := by omega
  have hw3_pos : (0 : ℝ) < ((w_cell ^ 3 : ℕ) : ℝ) := by positivity
  -- Per-island interior cell count `≥ ϱ⁻³` and shell miss `≤ 3 * ϱ * (2 * r + 1)^3`:
  have hisl_inner : ∀ {L_cur : ℝ}, 40 * (K₀ : ℝ) ≤ L_cur → L_cur ≤ L' →
      ∀ m_i ∈ islandGrid K₀ L_cur,
        closedCube (islandCenter K₀ r m_i) (r - w_cell) ⊆
          (innerCells m_i).biUnion (cellSet M_half w_cell) ∧
        ϱ ^ (-(3 : ℝ)) ≤ ((innerCells m_i).card : ℝ) ∧
        (((islandCube K₀ r m_i \ (innerCells m_i).biUnion (cellSet M_half w_cell)).card : ℕ) : ℝ) ≤
          (1 / 3200 : ℝ) * (((2 * r + 1) ^ 3 : ℕ) : ℝ) := by
    intro L_cur hLc1 hLc2 m_i hm_i
    have hprop_c := islandGrid_properties (r := r) hK₀ hr1 hLc1
    have hcube_mono_c : cube ⌊L_cur * (r : ℝ)⌋₊ ⊆ cube ⌊L' * (r : ℝ)⌋₊ := by
      have hfl : ⌊L_cur * (r : ℝ)⌋₊ ≤ ⌊L' * (r : ℝ)⌋₊ :=
        Nat.floor_mono (mul_le_mul_of_nonneg_right hLc2 (Nat.cast_nonneg r))
      intro x hx
      simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
      intro d; exact ⟨by linarith [(hx d).1, Int.ofNat_le.mpr hfl],
        by linarith [(hx d).2, Int.ofNat_le.mpr hfl]⟩
    have hisl_sub_M : islandCube K₀ r m_i ⊆ cube ((M_half - 1) * w_cell) :=
      (Finset.subset_biUnion_of_mem (islandCube K₀ r) hm_i).trans
        (hprop_c.2.2.2.2.2.1.trans (hcube_mono_c.trans hsub_M))
    have hsub_in := hcell_inner (islandCenter K₀ r m_i) r hw_le_r hisl_sub_M
    have hbi_sub : (innerCells m_i).biUnion (cellSet M_half w_cell) ⊆ islandCube K₀ r m_i :=
      Finset.biUnion_subset.mpr fun p hp => (Finset.mem_filter.mp hp).2
    have hpw_c : Set.PairwiseDisjoint (innerCells m_i : Set (Fin 3 → Fin (2 * M_half)))
        (cellSet M_half w_cell) := fun p₁ _ p₂ _ hne => hcell_disj p₁ p₂ hne
    have hbi_card : ((innerCells m_i).biUnion (cellSet M_half w_cell)).card =
        (innerCells m_i).card * w_cell ^ 3 := by
      rw [Finset.card_biUnion hpw_c]
      rw [Finset.sum_congr rfl fun p _ => (hcell_basic p).1, Finset.sum_const, smul_eq_mul]
    -- 1. `ϱ ^ (-3) ≤ (innerCells m_i).card`:
    have hr_sub_ge : r ≤ 2 * (r - w_cell) + 1 := by omega
    have hcard_ge_r3 : r ^ 3 ≤ (innerCells m_i).card * w_cell ^ 3 := by
      calc r ^ 3 ≤ (2 * (r - w_cell) + 1) ^ 3 := Nat.pow_le_pow_left hr_sub_ge 3
        _ = (closedCube (islandCenter K₀ r m_i) (r - w_cell)).card := (card_closedCube_eq _ _).symm
        _ ≤ ((innerCells m_i).biUnion (cellSet M_half w_cell)).card := Finset.card_le_card hsub_in
        _ = (innerCells m_i).card * w_cell ^ 3 := hbi_card
    have hcard_lb : ϱ ^ (-(3 : ℝ)) ≤ ((innerCells m_i).card : ℝ) := by
      have h1 : (r : ℝ) ^ 3 ≤ ((innerCells m_i).card : ℝ) * (w_cell : ℝ) ^ 3 := by
        exact_mod_cast hcard_ge_r3
      have h2 : ((innerCells m_i).card : ℝ) * (w_cell : ℝ) ^ 3 ≤
          ((innerCells m_i).card : ℝ) * ((ϱ * (r : ℝ)) ^ 3) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw_ub 3) (Nat.cast_nonneg _)
      have h3 : (r : ℝ) ^ 3 ≤ ((innerCells m_i).card : ℝ) * ϱ ^ 3 * (r : ℝ) ^ 3 := by
        calc (r : ℝ) ^ 3 ≤ ((innerCells m_i).card : ℝ) * ((ϱ * (r : ℝ)) ^ 3) := h1.trans h2
          _ = ((innerCells m_i).card : ℝ) * ϱ ^ 3 * (r : ℝ) ^ 3 := by ring
      have h4 : 1 ≤ ((innerCells m_i).card : ℝ) * ϱ ^ 3 :=
        le_of_mul_le_mul_right (by simpa only [one_mul] using h3)
          (pow_pos (Nat.cast_pos.mpr (by omega)) 3)
      rw [Real.rpow_neg hϱ_pos.le, Real.rpow_ofNat, inv_eq_one_div, div_le_iff₀ (pow_pos hϱ_pos 3)]
      exact h4
    -- 2. Shell difference `≤ 3 * ϱ * (2 * r + 1)^3 ≤ (1 / 3200) * (2 * r + 1)^3`:
    have hsdiff_le :
        (islandCube K₀ r m_i \ (innerCells m_i).biUnion (cellSet M_half w_cell)).card ≤
        (2 * r + 1) ^ 3 - (2 * (r - w_cell) + 1) ^ 3 := by
      have hsub_sdiff :
          islandCube K₀ r m_i \ (innerCells m_i).biUnion (cellSet M_half w_cell) ⊆
          islandCube K₀ r m_i \ closedCube (islandCenter K₀ r m_i) (r - w_cell) :=
        Finset.sdiff_subset_sdiff Finset.Subset.rfl hsub_in
      calc (islandCube K₀ r m_i \ (innerCells m_i).biUnion (cellSet M_half w_cell)).card
          ≤ (islandCube K₀ r m_i \ closedCube (islandCenter K₀ r m_i) (r - w_cell)).card :=
            Finset.card_le_card hsub_sdiff
        _ = (islandCube K₀ r m_i).card - (closedCube (islandCenter K₀ r m_i) (r - w_cell)).card := by
            unfold islandCube
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr
              (AppA1Local261GProof.closedCube_mono _ (Nat.sub_le r w_cell))]
        _ = (2 * r + 1) ^ 3 - (2 * (r - w_cell) + 1) ^ 3 := by
            unfold islandCube
            rw [card_closedCube_eq, card_closedCube_eq]
    have hdiff_real :
        (((2 * r + 1) ^ 3 - (2 * (r - w_cell) + 1) ^ 3 : ℕ) : ℝ) ≤
        (1 / 3200 : ℝ) * (((2 * r + 1) ^ 3 : ℕ) : ℝ) := by
      have hle_pow : (2 * (r - w_cell) + 1) ^ 3 ≤ (2 * r + 1) ^ 3 :=
        Nat.pow_le_pow_left (by omega) 3
      rw [Nat.cast_sub hle_pow]
      have hcast_sub : ((r - w_cell : ℕ) : ℝ) = (r : ℝ) - (w_cell : ℝ) := Nat.cast_sub hw_le_r
      push_cast; rw [hcast_sub]
      set A_s : ℝ := 2 * (r : ℝ) + 1
      set B_s : ℝ := 2 * (w_cell : ℝ)
      have hB_le_A : B_s ≤ A_s := by dsimp [A_s, B_s]; linarith [show (w_cell : ℝ) ≤ (r : ℝ) by exact_mod_cast hw_le_r]
      have hB_nn : 0 ≤ B_s := by dsimp [B_s]; positivity
      have hcub : A_s ^ 3 - (A_s - B_s) ^ 3 ≤ 3 * B_s * A_s ^ 2 := by
        have hid : 3 * B_s * A_s ^ 2 - (A_s ^ 3 - (A_s - B_s) ^ 3) =
            B_s ^ 2 * (3 * A_s - B_s) := by ring
        nlinarith [sq_nonneg B_s]
      have h3BA : 3 * B_s * A_s ^ 2 ≤ 3 * ϱ * A_s ^ 3 := by
        have h2r_le_A : 2 * (r : ℝ) ≤ A_s := by dsimp [A_s]; linarith
        have hB_le_ϱA : B_s ≤ ϱ * A_s := by
          dsimp [B_s]
          calc 2 * (w_cell : ℝ) ≤ 2 * (ϱ * (r : ℝ)) := mul_le_mul_of_nonneg_left hw_ub zero_le_two
            _ = ϱ * (2 * (r : ℝ)) := by ring
            _ ≤ ϱ * A_s := mul_le_mul_of_nonneg_left h2r_le_A hϱ_pos.le
        calc 3 * B_s * A_s ^ 2 = 3 * A_s ^ 2 * B_s := by ring
          _ ≤ 3 * A_s ^ 2 * (ϱ * A_s) := mul_le_mul_of_nonneg_left hB_le_ϱA (by positivity)
          _ = 3 * ϱ * A_s ^ 3 := by ring
      have heq_sub : 2 * ((r : ℝ) - (w_cell : ℝ)) + 1 = A_s - B_s := by dsimp [A_s, B_s]; ring
      rw [heq_sub]
      calc A_s ^ 3 - (A_s - B_s) ^ 3
          ≤ 3 * ϱ * A_s ^ 3 := hcub.trans h3BA
        _ ≤ (1 / 3200 : ℝ) * A_s ^ 3 :=
            mul_le_mul_of_nonneg_right hϱ_small (by dsimp [A_s]; positivity)
    exact ⟨hsub_in, hcard_lb, (Nat.cast_le.mpr hsdiff_le).trans hdiff_real⟩
  -- Reusable averaging helper extracting `≥ (f_good) * 𝒞.card` good cells from site density `p_0`:
  have hgood_cells : ∀ (L_cur p_0 thr f_good : ℝ) (pred : Site → Prop) [DecidablePred pred],
      40 * (K₀ : ℝ) ≤ L_cur → L_cur ≤ L' →
      p_0 ≤ (∑ x ∈ (islandSites K₀ r L_cur).filter pred, islandWeight K₀ r L_cur x) →
      0 < thr → thr ≤ 1 → 0 ≤ f_good →
      f_good + thr ≤ p_0 - (1 / 3200 : ℝ) →
      let 𝒞 := (islandGrid K₀ L_cur).biUnion innerCells
      let 𝒞_good := 𝒞.filter fun p =>
        thr * ((w_cell ^ 3 : ℕ) : ℝ) ≤ (((cellSet M_half w_cell p).filter pred).card : ℝ)
      ((islandGrid K₀ L_cur).card : ℝ) * ϱ ^ (-(3 : ℝ)) ≤ (𝒞.card : ℝ) ∧
      f_good * (𝒞.card : ℝ) ≤ (𝒞_good.card : ℝ) := by
    intro L_cur p_0 thr f_good pred _ hLc1 hLc2 hp0 hthr0 hthr1 hfg0 hfg 𝒞 𝒞_good
    have hprop_c := islandGrid_properties (r := r) hK₀ hr1 hLc1
    have hK₀_1 : 1 ≤ K₀ := by omega
    have hpw_inner : Set.PairwiseDisjoint (islandGrid K₀ L_cur : Set Site) innerCells := by
      intro m₁ _ m₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
      have hs1 := (Finset.mem_filter.mp hp₁).2 (hcell_basic p).2.1
      have hs2 := (Finset.mem_filter.mp hp₂).2 (hcell_basic p).2.1
      exact Finset.disjoint_left.mp
        ((islandCube_disjoint_of_ne hK₀_1 hr1 hne).mono_right
          (AppA1Local261GProof.closedCube_mono _ (by nlinarith))) hs1 hs2
    have h𝒞_card_lb : ((islandGrid K₀ L_cur).card : ℝ) * ϱ ^ (-(3 : ℝ)) ≤ (𝒞.card : ℝ) := by
      dsimp [𝒞]
      rw [Finset.card_biUnion hpw_inner, Nat.cast_sum]
      calc ((islandGrid K₀ L_cur).card : ℝ) * ϱ ^ (-(3 : ℝ))
          = ∑ _m ∈ islandGrid K₀ L_cur, ϱ ^ (-(3 : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ m ∈ islandGrid K₀ L_cur, ((innerCells m).card : ℝ) :=
            Finset.sum_le_sum fun m hm => (hisl_inner hLc1 hLc2 m hm).2.1
    -- Convert `hp0` to site cardinality:
    have hsites_card_pos : (0 : ℝ) < ((islandSites K₀ r L_cur).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr hprop_c.2.1)
    have hp0_card :
        p_0 * ((islandSites K₀ r L_cur).card : ℝ) ≤
        (((islandSites K₀ r L_cur).filter pred).card : ℝ) := by
      have hw_eq : (∑ x ∈ (islandSites K₀ r L_cur).filter pred, islandWeight K₀ r L_cur x) =
          (((islandSites K₀ r L_cur).filter pred).card : ℝ) *
            ((islandSites K₀ r L_cur).card : ℝ)⁻¹ := by
        unfold islandWeight uniformWeight
        have hpt : ∀ x ∈ (islandSites K₀ r L_cur).filter pred,
            (if x ∈ islandSites K₀ r L_cur then ((islandSites K₀ r L_cur).card : ℝ)⁻¹ else 0) =
            ((islandSites K₀ r L_cur).card : ℝ)⁻¹ :=
          fun x hx => if_pos (Finset.mem_filter.mp hx).1
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
      rw [hw_eq] at hp0
      have hm := mul_le_mul_of_nonneg_right hp0 hsites_card_pos.le
      rwa [mul_assoc, inv_mul_cancel₀ hsites_card_pos.ne', mul_one] at hm
    let U_in := 𝒞.biUnion (cellSet M_half w_cell)
    have hU_in_sub : U_in ⊆ islandSites K₀ r L_cur := by
      dsimp [U_in, 𝒞]; unfold islandSites
      intro x hx
      obtain ⟨p, hp, hxp⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨m, hm, hpm⟩ := Finset.mem_biUnion.mp hp
      exact Finset.mem_biUnion.mpr ⟨m, hm, (Finset.mem_filter.mp hpm).2 hxp⟩
    have hU_in_card : U_in.card = 𝒞.card * w_cell ^ 3 := by
      dsimp [U_in]
      rw [Finset.card_biUnion (fun p₁ _ p₂ _ hne => hcell_disj p₁ p₂ hne)]
      rw [Finset.sum_congr rfl fun p _ => (hcell_basic p).1, Finset.sum_const, smul_eq_mul]
    have hsdiff_tot :
        (((islandSites K₀ r L_cur \ U_in).card : ℕ) : ℝ) ≤
        (1 / 3200 : ℝ) * ((islandSites K₀ r L_cur).card : ℝ) := by
      have hsub_sd :
          islandSites K₀ r L_cur \ U_in ⊆
          (islandGrid K₀ L_cur).biUnion fun m =>
            islandCube K₀ r m \ (innerCells m).biUnion (cellSet M_half w_cell) := by
        intro x hx
        obtain ⟨hx_isl, hx_not⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨m, hm, hxm⟩ := Finset.mem_biUnion.mp hx_isl
        refine Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_sdiff.mpr ⟨hxm, fun h_in => hx_not ?_⟩⟩
        obtain ⟨p, hp, hxp⟩ := Finset.mem_biUnion.mp h_in
        exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_biUnion.mpr ⟨m, hm, hp⟩, hxp⟩
      calc (((islandSites K₀ r L_cur \ U_in).card : ℕ) : ℝ)
          ≤ (((islandGrid K₀ L_cur).biUnion fun m =>
              islandCube K₀ r m \ (innerCells m).biUnion (cellSet M_half w_cell)).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hsub_sd)
        _ ≤ ∑ m ∈ islandGrid K₀ L_cur,
              (((islandCube K₀ r m \ (innerCells m).biUnion (cellSet M_half w_cell)).card : ℕ) : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _m ∈ islandGrid K₀ L_cur, (1 / 3200 : ℝ) * (((2 * r + 1) ^ 3 : ℕ) : ℝ) :=
            Finset.sum_le_sum fun m hm => (hisl_inner hLc1 hLc2 m hm).2.2
        _ = (1 / 3200 : ℝ) * ((islandSites K₀ r L_cur).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, hprop_c.2.2.1, Nat.cast_mul]; ring
    have hpred_in :
        (p_0 - (1 / 3200 : ℝ)) * ((𝒞.card : ℝ) * ((w_cell ^ 3 : ℕ) : ℝ)) ≤
        ((U_in.filter pred).card : ℝ) := by
      have hcov_f : (islandSites K₀ r L_cur).filter pred ⊆
          U_in.filter pred ∪ (islandSites K₀ r L_cur \ U_in) := by
        intro x hx
        obtain ⟨hx_s, hpx⟩ := Finset.mem_filter.mp hx
        by_cases hxu : x ∈ U_in
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxu, hpx⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx_s, hxu⟩)
      have hcard_u : (((islandSites K₀ r L_cur).filter pred).card : ℝ) ≤
          ((U_in.filter pred).card : ℝ) + (((islandSites K₀ r L_cur \ U_in).card : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcov_f).trans (Finset.card_union_le _ _)
      have hU_le_isl : (𝒞.card : ℝ) * ((w_cell ^ 3 : ℕ) : ℝ) ≤
          ((islandSites K₀ r L_cur).card : ℝ) := by
        rw [← Nat.cast_mul, ← hU_in_card]
        exact Nat.cast_le.mpr (Finset.card_le_card hU_in_sub)
      have hp_diff_nn : 0 ≤ p_0 - (1 / 3200 : ℝ) := by linarith [hfg, hfg0, hthr0]
      calc (p_0 - (1 / 3200 : ℝ)) * ((𝒞.card : ℝ) * ((w_cell ^ 3 : ℕ) : ℝ))
          ≤ (p_0 - (1 / 3200 : ℝ)) * ((islandSites K₀ r L_cur).card : ℝ) :=
            mul_le_mul_of_nonneg_left hU_le_isl hp_diff_nn
        _ ≤ ((U_in.filter pred).card : ℝ) := by linarith [hp0_card, hsdiff_tot, hcard_u]
    -- Upper bound `(U_in.filter pred).card` via `𝒞_good` and `𝒞 \ 𝒞_good`:
    have hU_filter_ub :
        ((U_in.filter pred).card : ℝ) ≤
        ((𝒞_good.card : ℝ) + thr * (𝒞.card : ℝ)) * ((w_cell ^ 3 : ℕ) : ℝ) := by
      have heq_bi : U_in.filter pred = 𝒞.biUnion (fun p => (cellSet M_half w_cell p).filter pred) := by
        ext x; simp only [U_in, Finset.mem_filter, Finset.mem_biUnion]
        exact ⟨fun ⟨⟨p, hp, hxp⟩, hpx⟩ => ⟨p, hp, hxp, hpx⟩,
          fun ⟨p, hp, hxp, hpx⟩ => ⟨⟨p, hp, hxp⟩, hpx⟩⟩
      have hpw_f : Set.PairwiseDisjoint (𝒞 : Set (Fin 3 → Fin (2 * M_half)))
          (fun p => (cellSet M_half w_cell p).filter pred) :=
        fun p₁ _ p₂ _ hne => (hcell_disj p₁ p₂ hne).mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [heq_bi, Finset.card_biUnion hpw_f, Nat.cast_sum]
      rw [← Finset.sum_filter_add_sum_filter_not 𝒞
        (fun p => thr * ((w_cell ^ 3 : ℕ) : ℝ) ≤ (((cellSet M_half w_cell p).filter pred).card : ℝ))]
      have h1 : (∑ p ∈ 𝒞_good, (((cellSet M_half w_cell p).filter pred).card : ℝ)) ≤
          (𝒞_good.card : ℝ) * ((w_cell ^ 3 : ℕ) : ℝ) := by
        calc (∑ p ∈ 𝒞_good, (((cellSet M_half w_cell p).filter pred).card : ℝ))
            ≤ ∑ _p ∈ 𝒞_good, ((w_cell ^ 3 : ℕ) : ℝ) :=
              Finset.sum_le_sum fun p _ => by
                rw [← (hcell_basic p).1]
                exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
          _ = (𝒞_good.card : ℝ) * ((w_cell ^ 3 : ℕ) : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      let 𝒞_bad := 𝒞.filter fun p =>
        ¬ (thr * ((w_cell ^ 3 : ℕ) : ℝ) ≤ (((cellSet M_half w_cell p).filter pred).card : ℝ))
      have h2 : (∑ p ∈ 𝒞_bad, (((cellSet M_half w_cell p).filter pred).card : ℝ)) ≤
          thr * (𝒞.card : ℝ) * ((w_cell ^ 3 : ℕ) : ℝ) := by
        calc (∑ p ∈ 𝒞_bad, (((cellSet M_half w_cell p).filter pred).card : ℝ))
            ≤ ∑ _p ∈ 𝒞_bad, thr * ((w_cell ^ 3 : ℕ) : ℝ) :=
              Finset.sum_le_sum fun p hp => le_of_not_ge (Finset.mem_filter.mp hp).2
          _ = (𝒞_bad.card : ℝ) * (thr * ((w_cell ^ 3 : ℕ) : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (𝒞.card : ℝ) * (thr * ((w_cell ^ 3 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _)))
                (by positivity)
          _ = thr * (𝒞.card : ℝ) * ((w_cell ^ 3 : ℕ) : ℝ) := by ring
      linarith
    refine ⟨h𝒞_card_lb, ?_⟩
    have hpred_in' :
        ((p_0 - (1 / 3200 : ℝ)) * (𝒞.card : ℝ)) * ((w_cell ^ 3 : ℕ) : ℝ) ≤
        ((U_in.filter pred).card : ℝ) := by rwa [mul_assoc]
    have hcomb : (p_0 - (1 / 3200 : ℝ)) * (𝒞.card : ℝ) ≤ (𝒞_good.card : ℝ) + thr * (𝒞.card : ℝ) :=
      le_of_mul_le_mul_right (hpred_in'.trans hU_filter_ub) hw3_pos
    have h𝒞_nn : (0 : ℝ) ≤ (𝒞.card : ℝ) := Nat.cast_nonneg 𝒞.card
    have hmul_fg : (f_good + thr) * (𝒞.card : ℝ) ≤ (p_0 - (1 / 3200 : ℝ)) * (𝒞.card : ℝ) :=
      mul_le_mul_of_nonneg_right hfg h𝒞_nn
    linarith
  -- Apply `hgood_cells` to `L` (`p_0 = 1/800`, `thr = 1/3200`, `f_good = 1/1600`)
  -- and to `L'` (`p_0 = 1/3`, `thr = 1/8`, `f_good = 1/6`):
  obtain ⟨h𝒞L_lb, h𝒞L_good_lb⟩ := hgood_cells L (1 / 800 : ℝ) (1 / 3200 : ℝ) (1 / 1600 : ℝ)
    (fun x => ρ_site x ≤ 1 - (1 / 200 : ℝ)) hL_big hLL' hdens_L
    (by norm_num : (0 : ℝ) < 1 / 3200) (by norm_num : (1 / 3200 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 1600) (by norm_num)
  obtain ⟨h𝒞L'_lb, h𝒞L'_good_lb⟩ := hgood_cells L' (1 / 3 : ℝ) (1 / 8 : ℝ) (1 / 6 : ℝ)
    (fun x => 1 - (1 / 1000 : ℝ) ≤ ρ_site x) hL'_big le_rfl hdens_L'
    (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 6) (by norm_num)
  set 𝒞_L := (islandGrid K₀ L).biUnion innerCells
  set 𝒞_L_good := 𝒞_L.filter fun p =>
    (1 / 3200 : ℝ) * ((w_cell ^ 3 : ℕ) : ℝ) ≤
      (((cellSet M_half w_cell p).filter (fun x => ρ_site x ≤ 1 - (1 / 200 : ℝ))).card : ℝ)
  set 𝒞_L' := (islandGrid K₀ L').biUnion innerCells
  set 𝒞_L'_good := 𝒞_L'.filter fun p =>
    (1 / 8 : ℝ) * ((w_cell ^ 3 : ℕ) : ℝ) ≤
      (((cellSet M_half w_cell p).filter (fun x => 1 - (1 / 1000 : ℝ) ≤ ρ_site x)).card : ℝ)
  have hc_cell_pos : 0 < c_cell := by dsimp [c_cell]; positivity
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgood_L_num : c_cell * ϱ ^ (-(3 : ℝ)) * L ^ 3 ≤ (𝒞_L_good.card : ℝ) := by
    have h1 : (L / (20 * (K₀ : ℝ))) ^ 3 * ϱ ^ (-(3 : ℝ)) ≤ (𝒞_L.card : ℝ) :=
      (mul_le_mul_of_nonneg_right hprop_L.2.2.2.1 (by positivity)).trans h𝒞L_lb
    calc c_cell * ϱ ^ (-(3 : ℝ)) * L ^ 3
        = (1 / 1600 : ℝ) * ((L / (20 * (K₀ : ℝ))) ^ 3 * ϱ ^ (-(3 : ℝ))) := by
          dsimp [c_cell]
          rw [Real.rpow_neg (by positivity), Real.rpow_ofNat, div_pow]
          ring
      _ ≤ (1 / 1600 : ℝ) * (𝒞_L.card : ℝ) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ (𝒞_L_good.card : ℝ) := h𝒞L_good_lb
  have hgood_L'_num : c_cell * ϱ ^ (-(3 : ℝ)) * L ^ 3 ≤ (𝒞_L'_good.card : ℝ) := by
    have h1 : (L / (20 * (K₀ : ℝ))) ^ 3 * ϱ ^ (-(3 : ℝ)) ≤ (𝒞_L'.card : ℝ) := by
      have hL3 : (L / (20 * (K₀ : ℝ))) ^ 3 ≤ (L' / (20 * (K₀ : ℝ))) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hLL' (by positivity)) 3
      exact (mul_le_mul_of_nonneg_right (hL3.trans hprop_L'.2.2.2.1) (by positivity)).trans h𝒞L'_lb
    calc c_cell * ϱ ^ (-(3 : ℝ)) * L ^ 3
        = (1 / 1600 : ℝ) * ((L / (20 * (K₀ : ℝ))) ^ 3 * ϱ ^ (-(3 : ℝ))) := by
          dsimp [c_cell]
          rw [Real.rpow_neg (by positivity), Real.rpow_ofNat, div_pow]
          ring
      _ ≤ (1 / 6 : ℝ) * (𝒞_L'.card : ℝ) :=
          (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans
            (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
      _ ≤ (𝒞_L'_good.card : ℝ) := h𝒞L'_good_lb
  -- Inside each `p ∈ 𝒞_L_good`, either `ρ_bar p ≤ 1 - 1/400` or `(1/400) * m^2 ≤ q_cell p`:
  have hcell_alt_L : ∀ p ∈ 𝒞_L_good,
      ρ_bar p ≤ 1 - (1 / 400 : ℝ) ∨ (1 / 400 : ℝ) * m ^ 2 ≤ q_cell p := by
    intro p hp
    let E_p := (cellSet M_half w_cell p).filter (fun x => ρ_site x ≤ 1 - (1 / 200 : ℝ))
    have hEp_card : (1 / 3200 : ℝ) * ((w_cell ^ 3 : ℕ) : ℝ) ≤ (E_p.card : ℝ) :=
      (Finset.mem_filter.mp hp).2
    have hEp_ne : E_p.Nonempty := Finset.card_pos.mp (by
      have : (0 : ℝ) < (E_p.card : ℝ) := lt_of_lt_of_le (by positivity) hEp_card
      exact_mod_cast this)
    have hEp_mean : (∑ x ∈ E_p, uniformWeight E_p x * ρ_site x) ≤ 1 - (1 / 200 : ℝ) := by
      calc ∑ x ∈ E_p, uniformWeight E_p x * ρ_site x
          ≤ ∑ x ∈ E_p, uniformWeight E_p x * (1 - (1 / 200 : ℝ)) :=
            Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
              (Finset.mem_filter.mp hx).2
              (by unfold uniformWeight; split_ifs <;> positivity)
        _ = (∑ x ∈ E_p, uniformWeight E_p x) * (1 - (1 / 200 : ℝ)) := (Finset.sum_mul _ _ _).symm
        _ = 1 - (1 / 200 : ℝ) := by
            have hsum1 : ∑ x ∈ E_p, uniformWeight E_p x = 1 := by
              unfold uniformWeight
              rw [Finset.sum_congr rfl fun x hx => if_pos hx, Finset.sum_const, nsmul_eq_mul]
              exact mul_inv_cancel₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hEp_ne)).ne'
            rw [hsum1, one_mul]
    have hcmp := hloc_in p E_p (Finset.filter_subset _ _) (by simpa using hEp_card)
    by_cases hbar : ρ_bar p ≤ 1 - (1 / 400 : ℝ)
    · exact Or.inl hbar
    · right
      push Not at hbar
      have hdiff : (1 / 400 : ℝ) ≤ |(∑ x ∈ E_p, uniformWeight E_p x * ρ_site x) - ρ_bar p| := by
        rw [abs_sub_comm]
        exact (by linarith : (1 / 400 : ℝ) ≤ ρ_bar p - (∑ x ∈ E_p, uniformWeight E_p x * ρ_site x)).trans
          (le_abs_self _)
      calc (1 / 400 : ℝ) * m ^ 2 = m ^ 2 * (1 / 400 : ℝ) := mul_comm _ _
        _ ≤ q_cell p := (mul_le_mul_of_nonneg_left hdiff (sq_nonneg m)).trans hcmp
  -- Inside each `p ∈ 𝒞_L'_good`, either `1 - 3/2000 ≤ ρ_bar p` or `(1/2000) * m^2 ≤ q_cell p`:
  have hcell_alt_L' : ∀ p ∈ 𝒞_L'_good,
      1 - (3 / 2000 : ℝ) ≤ ρ_bar p ∨ (1 / 2000 : ℝ) * m ^ 2 ≤ q_cell p := by
    intro p hp
    let E'_p := (cellSet M_half w_cell p).filter (fun x => 1 - (1 / 1000 : ℝ) ≤ ρ_site x)
    have hEp_card : (1 / 8 : ℝ) * ((w_cell ^ 3 : ℕ) : ℝ) ≤ (E'_p.card : ℝ) :=
      (Finset.mem_filter.mp hp).2
    have hEp_card_3200 : (1 / 3200 : ℝ) * ((w_cell ^ 3 : ℕ) : ℝ) ≤ (E'_p.card : ℝ) :=
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)).trans hEp_card
    have hEp_ne : E'_p.Nonempty := Finset.card_pos.mp (by
      have : (0 : ℝ) < (E'_p.card : ℝ) := lt_of_lt_of_le (by positivity) hEp_card
      exact_mod_cast this)
    have hEp_mean : 1 - (1 / 1000 : ℝ) ≤ ∑ x ∈ E'_p, uniformWeight E'_p x * ρ_site x := by
      have hsum1 : ∑ x ∈ E'_p, uniformWeight E'_p x = 1 := by
        unfold uniformWeight
        rw [Finset.sum_congr rfl fun x hx => if_pos hx, Finset.sum_const, nsmul_eq_mul]
        exact mul_inv_cancel₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hEp_ne)).ne'
      calc 1 - (1 / 1000 : ℝ)
          = (∑ x ∈ E'_p, uniformWeight E'_p x) * (1 - (1 / 1000 : ℝ)) := by rw [hsum1, one_mul]
        _ = ∑ x ∈ E'_p, uniformWeight E'_p x * (1 - (1 / 1000 : ℝ)) := Finset.sum_mul _ _ _
        _ ≤ ∑ x ∈ E'_p, uniformWeight E'_p x * ρ_site x :=
            Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
              (Finset.mem_filter.mp hx).2
              (by unfold uniformWeight; split_ifs <;> positivity)
    have hcmp := hloc_in p E'_p (Finset.filter_subset _ _) (by simpa using hEp_card_3200)
    by_cases hbar : 1 - (3 / 2000 : ℝ) ≤ ρ_bar p
    · exact Or.inl hbar
    · right
      push Not at hbar
      have hdiff : (1 / 2000 : ℝ) ≤ |(∑ x ∈ E'_p, uniformWeight E'_p x * ρ_site x) - ρ_bar p| :=
        (by linarith : (1 / 2000 : ℝ) ≤ (∑ x ∈ E'_p, uniformWeight E'_p x * ρ_site x) - ρ_bar p).trans
          (le_abs_self _)
      calc (1 / 2000 : ℝ) * m ^ 2 = m ^ 2 * (1 / 2000 : ℝ) := mul_comm _ _
        _ ≤ q_cell p := (mul_le_mul_of_nonneg_left hdiff (sq_nonneg m)).trans hcmp
  -- Now split into the 3 cases at `M_iso := ⌈(c_cell / 2) * ϱ ^ (-3) * L ^ 3⌉₊`:
  let M_iso : ℕ := ⌈(c_cell / 2) * ϱ ^ (-(3 : ℝ)) * L ^ 3⌉₊
  have hϱ_le1 : ϱ ≤ 1 := by linarith
  have hL_ge1 : 1 ≤ L := by
    have : (1000 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀
    linarith
  have hϱ3_ge_ϱ2 : ϱ ^ (-(2 : ℝ)) ≤ ϱ ^ (-(3 : ℝ)) := by
    rw [Real.rpow_neg hϱ_pos.le, Real.rpow_neg hϱ_pos.le, Real.rpow_ofNat, Real.rpow_ofNat]
    exact inv_anti₀ (pow_pos hϱ_pos 3) (by
      calc ϱ ^ 3 = ϱ ^ 2 * ϱ := by ring
        _ ≤ ϱ ^ 2 * 1 := mul_le_mul_of_nonneg_left hϱ_le1 (sq_nonneg ϱ)
        _ = ϱ ^ 2 := mul_one _)
  have hL3_ge_L2 : L ^ 2 ≤ L ^ 3 := by
    calc L ^ 2 = L ^ 2 * 1 := (mul_one _).symm
      _ ≤ L ^ 2 * L := mul_le_mul_of_nonneg_left hL_ge1 (sq_nonneg L)
      _ = L ^ 3 := by ring
  have hvol_ge_surf : ϱ ^ (-(2 : ℝ)) * L ^ 2 ≤ ϱ ^ (-(3 : ℝ)) * L ^ 3 :=
    mul_le_mul hϱ3_ge_ϱ2 hL3_ge_L2 (sq_nonneg L) (by positivity)
  by_cases hlow_many :
      M_iso ≤ (Finset.univ.filter fun p : Fin 3 → Fin (2 * M_half) =>
        ρ_bar p ≤ 1 - (1 / 400 : ℝ)).card
  · by_cases hhigh_many :
        M_iso ≤ (Finset.univ.filter fun p : Fin 3 → Fin (2 * M_half) =>
          1 - (3 / 2000 : ℝ) ≤ ρ_bar p).card
    · -- Coarea case (`Step 5`): both level sets have cardinality `≥ M_iso`!
      have hN_cells_ge1 : 1 ≤ 2 * M_half := by omega
      have hcoarea := DiscreteIsoperimetry.cube3d_discrete_coarea hN_cells_ge1 ρ_bar
        (a := 1 - (1 / 400 : ℝ)) (b := 1 - (3 / 2000 : ℝ)) (by norm_num)
        hlow_many hhigh_many
      have hgap_eq : (1 - (3 / 2000 : ℝ)) - (1 - (1 / 400 : ℝ)) = (1 / 1000 : ℝ) := by norm_num
      rw [hgap_eq] at hcoarea
      have hM_iso_rpow :
          (c_cell / 2) ^ ((2 : ℝ) / 3) * ϱ ^ (-(2 : ℝ)) * L ^ 2 ≤
          (M_iso : ℝ) ^ ((2 : ℝ) / 3) := by
        have hceil : (c_cell / 2) * ϱ ^ (-(3 : ℝ)) * L ^ 3 ≤ (M_iso : ℝ) := Nat.le_ceil _
        have h1 := Real.rpow_le_rpow (by positivity) hceil (by norm_num : (0 : ℝ) ≤ (2 : ℝ) / 3)
        refine (le_of_eq ?_).trans h1
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hϱ_pos.le,
          show -(3 : ℝ) * ((2 : ℝ) / 3) = -(2 : ℝ) by norm_num,
          ← Real.rpow_natCast L 3, ← Real.rpow_mul (by linarith),
          show ((3 : ℕ) : ℝ) * ((2 : ℝ) / 3) = ((2 : ℕ) : ℝ) by push_cast; norm_num,
          Real.rpow_natCast]
      have hsum_adj_le :
          m ^ 2 * (∑ e_p ∈ Finset.univ.filter
              (fun e_p : (Fin 3 → Fin (2 * M_half)) × (Fin 3 → Fin (2 * M_half)) =>
                DiscreteIsoperimetry.CubeAdj e_p.1 e_p.2),
              |ρ_bar e_p.1 - ρ_bar e_p.2|) ≤
          6 * ∑ p : Fin 3 → Fin (2 * M_half), q_cell p := by
        rw [Finset.mul_sum]
        calc ∑ e_p ∈ Finset.univ.filter
                (fun e_p : (Fin 3 → Fin (2 * M_half)) × (Fin 3 → Fin (2 * M_half)) =>
                  DiscreteIsoperimetry.CubeAdj e_p.1 e_p.2),
                m ^ 2 * |ρ_bar e_p.1 - ρ_bar e_p.2|
            ≤ ∑ e_p ∈ Finset.univ.filter
                (fun e_p : (Fin 3 → Fin (2 * M_half)) × (Fin 3 → Fin (2 * M_half)) =>
                  DiscreteIsoperimetry.CubeAdj e_p.1 e_p.2),
                q_cell e_p.1 :=
              Finset.sum_le_sum fun e_p he_p => hloc_adj e_p.1 e_p.2 (Finset.mem_filter.mp he_p).2
          _ = ∑ p₁ : Fin 3 → Fin (2 * M_half),
                ((Finset.univ.filter fun p₂ => DiscreteIsoperimetry.CubeAdj p₁ p₂).card : ℝ) *
                  q_cell p₁ := by
              rw [Finset.sum_filter, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun p₁ _ => ?_
              dsimp only
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ p₁ : Fin 3 → Fin (2 * M_half), 6 * q_cell p₁ :=
              Finset.sum_le_sum fun p₁ _ => mul_le_mul_of_nonneg_right (hcell_deg p₁) (hq_nn p₁)
          _ = 6 * ∑ p₁ : Fin 3 → Fin (2 * M_half), q_cell p₁ := (Finset.mul_sum _ _ _).symm
      have hco_m :
          (1 / 6000 : ℝ) * ((c_cell / 2) ^ ((2 : ℝ) / 3) * ϱ ^ (-(2 : ℝ)) * L ^ 2) * m ^ 2 ≤
          6 * ∑ p : Fin 3 → Fin (2 * M_half), q_cell p := by
        have h1 : (1 / 6000 : ℝ) * ((c_cell / 2) ^ ((2 : ℝ) / 3) * ϱ ^ (-(2 : ℝ)) * L ^ 2) ≤
            ∑ e_p ∈ Finset.univ.filter
              (fun e_p : (Fin 3 → Fin (2 * M_half)) × (Fin 3 → Fin (2 * M_half)) =>
                DiscreteIsoperimetry.CubeAdj e_p.1 e_p.2),
              |ρ_bar e_p.1 - ρ_bar e_p.2| := by
          calc (1 / 6000 : ℝ) * ((c_cell / 2) ^ ((2 : ℝ) / 3) * ϱ ^ (-(2 : ℝ)) * L ^ 2)
              ≤ (1 / 6 : ℝ) * (1 / 1000 : ℝ) * (M_iso : ℝ) ^ ((2 : ℝ) / 3) := by
                nlinarith [hM_iso_rpow]
            _ ≤ _ := hcoarea
        exact ((mul_le_mul_of_nonneg_right h1 (sq_nonneg m)).trans_eq (mul_comm _ _)).trans
          hsum_adj_le
      have hc2_le : c₂ ≤ (1 / 36000 : ℝ) * (c_cell / 2) ^ ((2 : ℝ) / 3) := min_le_right _ _
      calc c₂ * m ^ 2 * ϱ ^ (-(2 : ℝ)) * L ^ 2
          ≤ ((1 / 36000 : ℝ) * (c_cell / 2) ^ ((2 : ℝ) / 3)) * m ^ 2 * ϱ ^ (-(2 : ℝ)) * L ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hc2_le (sq_nonneg m)) (by positivity))
              (sq_nonneg L)
        _ ≤ ∑ p : Fin 3 → Fin (2 * M_half), q_cell p := by linarith
    · -- Many cells in `𝒞_L'_good` fail `1 - 3/2000 ≤ ρ_bar p`, hence have `q_cell p ≥ (1/2000) m^2`:
      push Not at hhigh_many
      let Q_hi := 𝒞_L'_good.filter fun p => ¬ (1 - (3 / 2000 : ℝ) ≤ ρ_bar p)
      have hQ_hi_card : (c_cell / 2) * ϱ ^ (-(3 : ℝ)) * L ^ 3 ≤ (Q_hi.card : ℝ) := by
        have hlt_M : (Finset.univ.filter fun p => 1 - (3 / 2000 : ℝ) ≤ ρ_bar p).card + 1 ≤ M_iso :=
          hhigh_many
        have hM_lt : (M_iso : ℝ) < (c_cell / 2) * ϱ ^ (-(3 : ℝ)) * L ^ 3 + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have hcomp_le : ((𝒞_L'_good.filter fun p => 1 - (3 / 2000 : ℝ) ≤ ρ_bar p).card : ℝ) ≤
            (c_cell / 2) * ϱ ^ (-(3 : ℝ)) * L ^ 3 := by
          have hsub : (𝒞_L'_good.filter fun p => 1 - (3 / 2000 : ℝ) ≤ ρ_bar p) ⊆
              (Finset.univ.filter fun p => 1 - (3 / 2000 : ℝ) ≤ ρ_bar p) :=
            Finset.filter_subset_filter _ (Finset.subset_univ _)
          have hc : ((Finset.univ.filter fun p => 1 - (3 / 2000 : ℝ) ≤ ρ_bar p).card : ℝ) + 1 ≤
              (M_iso : ℝ) := by exact_mod_cast hlt_M
          linarith [show ((𝒞_L'_good.filter fun p => 1 - (3 / 2000 : ℝ) ≤ ρ_bar p).card : ℝ) ≤
            ((Finset.univ.filter fun p => 1 - (3 / 2000 : ℝ) ≤ ρ_bar p).card : ℝ) from
            Nat.cast_le.mpr (Finset.card_le_card hsub)]
        have hpart : (𝒞_L'_good.card : ℝ) =
            ((𝒞_L'_good.filter fun p => 1 - (3 / 2000 : ℝ) ≤ ρ_bar p).card : ℝ) +
            (Q_hi.card : ℝ) := by
          dsimp [Q_hi]
          have h1 := (Finset.sum_filter_add_sum_filter_not 𝒞_L'_good
            (fun p => 1 - (3 / 2000 : ℝ) ≤ ρ_bar p) (fun _ => (1 : ℝ))).symm
          simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using h1
        linarith [hgood_L'_num]
      have hq_on_Q : ∀ p ∈ Q_hi, (1 / 2000 : ℝ) * m ^ 2 ≤ q_cell p := fun p hp =>
        (hcell_alt_L' p (Finset.mem_filter.mp hp).1).resolve_left (Finset.mem_filter.mp hp).2
      have hc2_le : c₂ ≤ (1 / 4000 : ℝ) * c_cell := min_le_left _ _
      calc c₂ * m ^ 2 * ϱ ^ (-(2 : ℝ)) * L ^ 2
          ≤ ((1 / 4000 : ℝ) * c_cell) * m ^ 2 * (ϱ ^ (-(3 : ℝ)) * L ^ 3) := by
            calc c₂ * m ^ 2 * ϱ ^ (-(2 : ℝ)) * L ^ 2
                = (c₂ * m ^ 2) * (ϱ ^ (-(2 : ℝ)) * L ^ 2) := by ring
              _ ≤ (((1 / 4000 : ℝ) * c_cell) * m ^ 2) * (ϱ ^ (-(3 : ℝ)) * L ^ 3) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hc2_le (sq_nonneg m)) hvol_ge_surf
                    (by positivity) (by positivity)
              _ = _ := by ring
        _ = ((c_cell / 2) * ϱ ^ (-(3 : ℝ)) * L ^ 3) * ((1 / 2000 : ℝ) * m ^ 2) := by ring
        _ ≤ (Q_hi.card : ℝ) * ((1 / 2000 : ℝ) * m ^ 2) :=
            mul_le_mul_of_nonneg_right hQ_hi_card (by positivity)
        _ = ∑ _p ∈ Q_hi, (1 / 2000 : ℝ) * m ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ Q_hi, q_cell p := Finset.sum_le_sum hq_on_Q
        _ ≤ ∑ p : Fin 3 → Fin (2 * M_half), q_cell p :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => hq_nn p
  · -- Many cells in `𝒞_L_good` fail `ρ_bar p ≤ 1 - 1/400`, hence have `q_cell p ≥ (1/400) m^2`:
    push Not at hlow_many
    let Q_lo := 𝒞_L_good.filter fun p => ¬ (ρ_bar p ≤ 1 - (1 / 400 : ℝ))
    have hQ_lo_card : (c_cell / 2) * ϱ ^ (-(3 : ℝ)) * L ^ 3 ≤ (Q_lo.card : ℝ) := by
      have hlt_M : (Finset.univ.filter fun p => ρ_bar p ≤ 1 - (1 / 400 : ℝ)).card + 1 ≤ M_iso :=
        hlow_many
      have hM_lt : (M_iso : ℝ) < (c_cell / 2) * ϱ ^ (-(3 : ℝ)) * L ^ 3 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hcomp_le : ((𝒞_L_good.filter fun p => ρ_bar p ≤ 1 - (1 / 400 : ℝ)).card : ℝ) ≤
          (c_cell / 2) * ϱ ^ (-(3 : ℝ)) * L ^ 3 := by
        have hsub : (𝒞_L_good.filter fun p => ρ_bar p ≤ 1 - (1 / 400 : ℝ)) ⊆
            (Finset.univ.filter fun p => ρ_bar p ≤ 1 - (1 / 400 : ℝ)) :=
          Finset.filter_subset_filter _ (Finset.subset_univ _)
        have hc : ((Finset.univ.filter fun p => ρ_bar p ≤ 1 - (1 / 400 : ℝ)).card : ℝ) + 1 ≤
            (M_iso : ℝ) := by exact_mod_cast hlt_M
        linarith [show ((𝒞_L_good.filter fun p => ρ_bar p ≤ 1 - (1 / 400 : ℝ)).card : ℝ) ≤
          ((Finset.univ.filter fun p => ρ_bar p ≤ 1 - (1 / 400 : ℝ)).card : ℝ) from
          Nat.cast_le.mpr (Finset.card_le_card hsub)]
      have hpart : (𝒞_L_good.card : ℝ) =
          ((𝒞_L_good.filter fun p => ρ_bar p ≤ 1 - (1 / 400 : ℝ)).card : ℝ) +
          (Q_lo.card : ℝ) := by
        dsimp [Q_lo]
        have h1 := (Finset.sum_filter_add_sum_filter_not 𝒞_L_good
          (fun p => ρ_bar p ≤ 1 - (1 / 400 : ℝ)) (fun _ => (1 : ℝ))).symm
        simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using h1
      linarith [hgood_L_num]
    have hq_on_Q : ∀ p ∈ Q_lo, (1 / 2000 : ℝ) * m ^ 2 ≤ q_cell p := fun p hp =>
      (mul_le_mul_of_nonneg_right (by norm_num : (1 / 2000 : ℝ) ≤ (1 / 400 : ℝ)) (sq_nonneg m)).trans
        ((hcell_alt_L p (Finset.mem_filter.mp hp).1).resolve_left (Finset.mem_filter.mp hp).2)
    have hc2_le : c₂ ≤ (1 / 4000 : ℝ) * c_cell := min_le_left _ _
    calc c₂ * m ^ 2 * ϱ ^ (-(2 : ℝ)) * L ^ 2
        ≤ ((1 / 4000 : ℝ) * c_cell) * m ^ 2 * (ϱ ^ (-(3 : ℝ)) * L ^ 3) := by
          calc c₂ * m ^ 2 * ϱ ^ (-(2 : ℝ)) * L ^ 2
              = (c₂ * m ^ 2) * (ϱ ^ (-(2 : ℝ)) * L ^ 2) := by ring
            _ ≤ (((1 / 4000 : ℝ) * c_cell) * m ^ 2) * (ϱ ^ (-(3 : ℝ)) * L ^ 3) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hc2_le (sq_nonneg m)) hvol_ge_surf
                  (by positivity) (by positivity)
            _ = _ := by ring
      _ = ((c_cell / 2) * ϱ ^ (-(3 : ℝ)) * L ^ 3) * ((1 / 2000 : ℝ) * m ^ 2) := by ring
      _ ≤ (Q_lo.card : ℝ) * ((1 / 2000 : ℝ) * m ^ 2) :=
          mul_le_mul_of_nonneg_right hQ_lo_card (by positivity)
      _ = ∑ _p ∈ Q_lo, (1 / 2000 : ℝ) * m ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ Q_lo, q_cell p := Finset.sum_le_sum hq_on_Q
      _ ≤ ∑ p : Fin 3 → Fin (2 * M_half), q_cell p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => hq_nn p

/-! ### 6. Estimates used in the finite-box cut for Proposition A.14 -/

/-- Bilinear random-current component weight `W_F(α, β)(D) = ∑_{a, b} α a * β b * W_F(a, b)(D)`. -/
noncomputable def compWeightMeasure {V : Type*} [Fintype V] [DecidableEq V]
    {F : FiniteGraph V} (rc : RandomCurrentModel F) (α β : V → ℝ) (D : Finset V) : ℝ :=
  ∑ a : V, ∑ b : V, α a * β b * rc.compWeight a b D

/-- Band and pin inequalities at scales where the local ordered estimates apply. -/
def ThermOrderedBandAndPin (δ : ℝ) : Prop :=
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
            C_band * K ^ P' * J.pairMeasure (fun v => if v = j then 1 else 0) Vm / √(criticalA m))

/-- Two-current boundary-cluster separator in the range used by Proposition A.14. -/
def OrderedLem41ClusterSeparator (δ : ℝ) : Prop :=
  ∃ cstar C_cl : ℝ, 0 < cstar ∧ 1 ≤ C_cl ∧
    ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      ∀ (hβ : 0 ≤ β) (M_box s_ϱ L_cut : ℕ),
        1 ≤ s_ϱ → 100 * s_ϱ ≤ L_cut → 4 * L_cut < M_box →
        ((20 * s_ϱ : ℕ) : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ) →
        let Λ := cube M_box
        let F := plusBoxGhostGraph β hβ Λ
        let ι_Λ : Site → Option (Option Λ) :=
          fun x => if hx : x ∈ Λ then some (some ⟨x, hx⟩) else none
        let ω_0 : Option Λ → ℝ := embeddedUniform ι_Λ (closedCube 0 s_ϱ)
        let V_band (w : Site) : Option Λ → ℝ := embeddedUniform ι_Λ (bandSet w s_ϱ)
        let B_cube (z : Site) : Finset (Option Λ) :=
          embeddedFinset ι_Λ (closedCube z s_ϱ)
        ∀ (rc : RandomCurrentModel F) (m_ub : ℝ),
          0 < m_ub →
          (∀ x ∈ closedCube 0 (3 * L_cut + 20 * s_ϱ), ∀ h : x ∈ Λ,
            F.pair (some ⟨x, h⟩) none ≤ 2 * m_ub) →
          ∃ (grid_pts : Finset Site) (Pr_conn : Finset (Option Λ) → Site → ℝ),
            grid_pts ⊆ closedCube 0 (3 * L_cut) ∧
            (grid_pts.card : ℝ) ≤ C_cl * ((L_cut : ℝ) / (s_ϱ : ℝ)) ^ 3 ∧
            (∀ w₁ ∈ grid_pts, ∀ w₂ ∈ grid_pts, w₁ ≠ w₂ → s_ϱ ≤ supDist w₁ w₂) ∧
            (∀ D z, 0 ≤ Pr_conn D z ∧ Pr_conn D z ≤ 1 ∧
              Pr_conn D z ≤
                ((F.deleteVertices D).condMeanOnConst (B_cube z) true
                  (fun σ => spin (σ none))) ^ 2) ∧
            F.pairMeasure ω_0 (fun v => if v = none then 1 else 0) ≤
              C_cl * (m_ub ^ 2 / criticalA s_ϱ) *
                F.pairMeasure ω_0 (fun v => if v = none then 1 else 0) +
              C_cl * (m_ub / criticalA s_ϱ) * ((s_ϱ : ℝ) / (L_cut : ℝ)) *
                (∑ w ∈ grid_pts, ∑ x ∈ closedCube 0 s_ϱ, ∑ y ∈ bandSet w s_ϱ,
                  uniformWeight (closedCube 0 s_ϱ) x * uniformWeight (bandSet w s_ϱ) y *
                    plusBoxCov β Λ x y) +
              C_cl * (m_ub / criticalA s_ϱ) *
                (∑ w ∈ grid_pts, ∑ z ∈ grid_pts.filter (fun z => supDist w z ≤ 24 * s_ϱ),
                  ∑ D : Finset (Option Λ),
                    compWeightMeasure rc ω_0 (V_band w) D * Pr_conn D z)

end AppA2OrderPropA14

end IsingOrderedGap
