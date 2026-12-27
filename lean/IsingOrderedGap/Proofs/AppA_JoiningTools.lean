-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.AppA_Comparison
import all IsingOrderedGap.Proofs.AppA_Identities
import all IsingOrderedGap.Proofs.AppA_LossMatrix
import all IsingOrderedGap.Proofs.AppA_Comparison

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators ENNReal

namespace IsingOrderedGap.AppAFull

/-! #### 4.5 Theorems A.1 & A.2 (`join:main`, `join:two`) and Proposition A.9 (`order:join`) -/

private lemma criticalPair_zero_zero : criticalPair 0 0 = 1 := by
  unfold criticalPair criticalCorr stateCorr
  have hseq : (fun n : ℕ => boxExpect criticalCoupling (cube n) 0
      fun σ => ∏ i : Fin 2, spin (σ (![0, 0] i))) = fun _ => (1 : ℝ) := by
    funext n
    unfold boxExpect
    have hobs : (fun σ : cube n → Bool =>
        ∏ i : Fin 2, spin (extend (cube n) σ (![(0 : Site), 0] i))) = fun _ => (1 : ℝ) := by
      funext σ
      rw [Fin.prod_univ_two]
      exact spin_mul_self _
    rw [hobs]
    exact gibbsMean_const _ _ 1
  rw [hseq]
  exact tendsto_const_nhds.limUnder_eq

private lemma supDist_comm (x y : Site) : supDist x y = supDist y x := by
  unfold supDist supNorm
  congr 1; funext i
  have hneg : (x - y) i = -((y - x) i) := by simp [Pi.sub_apply]
  rw [hneg, Int.natAbs_neg]

private lemma supDist_triangle (x y z : Site) : supDist x z ≤ supDist x y + supDist y z := by
  unfold supDist
  have hsub_eq : x - z = (x - y) + (y - z) := by abel
  rw [hsub_eq]
  refine Finset.sup_le fun i _ => ?_
  have h1 : ((x - y) i).natAbs ≤ supNorm (x - y) :=
    Finset.le_sup (f := fun k : Fin 3 => ((x - y) k).natAbs) (Finset.mem_univ i)
  have h2 : ((y - z) i).natAbs ≤ supNorm (y - z) :=
    Finset.le_sup (f := fun k : Fin 3 => ((y - z) k).natAbs) (Finset.mem_univ i)
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add h1 h2)

private lemma bandLoss_ge_one {V : Type*} [Fintype V] [DecidableEq V]
    (F J : FiniteGraph V) (hJF : J.IsSubgraph F) (ι : Site → Option V)
    (z : Site) (m : ℕ) (ν₀ : ℝ) (hAm : 0 < criticalA m) :
    1 ≤ bandLoss F J ι z m ν₀ := by
  unfold bandLoss
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => ?_)
  refine mul_nonneg (Real.rpow_nonneg (by positivity) _) (Finset.sum_nonneg fun x _ => ?_)
  refine div_nonneg ?_ hAm.le
  rw [sub_nonneg]
  unfold FiniteGraph.pairMeasure
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ => ?_
  have hα_nn : ∀ v : V, 0 ≤ ∑ y ∈ bandCell x (2 ^ j),
      if ι y = some v then uniformWeight (bandCell x (2 ^ j)) y else 0 :=
    fun v => Finset.sum_nonneg fun y _ => by unfold uniformWeight; split_ifs <;> positivity
  have hsp : (spinProd (Pi.single u 1 + Pi.single w 1) : (V → Bool) → ℝ) =
      (fun σ => spin (σ u) * spin (σ w)) := by
    funext σ; rw [spinProd_add, spinProd_single, spinProd_single]
  have hpair_le : J.pair u w ≤ F.pair u w := by
    unfold FiniteGraph.pair FiniteGraph.expect
    rw [← hsp]
    exact gibbsMean_spinProd_mono J.J F.J J.nonneg hJF
      (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl) _
  exact mul_le_mul_of_nonneg_left hpair_le (mul_nonneg (hα_nn u) (hα_nn w))

/-- Switched `(y, b; x, a)` form of `switching_cov_bilinear` matching `hot_prop_7_3_7_4_tube_joining`. -/
theorem switching_cov_bilinear_ybxa {V : Type*} [Fintype V] [DecidableEq V]
    {F : FiniteGraph V} (rc : RandomCurrentModel F)
    (η : V → V → ℝ) (α₁ α₂ : V → ℝ) :
    F.cov (fun σ => linearSpin α₁ σ * linearSpin α₂ σ)
      (fun σ => ∑ x : V, ∑ y : V, η x y * (spin (σ x) * spin (σ y))) =
    (∑ x : V, ∑ y : V, ∑ a : V, ∑ b : V, η x y * α₁ a * α₂ b * rc.M y b x a) +
    (∑ x : V, ∑ y : V, ∑ a : V, ∑ b : V, η x y * α₂ a * α₁ b * rc.M y b x a) := by
  have h0 := switching_cov_bilinear rc (fun y x => η x y) α₂ α₁
  have hl1 : (fun σ : V → Bool => linearSpin α₂ σ * linearSpin α₁ σ) =
      (fun σ => linearSpin α₁ σ * linearSpin α₂ σ) := funext fun _ => mul_comm _ _
  have hl2 : (fun σ : V → Bool => ∑ y : V, ∑ x : V, η x y * (spin (σ y) * spin (σ x))) =
      (fun σ => ∑ x : V, ∑ y : V, η x y * (spin (σ x) * spin (σ y))) := by
    funext σ
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [hl1, hl2] at h0
  rw [h0]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Exact `L¹` mean-deviation identity `E_F[|σ_s σ_g - E_F[σ_s σ_g]|] = 4 p (1 - p)`
for Theorem A.2 Step 3 (with `p = signMatchProb F s g`). -/
theorem expect_abs_spin_pair_sub_expect_eq {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (s g : V) :
    let p := signMatchProb F s g
    let sg : (V → Bool) → ℝ := fun σ => spin (σ s) * spin (σ g)
    F.expect (fun σ => |sg σ - F.expect sg|) = 4 * p * (1 - p) := by
  intro p sg
  let Z := partitionFn F.J (fun _ => 0)
  have hZ_pos : 0 < Z := partitionFn_pos F.J (fun _ => 0)
  let Wp := ∑ σ : V → Bool, if (σ s == σ g) = true then weight F.J (fun _ => 0) σ else 0
  let Wm := ∑ σ : V → Bool, if (σ s == σ g) = false then weight F.J (fun _ => 0) σ else 0
  have hWp_nn : 0 ≤ Wp := Finset.sum_nonneg fun σ _ => by
    split_ifs; exact (weight_pos _ _ σ).le; exact le_rfl
  have hWm_nn : 0 ≤ Wm := Finset.sum_nonneg fun σ _ => by
    split_ifs; exact (weight_pos _ _ σ).le; exact le_rfl
  have hWp_add_Wm : Wp + Wm = Z := by
    dsimp [Wp, Wm, Z, partitionFn]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    cases (σ s == σ g) <;> simp
  have hp_eq : p = Wp / Z := by
    dsimp [p, signMatchProb, FiniteGraph.expect, gibbsMean, Wp, Z]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    cases (σ s == σ g) <;> simp
  have h1p_eq : 1 - p = Wm / Z := by
    rw [hp_eq]
    field_simp [hZ_pos.ne']
    linarith [hWp_add_Wm]
  have hp_nn : 0 ≤ p := hp_eq ▸ div_nonneg hWp_nn hZ_pos.le
  have h1p_nn : 0 ≤ 1 - p := h1p_eq ▸ div_nonneg hWm_nn hZ_pos.le
  have hE_sg : F.expect sg = 2 * p - 1 := by
    have hsum : (∑ σ : V → Bool, weight F.J (fun _ => 0) σ * sg σ) = Wp - Wm := by
      dsimp [Wp, Wm, sg]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [spin_mul_eq_ite_beq]
      cases (σ s == σ g) <;> simp
    unfold FiniteGraph.expect gibbsMean
    change (∑ σ : V → Bool, weight F.J (fun _ => 0) σ * sg σ) / Z = 2 * p - 1
    rw [hsum, hp_eq]
    field_simp [hZ_pos.ne']
    linarith [hWp_add_Wm]
  have hpt : ∀ σ : V → Bool,
      |sg σ - F.expect sg| = if (σ s == σ g) = true then 2 * (1 - p) else 2 * p := by
    intro σ
    rw [hE_sg]
    dsimp [sg]
    rw [spin_mul_eq_ite_beq]
    cases (σ s == σ g)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have heq : (-1 : ℝ) - (2 * p - 1) = -(2 * p) := by ring
      rw [heq, abs_neg, abs_of_nonneg (by linarith)]
    · simp only [↓reduceIte]
      have heq : (1 : ℝ) - (2 * p - 1) = 2 * (1 - p) := by ring
      rw [heq, abs_of_nonneg (by linarith)]
  unfold FiniteGraph.expect gibbsMean
  change (∑ σ : V → Bool, weight F.J (fun _ => 0) σ * |sg σ - F.expect sg|) / Z = 4 * p * (1 - p)
  simp_rw [hpt]
  have hnum :
      (∑ σ : V → Bool, weight F.J (fun _ => 0) σ *
        (if (σ s == σ g) = true then 2 * (1 - p) else 2 * p)) =
      Wp * (2 * (1 - p)) + Wm * (2 * p) := by
    dsimp [Wp, Wm]
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    cases (σ s == σ g) <;> simp
  rw [hnum, h1p_eq, hp_eq]
  field_simp [hZ_pos.ne']
  ring

private lemma expect_abs_mul_le_sqrt_mul_sqrt {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (f g : (V → Bool) → ℝ) :
    F.expect (fun σ => |f σ * g σ|) ≤
      √(F.expect (fun σ => f σ ^ 2)) * √(F.expect (fun σ => g σ ^ 2)) := by
  let Z := partitionFn F.J (fun _ => 0)
  have hZ : 0 < Z := partitionFn_pos F.J (fun _ => 0)
  let w (σ : V → Bool) : ℝ := weight F.J (fun _ => 0) σ / Z
  have hw : ∀ σ, 0 ≤ w σ := fun σ => div_nonneg (weight_pos _ _ σ).le hZ.le
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun σ => √(w σ) * |f σ|) (fun σ => √(w σ) * |g σ|)
  have hl : (∑ σ, (√(w σ) * |f σ|) * (√(w σ) * |g σ|)) =
      F.expect (fun σ => |f σ * g σ|) := by
    unfold FiniteGraph.expect gibbsMean
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h1 : (√(w σ) * |f σ|) * (√(w σ) * |g σ|) = (√(w σ)) ^ 2 * (|f σ| * |g σ|) := by ring
    rw [h1, Real.sq_sqrt (hw σ), ← abs_mul]
    dsimp [w, Z]; ring
  have hr1 : (∑ σ, (√(w σ) * |f σ|) ^ 2) = F.expect (fun σ => f σ ^ 2) := by
    unfold FiniteGraph.expect gibbsMean
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [mul_pow, Real.sq_sqrt (hw σ), sq_abs]
    dsimp [w, Z]; ring
  have hr2 : (∑ σ, (√(w σ) * |g σ|) ^ 2) = F.expect (fun σ => g σ ^ 2) := by
    unfold FiniteGraph.expect gibbsMean
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [mul_pow, Real.sq_sqrt (hw σ), sq_abs]
    dsimp [w, Z]; ring
  rw [hl, hr1, hr2] at hcs
  have hnn_l : 0 ≤ F.expect (fun σ => |f σ * g σ|) := by
    unfold FiniteGraph.expect gibbsMean
    exact div_nonneg (Finset.sum_nonneg fun σ _ =>
      mul_nonneg (weight_pos _ _ σ).le (abs_nonneg _)) hZ.le
  have hnn_f : 0 ≤ F.expect (fun σ => f σ ^ 2) := by
    unfold FiniteGraph.expect gibbsMean
    exact div_nonneg (Finset.sum_nonneg fun σ _ =>
      mul_nonneg (weight_pos _ _ σ).le (sq_nonneg _)) hZ.le
  rw [← Real.sqrt_sq hnn_l, ← Real.sqrt_mul hnn_f]
  exact Real.sqrt_le_sqrt hcs

private lemma embeddedWeight_identities {V : Type*} [Fintype V] [DecidableEq V]
    (ι : Site → Option V) (S : Finset Site) (vxOf : Site → V)
    (hι : ∀ x ∈ S, ι x = some (vxOf x)) :
    (∀ w : Site → ℝ, ∑ v : V, embeddedWeight ι S w v = ∑ x ∈ S, w x) ∧
    (∀ (J' : FiniteGraph V) (u₀ : V) (w : Site → ℝ),
      J'.pairMeasure (fun q => if q = u₀ then 1 else 0) (embeddedWeight ι S w) =
        ∑ y ∈ S, w y * J'.pair u₀ (vxOf y)) ∧
    (∀ (J' : FiniteGraph V) (w₁ w₂ : Site → ℝ),
      J'.pairMeasure (embeddedWeight ι S w₁) (embeddedWeight ι S w₂) =
        ∑ x ∈ S, ∑ y ∈ S, w₁ x * w₂ y * J'.pair (vxOf x) (vxOf y)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w
    unfold embeddedWeight
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_eq_single (vxOf x)
      (fun v _ hv => by
        have hne : ι x ≠ some v := fun hEq => hv (Option.some.inj (hEq.symm.trans (hι x hx)))
        simp only [hne, ↓reduceIte])
      (fun h0 => absurd (Finset.mem_univ _) h0)]
    simp only [hι x hx, ↓reduceIte]
  · intro J' u₀ w
    unfold FiniteGraph.pairMeasure
    rw [Finset.sum_eq_single u₀ (fun q _ hq => by simp [hq])
      (fun h0 => absurd (Finset.mem_univ _) h0)]
    simp only [↓reduceIte, one_mul]
    unfold embeddedWeight
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.sum_eq_single (vxOf y)
      (fun v _ hv => by
        have hne : ι y ≠ some v := fun hEq => hv (Option.some.inj (hEq.symm.trans (hι y hy)))
        simp only [hne, ↓reduceIte, zero_mul])
      (fun h0 => absurd (Finset.mem_univ _) h0)]
    simp only [hι y hy, ↓reduceIte]
  · intro J' w₁ w₂
    dsimp [FiniteGraph.pairMeasure, embeddedWeight]
    have h1 : ∀ u : V,
        (∑ v : V, (∑ x ∈ S, if ι x = some u then w₁ x else 0) *
          (∑ y ∈ S, if ι y = some v then w₂ y else 0) * J'.pair u v) =
        ∑ x ∈ S, ∑ y ∈ S,
          (if ι x = some u then w₁ x else 0) * (w₂ y * J'.pair u (vxOf y)) := by
      intro u
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [Finset.sum_eq_single (vxOf y)
        (fun v _ hv => by
          have hne : ι y ≠ some v := fun hEq => hv (Option.some.inj (hEq.symm.trans (hι y hy)))
          simp only [hne, ↓reduceIte, mul_zero, zero_mul])
        (fun h0 => absurd (Finset.mem_univ _) h0)]
      simp only [hι y hy, ↓reduceIte, mul_assoc]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single (vxOf x)
      (fun u _ hu => by
        have hne : ι x ≠ some u := fun hEq => hu (Option.some.inj (hEq.symm.trans (hι x hx)))
        simp only [hne, ↓reduceIte, zero_mul])
      (fun h0 => absurd (Finset.mem_univ _) h0)]
    simp only [hι x hx, ↓reduceIte, mul_assoc]

/-- Bounded-density quadratic form estimate: if `μ ≥ 0` on `S` satisfies `∑_{x ∈ S} μ x ≤ 1`
and `μ x ≤ D_0 / u^3` (`1 ≤ u`), while `0 ≤ K_pair x y`, `K_pair x x ≤ 1`, and
`K_pair x y ≤ C_K * criticalA (supDist x y)` for `x ≠ y`, then
`∑_{x, y ∈ S} μ x * μ y * K_pair x y ≤ (D_0 * (C_A / criticalA 1) + 26 * D_0 * C_K * C_A + C_K * c_A⁻¹) * criticalA u`. -/
private lemma pair_sum_le_of_density
    {pMinus pPlus c_A C_A : ℝ}
    (hpM1 : 1 < pMinus) (hpP2 : pPlus < 2)
    (hc_A : 0 < c_A) (hC_A : 0 < C_A)
    (hA_pos : ∀ k : ℕ, 0 < criticalA k)
    (hA_ratio : ∀ r r' : ℕ, 1 ≤ r → r ≤ r' →
      c_A * ((r' : ℝ) / (r : ℝ)) ^ pMinus ≤ criticalA r / criticalA r' ∧
      criticalA r / criticalA r' ≤ C_A * ((r' : ℝ) / (r : ℝ)) ^ pPlus)
    (S : Finset Site) (u : ℕ) (hu1 : 1 ≤ u)
    {D_0 C_K : ℝ} (hD0 : 0 < D_0) (hCK : 0 < C_K)
    (K_pair : Site → Site → ℝ)
    (hK_nn : ∀ x y, 0 ≤ K_pair x y)
    (hK_diag : ∀ x ∈ S, K_pair x x ≤ 1)
    (hK_off : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → K_pair x y ≤ C_K * criticalA (supDist x y))
    (μ : Site → ℝ)
    (hμ_nn : ∀ x, 0 ≤ μ x)
    (hμ_sum : ∑ x ∈ S, μ x ≤ 1)
    (hμ_dens : ∀ x ∈ S, μ x ≤ D_0 / (u : ℝ) ^ 3) :
    ∑ x ∈ S, ∑ y ∈ S, μ x * μ y * K_pair x y ≤
      (D_0 * (C_A / criticalA 1) + 26 * D_0 * C_K * C_A + C_K * c_A⁻¹) * criticalA u := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
  have hAu_pos : 0 < criticalA u := hA_pos u
  have hA1_pos : 0 < criticalA 1 := hA_pos 1
  have hone_x : ∀ x ∈ S,
      ∑ y ∈ S, μ y * K_pair x y ≤
        (D_0 * (C_A / criticalA 1) + 26 * D_0 * C_K * C_A + C_K * c_A⁻¹) * criticalA u := by
    intro x hxS
    let S0 := S.filter fun y => supDist y x = 0
    let S1 := S.filter fun y => 1 ≤ supDist y x ∧ supDist y x < u
    let S2 := S.filter fun y => u ≤ supDist y x
    have hsplit :
        ∑ y ∈ S, μ y * K_pair x y ≤
          (∑ y ∈ S0, μ y * K_pair x y) +
          (∑ y ∈ S1, μ y * K_pair x y) +
          (∑ y ∈ S2, μ y * K_pair x y) := by
      have hcov : S ⊆ S0 ∪ (S1 ∪ S2) := by
        intro y hy
        simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter]
        have hd : supDist y x = 0 ∨ (1 ≤ supDist y x ∧ supDist y x < u) ∨ u ≤ supDist y x := by omega
        rcases hd with h0 | h1 | h2
        · exact Or.inl ⟨hy, h0⟩
        · exact Or.inr (Or.inl ⟨hy, h1⟩)
        · exact Or.inr (Or.inr ⟨hy, h2⟩)
      have h_u_nn : ∀ A B : Finset Site,
          ∑ y ∈ A ∪ B, μ y * K_pair x y ≤
            (∑ y ∈ A, μ y * K_pair x y) + (∑ y ∈ B, μ y * K_pair x y) := by
        intro A B
        rw [← Finset.sum_union_inter]
        have : 0 ≤ ∑ y ∈ A ∩ B, μ y * K_pair x y :=
          Finset.sum_nonneg fun y _ => mul_nonneg (hμ_nn y) (hK_nn x y)
        linarith
      have hcov_sum := Finset.sum_le_sum_of_subset_of_nonneg hcov fun y _ _ =>
        mul_nonneg (hμ_nn y) (hK_nn x y)
      linarith [hcov_sum, h_u_nn S0 (S1 ∪ S2), h_u_nn S1 S2]
    -- Region 0: `S0 ⊆ {x}`
    have hS0_le : ∑ y ∈ S0, μ y * K_pair x y ≤ (D_0 * (C_A / criticalA 1)) * criticalA u := by
      have hS0_sub : S0 ⊆ {x} := by
        intro y hy
        have hd0 : supDist y x = 0 := (Finset.mem_filter.mp hy).2
        rw [Finset.mem_singleton]
        funext i
        have hi : ((y - x) i).natAbs ≤ 0 :=
          (Finset.le_sup (f := fun j : Fin 3 => ((y - x) j).natAbs) (Finset.mem_univ i)).trans hd0.le
        have hsub : y i - x i = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hi)
        omega
      calc ∑ y ∈ S0, μ y * K_pair x y
          ≤ ∑ y ∈ ({x} : Finset Site), (D_0 / (u : ℝ) ^ 3) * 1 := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg hS0_sub fun y _ _ =>
              mul_nonneg (hμ_nn y) (hK_nn x y)).trans (Finset.sum_le_sum fun y hy => ?_)
            have hyx : y = x := Finset.mem_singleton.mp hy
            subst hyx
            exact mul_le_mul (hμ_dens y hxS) (hK_diag y hxS) (hK_nn y y) (by positivity)
        _ = D_0 / (u : ℝ) ^ 3 := by simp
        _ ≤ (D_0 * (C_A / criticalA 1)) * criticalA u := by
            have hA1u := (hA_ratio 1 u le_rfl hu1).2
            simp only [Nat.cast_one, div_one] at hA1u
            have hu_ge1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
            have hpow_le : (u : ℝ) ^ pPlus ≤ (u : ℝ) ^ (3 : ℕ) := by
              rw [← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le hu_ge1 (by push_cast; linarith)
            have h2 : criticalA 1 ≤ C_A * (u : ℝ) ^ 3 * criticalA u :=
              ((div_le_iff₀ hAu_pos).mp hA1u).trans
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpow_le hC_A.le) hAu_pos.le)
            rw [div_le_iff₀ (pow_pos hu_pos 3)]
            have hm := mul_le_mul_of_nonneg_left h2 (div_nonneg hD0.le hA1_pos.le)
            have hl : (D_0 / criticalA 1) * criticalA 1 = D_0 := div_mul_cancel₀ _ hA1_pos.ne'
            have hr : (D_0 / criticalA 1) * (C_A * (u : ℝ) ^ 3 * criticalA u) =
                (D_0 * (C_A / criticalA 1)) * criticalA u * (u : ℝ) ^ 3 := by ring
            linarith
    -- Region 1: `1 ≤ supDist y x < u`
    have hS1_le : ∑ y ∈ S1, μ y * K_pair x y ≤ (26 * D_0 * C_K * C_A) * criticalA u := by
      have hmaps1 : ∀ y ∈ S1, supDist y x ∈ Finset.Ico 1 u := fun y hy =>
        Finset.mem_Ico.mpr (Finset.mem_filter.mp hy).2
      rw [← Finset.sum_fiberwise_of_maps_to hmaps1]
      have hshell1 : ∀ k ∈ Finset.Ico 1 u,
          (∑ y ∈ S1.filter (fun y => supDist y x = k), μ y * K_pair x y) ≤
          (D_0 / (u : ℝ) ^ 3) * (26 * C_K * C_A * (u : ℝ) ^ 2 * criticalA u) := by
        intro k hk
        obtain ⟨hk1, hku⟩ := Finset.mem_Ico.mp hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hsub_k : S1.filter (fun y => supDist y x = k) ⊆
            (closedCube x k).filter (fun y => supDist y x = k) := by
          intro y hy
          have hdist : supDist y x = k := (Finset.mem_filter.mp hy).2
          exact Finset.mem_filter.mpr ⟨(mem_closedCube_iff_supDist x y k).mpr hdist.le, hdist⟩
        have hterm_k : ∀ y ∈ S1.filter (fun y => supDist y x = k),
            μ y * K_pair x y ≤
            (D_0 / (u : ℝ) ^ 3) * (C_K * C_A * ((u : ℝ) / (k : ℝ)) ^ pPlus * criticalA u) := by
          intro y hy
          have hyS : y ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
          have hdist : supDist y x = k := (Finset.mem_filter.mp hy).2
          have hxy_ne : x ≠ y := by
            intro hEq; subst hEq
            have : supDist x x = 0 := by
              unfold supDist supNorm; simp
            omega
          have hK_ub := hK_off x hxS y hyS hxy_ne
          rw [supDist_comm x y, hdist] at hK_ub
          have hA_ku := (div_le_iff₀ hAu_pos).mp (hA_ratio k u hk1 hku.le).2
          have hK_ub2 : K_pair x y ≤ C_K * C_A * ((u : ℝ) / (k : ℝ)) ^ pPlus * criticalA u := by
            calc K_pair x y ≤ C_K * criticalA k := hK_ub
              _ ≤ C_K * (C_A * ((u : ℝ) / (k : ℝ)) ^ pPlus * criticalA u) :=
                  mul_le_mul_of_nonneg_left hA_ku hCK.le
              _ = C_K * C_A * ((u : ℝ) / (k : ℝ)) ^ pPlus * criticalA u := by ring
          exact mul_le_mul (hμ_dens y hyS) hK_ub2 (hK_nn x y) (by positivity)
        calc ∑ y ∈ S1.filter (fun y => supDist y x = k), μ y * K_pair x y
            ≤ ∑ _y ∈ S1.filter (fun y => supDist y x = k),
                (D_0 / (u : ℝ) ^ 3) * (C_K * C_A * ((u : ℝ) / (k : ℝ)) ^ pPlus * criticalA u) :=
              Finset.sum_le_sum hterm_k
          _ ≤ (26 * (k : ℝ) ^ 2) *
                ((D_0 / (u : ℝ) ^ 3) * (C_K * C_A * ((u : ℝ) / (k : ℝ)) ^ pPlus * criticalA u)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right
                ((Nat.cast_le.mpr (Finset.card_le_card hsub_k)).trans (card_shell_supDist_le x hk1))
                (by positivity)
          _ = (D_0 / (u : ℝ) ^ 3) * (26 * C_K * C_A * criticalA u) *
                ((u : ℝ) ^ pPlus * (k : ℝ) ^ (2 - pPlus)) := by
              rw [Real.div_rpow hu_pos.le hk_pos.le, div_eq_mul_inv ((u : ℝ) ^ pPlus),
                ← Real.rpow_neg hk_pos.le]
              have hk2 : (k : ℝ) ^ (2 : ℕ) * (k : ℝ) ^ (-pPlus) = (k : ℝ) ^ (2 - pPlus) := by
                rw [← Real.rpow_natCast, ← Real.rpow_add hk_pos]
                congr 1
              calc (26 * (k : ℝ) ^ 2) * ((D_0 / (u : ℝ) ^ 3) *
                      (C_K * C_A * ((u : ℝ) ^ pPlus * (k : ℝ) ^ (-pPlus)) * criticalA u))
                  = (D_0 / (u : ℝ) ^ 3) * (26 * C_K * C_A * criticalA u) *
                      ((u : ℝ) ^ pPlus * ((k : ℝ) ^ (2 : ℕ) * (k : ℝ) ^ (-pPlus))) := by ring
                _ = _ := by rw [hk2]
          _ ≤ (D_0 / (u : ℝ) ^ 3) * (26 * C_K * C_A * criticalA u) *
                ((u : ℝ) ^ pPlus * (u : ℝ) ^ (2 - pPlus)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow hk_pos.le (Nat.cast_le.mpr hku.le) (by linarith))
                  (by positivity))
                (by positivity)
          _ = (D_0 / (u : ℝ) ^ 3) * (26 * C_K * C_A * (u : ℝ) ^ 2 * criticalA u) := by
              rw [← Real.rpow_add hu_pos, show pPlus + (2 - pPlus) = ((2 : ℕ) : ℝ) by push_cast; ring,
                Real.rpow_natCast]
              ring
      calc ∑ k ∈ Finset.Ico 1 u, ∑ y ∈ S1.filter (fun y => supDist y x = k), μ y * K_pair x y
          ≤ ∑ _k ∈ Finset.Ico 1 u,
              (D_0 / (u : ℝ) ^ 3) * (26 * C_K * C_A * (u : ℝ) ^ 2 * criticalA u) :=
            Finset.sum_le_sum hshell1
        _ ≤ (u : ℝ) * ((D_0 / (u : ℝ) ^ 3) * (26 * C_K * C_A * (u : ℝ) ^ 2 * criticalA u)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [Nat.card_Ico]
            exact_mod_cast Nat.sub_le u 1
        _ = (26 * D_0 * C_K * C_A) * criticalA u := by
            field_simp [hu_pos.ne']
    -- Region 2: `u ≤ supDist y x`
    have hS2_le : ∑ y ∈ S2, μ y * K_pair x y ≤ (C_K * c_A⁻¹) * criticalA u := by
      have hterm2 : ∀ y ∈ S2, μ y * K_pair x y ≤ μ y * ((C_K * c_A⁻¹) * criticalA u) := by
        intro y hy
        obtain ⟨hyS, hu_le⟩ := Finset.mem_filter.mp hy
        have hxy_ne : x ≠ y := by
          intro hEq; subst hEq
          have : supDist x x = 0 := by unfold supDist supNorm; simp
          omega
        have hK_ub := hK_off x hxS y hyS hxy_ne
        rw [supDist_comm x y] at hK_ub
        have h1 := (hA_ratio u (supDist y x) hu1 hu_le).1
        have hge1 : (1 : ℝ) ≤ (supDist y x : ℝ) / (u : ℝ) :=
          (one_le_div hu_pos).mpr (Nat.cast_le.mpr hu_le)
        have hc_le : c_A ≤ criticalA u / criticalA (supDist y x) :=
          (le_mul_of_one_le_right hc_A.le (Real.one_le_rpow hge1 (by linarith))).trans h1
        have h2 := (le_div_iff₀ (hA_pos (supDist y x))).mp hc_le
        have hm := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc_A.le)
        rw [← mul_assoc, inv_mul_cancel₀ hc_A.ne', one_mul] at hm
        have hK_ub2 : K_pair x y ≤ (C_K * c_A⁻¹) * criticalA u := by
          calc K_pair x y ≤ C_K * criticalA (supDist y x) := hK_ub
            _ ≤ C_K * (c_A⁻¹ * criticalA u) := mul_le_mul_of_nonneg_left hm hCK.le
            _ = (C_K * c_A⁻¹) * criticalA u := by ring
        exact mul_le_mul_of_nonneg_left hK_ub2 (hμ_nn y)
      calc ∑ y ∈ S2, μ y * K_pair x y
          ≤ ∑ y ∈ S2, μ y * ((C_K * c_A⁻¹) * criticalA u) := Finset.sum_le_sum hterm2
        _ = (∑ y ∈ S2, μ y) * ((C_K * c_A⁻¹) * criticalA u) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * ((C_K * c_A⁻¹) * criticalA u) :=
            mul_le_mul_of_nonneg_right
              ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
                fun y _ _ => hμ_nn y).trans hμ_sum)
              (by positivity)
        _ = (C_K * c_A⁻¹) * criticalA u := one_mul _
    linarith [hsplit, hS0_le, hS1_le, hS2_le]
  calc ∑ x ∈ S, ∑ y ∈ S, μ x * μ y * K_pair x y
      = ∑ x ∈ S, μ x * (∑ y ∈ S, μ y * K_pair x y) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
    _ ≤ ∑ x ∈ S, μ x *
          ((D_0 * (C_A / criticalA 1) + 26 * D_0 * C_K * C_A + C_K * c_A⁻¹) * criticalA u) :=
        Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hone_x x hx) (hμ_nn x)
    _ = (∑ x ∈ S, μ x) *
          ((D_0 * (C_A / criticalA 1) + 26 * D_0 * C_K * C_A + C_K * c_A⁻¹) * criticalA u) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * ((D_0 * (C_A / criticalA 1) + 26 * D_0 * C_K * C_A + C_K * c_A⁻¹) * criticalA u) :=
        mul_le_mul_of_nonneg_right hμ_sum (by positivity)
    _ = (D_0 * (C_A / criticalA 1) + 26 * D_0 * C_K * C_A + C_K * c_A⁻¹) * criticalA u :=
        one_mul _

/-- Combined `(J1)` and `(J2)` upper bounds on `F` homogeneous in `closedCube z (C₂ * r)`:
1. `F.pair vx vy ≤ C_J1 * criticalA (supDist x y)` for `x ≠ y` in `closedCube z (20 * r)`,
2. `F.pair vx vy ≤ C_J1 * criticalPair 0 (y - x)` for ALL `x, y` in `closedCube z (20 * r)`,
3. `J.pair a vx ≤ C_J1 * √(criticalA r)` for every subgraph `J ⊆ F`, `x ∈ closedCube z r`,
   and `a` outside `closedCube z (2 * r)`. -/
private lemma j1_j2_homogeneous_upper_bounds {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ) :
    ∃ cstar C_J1 : ℝ, 0 < cstar ∧ 1 ≤ C_J1 ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        let N := firstExcessScale β δ
        ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V) (ι : Site → Option V)
          (z : Site) (C₂ r : ℕ),
          60 ≤ C₂ → 2 ≤ r → ((C₂ * r : ℕ) : ℝ) ≤ cstar * (N : ℝ) →
          IsHomogeneousInCube F ι β z (C₂ * r) →
          (∀ x ∈ closedCube z (20 * r), ∀ y ∈ closedCube z (20 * r), x ≠ y →
            ∀ vx vy, ι x = some vx → ι y = some vy →
              F.pair vx vy ≤ C_J1 * criticalA (supDist x y)) ∧
          (∀ x ∈ closedCube z (20 * r), ∀ y ∈ closedCube z (20 * r),
            ∀ vx vy, ι x = some vx → ι y = some vy →
              F.pair vx vy ≤ C_J1 * criticalPair 0 (y - x)) ∧
          (∀ (J : FiniteGraph V), J.IsSubgraph F →
            ∀ x ∈ closedCube z r, ∀ vx a : V, ι x = some vx →
              (∀ q ∈ closedCube z (2 * r), ι q ≠ some a) →
              J.pair a vx ≤ C_J1 * √(criticalA r)) := by
  let pMinus : ℝ := (1 + 2 * Δ) / 2
  let pPlus : ℝ := (2 * Δ + 3 / 2) / 2
  have hpM1 : 1 < pMinus := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpM2 : pMinus < 2 * Δ := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpP1 : 2 * Δ < pPlus := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  have hpP2 : pPlus < 3 / 2 := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  obtain ⟨c_A, C_A, hc_A, hC_A, hcrit_pair, hA_ratio⟩ :=
    h.critical.critical_pair_bounds pMinus pPlus hpM1 hpM2 hpP1 hpP2
  obtain ⟨_, C_G, _, hC_G, hG_near⟩ := h.upstream.pair_near_critical
  obtain ⟨cstar_loc, _, C_loc, hcstar_loc, _, hC_loc, hloc_ev⟩ := h.upstream.local_est.exists_cstar
  let C_raw : ℝ := C_G + C_loc ^ 2 * C_A * (4 : ℝ) ^ pPlus * c_A⁻¹
  let C_J1 : ℝ := max 1 (max C_raw (max (C_raw / c_A) (C_loc * √(C_A * (3 : ℝ) ^ pPlus))))
  refine ⟨min 1 cstar_loc, C_J1, lt_min zero_lt_one hcstar_loc, le_max_left _ _, ?_⟩
  have hβ_pos_ev : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, 0 ≤ β := by
    filter_upwards [self_mem_nhdsWithin] with β hβ
    exact le_trans criticalCoupling_nonneg (le_of_lt hβ)
  filter_upwards [hβ_pos_ev, hG_near, hloc_ev, h.upstream.free_state_exists,
    h.upstream.pair_eq_free, h.upstream.plus_trans_inv] with
    β hβ_nn hGβ hlocβ hfree_lim hpair_free htrans
  intro N V _ _ F ι z C₂ r hC₂ hr2 hC2r_N hHom
  have h60r : 60 * r ≤ C₂ * r := Nat.mul_le_mul_right r hC₂
  have hR_ge1 : 1 ≤ C₂ * r := by omega
  have hC2r_le_N : C₂ * r ≤ N := by
    have : ((C₂ * r : ℕ) : ℝ) ≤ (N : ℝ) :=
      hC2r_N.trans (mul_le_of_le_one_left (Nat.cast_nonneg N) (min_le_left 1 cstar_loc))
    exact Nat.cast_le.mp this
  have hC2r_loc : ((C₂ * r : ℕ) : ℝ) ≤ cstar_loc * (N : ℝ) :=
    hC2r_N.trans (mul_le_mul_of_nonneg_right (min_le_right 1 cstar_loc) (Nat.cast_nonneg N))
  let Λ : Finset Site := closedCube z (C₂ * r - 1)
  have h20r_sub_Λ : closedCube z (20 * r) ⊆ Λ :=
    AppA1Local261GProof.closedCube_mono z (by omega : 20 * r ≤ C₂ * r - 1)
  have hpart1_raw : ∀ x ∈ closedCube z (20 * r), ∀ y ∈ closedCube z (20 * r), x ≠ y →
      ∀ vx vy, ι x = some vx → ι y = some vy →
        F.pair vx vy ≤ C_raw * criticalA (supDist x y) := by
    intro x hx20 y hy20 hxy vx vy hιx hιy
    have hxΛ : x ∈ Λ := h20r_sub_Λ hx20
    have hyΛ : y ∈ Λ := h20r_sub_Λ hy20
    obtain ⟨_, hF_hi, hF_diff, _⟩ :=
      j1_homogeneous_pair_sandwich F ι β z (C₂ * r) hβ_nn hR_ge1 hHom Λ Finset.Subset.rfl
        x y hxΛ hyΛ vx vy hιx hιy
    -- `boxExpect β Λ 0 (σ_x σ_y) ≤ plusPair β x y`
    have hfree_le_plus :
        boxExpect β Λ 0 (fun τ => spin (τ x) * spin (τ y)) ≤ plusPair β x y := by
      let obs : (Site → Bool) → ℝ := fun τ => spin (τ x) * spin (τ y)
      have hobs_cont : Continuous obs := by
        have hs : Continuous spin := continuous_of_discreteTopology
        exact (hs.comp (continuous_apply x)).mul (hs.comp (continuous_apply y))
      have hobs_bnd : ∀ τ : Site → Bool, |obs τ| ≤ 1 := fun τ => by
        dsimp [obs]; cases τ x <;> cases τ y <;> norm_num [spin]
      let M₀ : ℕ := supNorm z + C₂ * r + 2
      have hsub_cube : ∀ M : ℕ, M₀ ≤ M → closedCube z (C₂ * r) ⊆ cube M := by
        intro M hM w hw
        have hdist := (mem_closedCube_iff_supDist z w (C₂ * r)).mp hw
        simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc]
        intro i
        have hwi : ((w - z) i).natAbs ≤ C₂ * r :=
          (Finset.le_sup (f := fun k : Fin 3 => ((w - z) k).natAbs) (Finset.mem_univ i)).trans hdist
        have hzi : (z i).natAbs ≤ supNorm z :=
          Finset.le_sup (f := fun k : Fin 3 => (z k).natAbs) (Finset.mem_univ i)
        have habs1 := abs_le.mp ((Int.abs_eq_natAbs _).trans_le (Int.ofNat_le.mpr hwi))
        have habs2 := abs_le.mp ((Int.abs_eq_natAbs _).trans_le (Int.ofNat_le.mpr hzi))
        dsimp [M₀] at hM
        simp only [Pi.sub_apply] at habs1
        omega
      have htend_f := tendsto_integral_of_bounded hfree_lim hobs_cont hobs_bnd
      have hev_lo : ∀ᶠ M : ℕ in atTop,
          boxExpect β Λ 0 obs ≤ ∫ τ, obs τ ∂(boxLaw β (cube M) 0 : Measure (Site → Bool)) := by
        filter_upwards [eventually_ge_atTop M₀] with M hM
        rw [integral_boxLaw_eq_boxExpect β (cube M) 0 obs hobs_cont hobs_bnd]
        let F_M : FiniteGraph (cube M) :=
          { J := fun a b => coupling β a.1 b.1
            symm := fun a b => by
              have hadj : Adjacent a.1 b.1 ↔ Adjacent b.1 a.1 := by
                unfold Adjacent
                have : (∑ i : Fin 3, |a.1 i - b.1 i|) = ∑ i : Fin 3, |b.1 i - a.1 i| :=
                  Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
                rw [this]
              unfold coupling
              by_cases had : Adjacent a.1 b.1
              · have had' := hadj.mp had; simp only [had, had', ↓reduceIte]
              · have had' : ¬ Adjacent b.1 a.1 := fun hb => had (hadj.mpr hb)
                simp only [had, had', ↓reduceIte]
            nonneg := fun a b => by unfold coupling; split_ifs; exact hβ_nn; exact le_rfl
            diag := fun a => by unfold coupling Adjacent; simp }
        let ι_M : Site → Option (cube M) := fun w => if hw : w ∈ cube M then some ⟨w, hw⟩ else none
        have hsubM := hsub_cube M hM
        have hHom_M : IsHomogeneousInCube F_M ι_M β z (C₂ * r) :=
          { emb_some := fun w hw => by simp [ι_M, hsubM hw]
            emb_inj := fun w₁ hw₁ w₂ hw₂ hEq => by
              simp only [ι_M, hsubM hw₁, hsubM hw₂, ↓reduceDIte, Option.some.injEq,
                Subtype.mk.injEq] at hEq
              exact hEq
            interior_bonds := fun w hlt vw hιw u' => by
              have hwR : w ∈ closedCube z (C₂ * r) :=
                AppA1Local261GProof.mem_closedCube_of_supDist_le hlt.le
              have hvw : vw = ⟨w, hsubM hwR⟩ := by
                simp only [ι_M, hsubM hwR, ↓reduceDIte, Option.some.injEq] at hιw
                exact hιw.symm
              subst hvw
              dsimp [F_M, coupling]
              have hiff : (∃ y' ∈ closedCube z (C₂ * r), ι_M y' = some u' ∧ Adjacent w y') ↔
                  Adjacent w u'.1 := by
                refine ⟨fun ⟨y', _, hιy', hadj⟩ => ?_, fun hadj => ?_⟩
                · simp only [ι_M] at hιy'
                  split_ifs at hιy' with hy'M
                  simp only [Option.some.injEq] at hιy'
                  rw [← hιy']; exact hadj
                · have hu'R : u'.1 ∈ closedCube z (C₂ * r) :=
                    AppA1Local261GProof.adjacent_mem_closedCube_of_pred hR_ge1
                      (AppA1Local261GProof.mem_closedCube_of_supDist_le (by omega)) hadj
                  exact ⟨u'.1, hu'R, by simp [ι_M, u'.2], hadj⟩
              by_cases hadj : Adjacent w u'.1 <;> simp [hadj, hiff] }
        have hx_M : x ∈ cube M := hsubM (AppA1Local261GProof.closedCube_mono z (Nat.sub_le _ _) hxΛ)
        have hy_M : y ∈ cube M := hsubM (AppA1Local261GProof.closedCube_mono z (Nat.sub_le _ _) hyΛ)
        have hj1 := (j1_homogeneous_pair_sandwich F_M ι_M β z (C₂ * r) hβ_nn hR_ge1 hHom_M Λ
          Finset.Subset.rfl x y hxΛ hyΛ ⟨x, hx_M⟩ ⟨y, hy_M⟩
          (by simp [ι_M, hx_M]) (by simp [ι_M, hy_M])).1
        refine hj1.trans_eq ?_
        unfold FiniteGraph.pair FiniteGraph.expect boxExpect
        congr 1; funext σ; dsimp [obs]; simp [extend, hx_M, hy_M]
      have hlim_val : ∫ τ, obs τ ∂(fieldState β 0 : Measure (Site → Bool)) = plusPair β x y := by
        rw [hpair_free x y]
        unfold stateCorr
        have hseq_eq : (fun n : ℕ => boxExpect β (cube n) 0 fun σ => ∏ i : Fin 2, spin (σ (![x, y] i))) =
            (fun n : ℕ => ∫ τ, obs τ ∂(boxLaw β (cube n) 0 : Measure (Site → Bool))) := by
          funext n
          rw [integral_boxLaw_eq_boxExpect β (cube n) 0 obs hobs_cont hobs_bnd]
          congr 1; funext σ; simp [obs, Fin.prod_univ_two]
        rw [hseq_eq]
        exact (htend_f.limUnder_eq).symm
      rw [← hlim_val]
      exact ge_of_tendsto htend_f hev_lo
    -- `m^+_Λ(w) ≤ C_loc * √(criticalA (C₂ * r / 3))` for `w ∈ closedCube z (20 * r)`
    have hmean_Λ : ∀ w ∈ closedCube z (20 * r),
        0 ≤ boxMean β Λ (boundaryField β Λ (fun _ => 1)) w ∧
        boxMean β Λ (boundaryField β Λ (fun _ => 1)) w ≤
          C_loc * √(criticalA (C₂ * r / 3)) := by
      intro w hw20
      let s_loc : ℕ := C₂ * r / 3
      have hs_loc1 : 1 ≤ s_loc := by dsimp [s_loc]; omega
      have hs_loc_N : (s_loc : ℝ) ≤ cstar_loc * (N : ℝ) :=
        (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans hC2r_loc
      have hsub_s : closedCube w s_loc ⊆ closedCube z (C₂ * r - 2) := by
        intro q hq
        have hd1 := (mem_closedCube_iff_supDist w q s_loc).mp hq
        have hd2 := (mem_closedCube_iff_supDist z w (20 * r)).mp hw20
        have htri := supDist_triangle q w z
        exact (mem_closedCube_iff_supDist z q (C₂ * r - 2)).mpr (by omega)
      have hUw_Λ : closedCube w s_loc ⊆ Λ :=
        hsub_s.trans (AppA1Local261GProof.closedCube_mono z (by omega))
      have hnb_Uw : ∀ q ∈ closedCube w s_loc, neighbours q ⊆ Λ := by
        intro q hq u' hu'
        have hq_in : q ∈ closedCube z (C₂ * r - 2) := hsub_s hq
        have hadj := (AppA1Local261GProof.mem_neighbours_iff_adjacent q u').mp hu'
        exact AppA1Local261GProof.adjacent_mem_closedCube_of_pred (by omega : 1 ≤ C₂ * r - 1)
          (by convert hq_in using 2) hadj
      have hw_Uw : w ∈ closedCube w s_loc :=
        (mem_closedCube_iff_supDist w w s_loc).mpr (by unfold supDist supNorm; simp)
      obtain ⟨hnn_w, hle_w⟩ := (plusBox_pair_and_mean_antitone hβ_nn hUw_Λ hnb_Uw).2 w hw_Uw
      exact ⟨hnn_w, hle_w.trans (hlocβ.1 w s_loc hs_loc1 hs_loc_N).2⟩
    obtain ⟨hmx_nn, hmx_ub⟩ := hmean_Λ x hx20
    obtain ⟨hmy_nn, hmy_ub⟩ := hmean_Λ y hy20
    have hwidth :
        plusBoxExpect β Λ (fun τ => spin (τ x) * spin (τ y)) -
          boxExpect β Λ 0 (fun τ => spin (τ x) * spin (τ y)) ≤
        (C_loc ^ 2 * C_A * (4 : ℝ) ^ pPlus) * criticalA (C₂ * r) := by
      have hA_4 : criticalA (C₂ * r / 3) ≤ C_A * (4 : ℝ) ^ pPlus * criticalA (C₂ * r) := by
        have hrat := (div_le_iff₀ (h.critical.criticalA_pos (C₂ * r))).mp
          (hA_ratio (C₂ * r / 3) (C₂ * r) (by omega) (Nat.div_le_self _ _)).2
        have hquot : ((C₂ * r : ℕ) : ℝ) / ((C₂ * r / 3 : ℕ) : ℝ) ≤ 4 := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
          exact_mod_cast (by omega : C₂ * r ≤ 4 * (C₂ * r / 3))
        exact hrat.trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) hquot (by linarith)) hC_A.le)
            (h.critical.criticalA_pos (C₂ * r)).le)
      calc plusBoxExpect β Λ (fun τ => spin (τ x) * spin (τ y)) -
            boxExpect β Λ 0 (fun τ => spin (τ x) * spin (τ y))
          ≤ (C_loc * √(criticalA (C₂ * r / 3))) * (C_loc * √(criticalA (C₂ * r / 3))) :=
            hF_diff.trans (mul_le_mul hmx_ub hmy_ub hmy_nn (by positivity))
        _ = C_loc ^ 2 * criticalA (C₂ * r / 3) := by
            rw [show (C_loc * √(criticalA (C₂ * r / 3))) * (C_loc * √(criticalA (C₂ * r / 3))) =
              C_loc ^ 2 * (√(criticalA (C₂ * r / 3))) ^ 2 by ring,
              Real.sq_sqrt (h.critical.criticalA_pos _).le]
        _ ≤ (C_loc ^ 2 * C_A * (4 : ℝ) ^ pPlus) * criticalA (C₂ * r) := by
            linarith [mul_le_mul_of_nonneg_left hA_4 (sq_nonneg C_loc)]
    -- Bound `plusPair β x y` and `criticalA (C₂ * r)` by `criticalA (supDist x y)`
    have hd_ge1 : 1 ≤ supDist x y := by
      by_contra hlt
      have hd0 : supDist x y = 0 := by omega
      apply hxy; funext i
      have hi : ((x - y) i).natAbs ≤ 0 :=
        (Finset.le_sup (f := fun k : Fin 3 => ((x - y) k).natAbs) (Finset.mem_univ i)).trans hd0.le
      have h0 : x i - y i = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hi)
      omega
    have hd_le_C2r : supDist x y ≤ C₂ * r := by
      have hx_d := (mem_closedCube_iff_supDist z x (20 * r)).mp hx20
      have hy_d := (mem_closedCube_iff_supDist z y (20 * r)).mp hy20
      have htri := supDist_triangle x z y
      rw [supDist_comm z y] at htri
      omega
    have hyx_ne : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    have htr := (htrans 0 (y - x) x).1
    rw [zero_add, sub_add_cancel] at htr
    have hG_ub := (hGβ (y - x) hyx_ne).2
    have hnorm_eq : supNorm (y - x) = supDist x y := supDist_comm y x
    rw [← htr, hnorm_eq, Nat.min_eq_left (hd_le_C2r.trans hC2r_le_N)] at hG_ub
    have hAC2r_le : criticalA (C₂ * r) ≤ c_A⁻¹ * criticalA (supDist x y) := by
      have h1 := (hA_ratio (supDist x y) (C₂ * r) hd_ge1 hd_le_C2r).1
      have hge1 : (1 : ℝ) ≤ ((C₂ * r : ℕ) : ℝ) / (supDist x y : ℝ) :=
        (one_le_div (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr hd_le_C2r)
      have hc_le : c_A ≤ criticalA (supDist x y) / criticalA (C₂ * r) :=
        (le_mul_of_one_le_right hc_A.le (Real.one_le_rpow hge1 (by linarith))).trans h1
      have h2 := (le_div_iff₀ (h.critical.criticalA_pos (C₂ * r))).mp hc_le
      have hm := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc_A.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hc_A.ne', one_mul] at hm
    dsimp [C_raw]
    have hm_w := mul_le_mul_of_nonneg_left hAC2r_le
      (by positivity : 0 ≤ C_loc ^ 2 * C_A * (4 : ℝ) ^ pPlus)
    linarith [hF_hi, hfree_le_plus, hwidth, hG_ub, hm_w]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx20 y hy20 hxy vx vy hιx hιy
    have hle_CJ1 : C_raw ≤ C_J1 := (le_max_left _ _).trans (le_max_right _ _)
    exact (hpart1_raw x hx20 y hy20 hxy vx vy hιx hιy).trans
      (mul_le_mul_of_nonneg_right hle_CJ1 (h.critical.criticalA_pos _).le)
  · intro x hx20 y hy20 vx vy hιx hιy
    by_cases hxy : x = y
    · subst hxy
      have hv : vx = vy := Option.some.inj (hιx.symm.trans hιy)
      subst hv
      rw [sub_self, criticalPair_zero_zero, mul_one]
      exact (pairDeleted_bounds F ∅ vx vx).2.2.trans (le_max_left 1 _)
    · have h1 := hpart1_raw x hx20 y hy20 hxy vx vy hιx hιy
      have hyx_ne : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
      have hcp := (hcrit_pair (y - x) hyx_ne).1
      rw [show supNorm (y - x) = supDist x y from supDist_comm y x] at hcp
      have hA_le_cp : criticalA (supDist x y) ≤ c_A⁻¹ * criticalPair 0 (y - x) := by
        have hm := mul_le_mul_of_nonneg_left hcp (inv_nonneg.mpr hc_A.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hc_A.ne', one_mul] at hm
      have hle_CJ1 : C_raw / c_A ≤ C_J1 :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hcp_nn : 0 ≤ criticalPair 0 (y - x) :=
        le_trans (mul_nonneg hc_A.le (h.critical.criticalA_pos _).le) hcp
      calc F.pair vx vy ≤ C_raw * criticalA (supDist x y) := h1
        _ ≤ C_raw * (c_A⁻¹ * criticalPair 0 (y - x)) :=
            mul_le_mul_of_nonneg_left hA_le_cp (by dsimp [C_raw]; positivity)
        _ = (C_raw / c_A) * criticalPair 0 (y - x) := by ring
        _ ≤ C_J1 * criticalPair 0 (y - x) := mul_le_mul_of_nonneg_right hle_CJ1 hcp_nn
  · -- Part 3: Subgraph `(J2)` far-mark bound on `J ⊆ F`
    intro J hJF x hxr vx a hιx ha_out
    let s_loc : ℕ := r / 2
    have hs_loc1 : 1 ≤ s_loc := by dsimp [s_loc]; omega
    let U : Finset Site := closedCube x s_loc
    have hU_2r : U ⊆ closedCube z (2 * r) := by
      intro q hq
      have hd1 := (mem_closedCube_iff_supDist x q s_loc).mp hq
      have hd2 := (mem_closedCube_iff_supDist z x r).mp hxr
      have htri := supDist_triangle q x z
      exact (mem_closedCube_iff_supDist z q (2 * r)).mpr (by dsimp [s_loc] at hd1; omega)
    have hU_pred : U ⊆ closedCube z (C₂ * r - 1) :=
      hU_2r.trans (AppA1Local261GProof.closedCube_mono z (by omega : 2 * r ≤ C₂ * r - 1))
    have hx_U : x ∈ U :=
      (mem_closedCube_iff_supDist x x s_loc).mpr (by unfold supDist supNorm; simp)
    have hnot_pa : ¬ ∃ w ∈ U, ι w = some a := by
      rintro ⟨w, hwU, hιw⟩
      exact ha_out w (hU_2r hwU) hιw
    have hj2 := ((j2_condMean_and_far_pair F ι β z (C₂ * r) hβ_nn hR_ge1 hHom J hJF U hU_pred
      x hx_U vx hιx).2 a hnot_pa).2
    have hs_loc_N : (s_loc : ℝ) ≤ cstar_loc * (N : ℝ) :=
      (Nat.cast_le.mpr (by dsimp [s_loc]; omega : s_loc ≤ C₂ * r)).trans hC2r_loc
    have hloc1 := (hlocβ.1 x s_loc hs_loc1 hs_loc_N).2
    have hAs_Ar : criticalA s_loc ≤ C_A * (3 : ℝ) ^ pPlus * criticalA r := by
      have hrat := (div_le_iff₀ (h.critical.criticalA_pos r)).mp
        (hA_ratio s_loc r hs_loc1 (Nat.div_le_self r 2)).2
      have hquot : (r : ℝ) / (s_loc : ℝ) ≤ 3 := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
        exact_mod_cast (by dsimp [s_loc]; omega : r ≤ 3 * s_loc)
      exact hrat.trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hquot (by linarith)) hC_A.le)
          (h.critical.criticalA_pos r).le)
    have hle_CJ1 : C_loc * √(C_A * (3 : ℝ) ^ pPlus) ≤ C_J1 :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    calc J.pair a vx ≤ C_loc * √(criticalA s_loc) := hj2.trans hloc1
      _ ≤ C_loc * √(C_A * (3 : ℝ) ^ pPlus * criticalA r) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hAs_Ar) hC_loc.le
      _ = (C_loc * √(C_A * (3 : ℝ) ^ pPlus)) * √(criticalA r) := by
          rw [Real.sqrt_mul (by positivity)]; ring
      _ ≤ C_J1 * √(criticalA r) := mul_le_mul_of_nonneg_right hle_CJ1 (Real.sqrt_nonneg _)

/-- Construction of the `2^{18}`-separated band family `I_bands` between `r H^{-3ε/4}` and
`r H^{-ε/4}` separating near scales `s = ⌊r H^{-D_*}⌋₊` and `ϱ = ⌊r H^{-ε}⌋₊` from `r / 200`. -/
private lemma exists_regular_band_radii
    {ε D_star : ℝ} {n_min m_min : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 10) (hD1 : 1 ≤ D_star)
    (_hn_min : 1 ≤ n_min) (hm_min : 1 ≤ m_min) :
    let c_n : ℝ := (8 * Real.log ((2 ^ 18 : ℕ) : ℝ))⁻¹
    0 < c_n ∧
    ∃ H₀_band : ℝ, 2 ≤ H₀_band ∧
      ∀ (H : ℝ) (r : ℕ),
        H₀_band ≤ H → H ^ (D_star + 1) ≤ (r : ℝ) →
        ∃ I_bands : Finset ℕ,
          n_min ≤ I_bands.card ∧
          c_n * ε * Real.log H ≤ (I_bands.card : ℝ) ∧
          (∀ m ∈ I_bands, m_min ≤ m ∧ 200 * m ≤ r) ∧
          (∀ m₁ ∈ I_bands, ∀ m₂ ∈ I_bands, m₁ < m₂ → 2 ^ 18 * m₁ ≤ m₂) ∧
          (∀ m ∈ I_bands,
            ⌊(r : ℝ) * H ^ (-D_star)⌋₊ + 1 ≤ m ∧
            ⌊(r : ℝ) * H ^ (-ε)⌋₊ ≤ m ∧
            (r : ℝ) / (m : ℝ) ≤ 2 * H) := by
  intro c_n
  let B₀ : ℕ := 2 ^ 18
  have hB₀_gt1 : (1 : ℝ) < (B₀ : ℝ) := by dsimp [B₀]; norm_num
  have hlogB₀ : 0 < Real.log (B₀ : ℝ) := Real.log_pos hB₀_gt1
  have hcn_pos : 0 < c_n := by dsimp [c_n, B₀]; positivity
  refine ⟨hcn_pos, ?_⟩
  let H₀_band : ℝ :=
    max 16 (max (m_min : ℝ)
      (max ((200 : ℝ) ^ (2 / ε))
        (Real.exp ((4 * Real.log (B₀ : ℝ) / ε) * max 2 (n_min : ℝ)))))
  refine ⟨H₀_band, le_trans (by norm_num : (2 : ℝ) ≤ 16) (le_max_left 16 _), ?_⟩
  intro H r hH hr_pow
  have hH16 : 16 ≤ H := (le_max_left 16 _).trans hH
  have hH2 : 2 ≤ H := by linarith
  have hH_pos : 0 < H := by linarith
  have hH1 : 1 ≤ H := by linarith
  have hH_mmin : (m_min : ℝ) ≤ H :=
    (le_max_left _ _).trans ((le_max_right 16 _).trans hH)
  have hH_200 : (200 : ℝ) ^ (2 / ε) ≤ H :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right 16 _).trans hH))
  have hH_exp : Real.exp ((4 * Real.log (B₀ : ℝ) / ε) * max 2 (n_min : ℝ)) ≤ H :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right 16 _).trans hH))
  let m₀ : ℕ := ⌊(r : ℝ) * H ^ (-(3 * ε / 4))⌋₊
  let X_n : ℝ := (ε / (4 * Real.log (B₀ : ℝ))) * Real.log H
  let n_bands : ℕ := ⌊X_n⌋₊
  let I_bands : Finset ℕ := (Finset.range n_bands).image (fun k => B₀ ^ k * m₀)
  -- Lower bounds on `(r : ℝ) * H ^ (-(3 * ε / 4))` and `m₀`
  have hrH_ge_H : H ≤ (r : ℝ) * H ^ (-(3 * ε / 4)) := by
    calc H = H ^ (1 : ℝ) := (Real.rpow_one H).symm
      _ ≤ H ^ (D_star + 1 - 3 * ε / 4) :=
          Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
      _ = H ^ (D_star + 1) * H ^ (-(3 * ε / 4)) := by
          rw [← Real.rpow_add hH_pos, ← sub_eq_add_neg]
      _ ≤ (r : ℝ) * H ^ (-(3 * ε / 4)) :=
          mul_le_mul_of_nonneg_right hr_pow (Real.rpow_nonneg hH_pos.le _)
  have hm₀_ge_mmin : m_min ≤ m₀ := Nat.le_floor (hH_mmin.trans hrH_ge_H)
  have hm₀_ge2 : 2 ≤ m₀ := Nat.le_floor (by exact_mod_cast hH2.trans hrH_ge_H)
  have hm₀_pos : 0 < m₀ := by omega
  -- Lower bounds on `X_n` and `n_bands`
  have hXn_ge : max 2 (n_min : ℝ) ≤ X_n := by
    have hlog := Real.log_le_log (Real.exp_pos _) hH_exp
    rw [Real.log_exp] at hlog
    have hpos_f : 0 < ε / (4 * Real.log (B₀ : ℝ)) := by positivity
    have hm := mul_le_mul_of_nonneg_left hlog hpos_f.le
    dsimp [X_n]
    have hcancel : (ε / (4 * Real.log (B₀ : ℝ))) *
        ((4 * Real.log (B₀ : ℝ) / ε) * max 2 (n_min : ℝ)) = max 2 (n_min : ℝ) := by
      field_simp [hε0.ne', hlogB₀.ne']
    linarith
  have hn_ge_nmin : n_min ≤ n_bands := Nat.le_floor ((le_max_right 2 _).trans hXn_ge)
  have hn_ge_log : c_n * ε * Real.log H ≤ (n_bands : ℝ) := by
    have h2_le_Xn : 2 ≤ X_n := (le_max_left 2 _).trans hXn_ge
    have hlt := Nat.sub_one_lt_floor X_n
    have hXn_eq : c_n * ε * Real.log H = X_n / 2 := by
      dsimp [c_n, X_n, B₀]; ring
    linarith
  -- Strict monotonicity of `k ↦ B₀ ^ k * m₀`
  have hstep_B₀ : ∀ {k₁ k₂ : ℕ}, k₁ < k₂ → B₀ * (B₀ ^ k₁ * m₀) ≤ B₀ ^ k₂ * m₀ := by
    intro k₁ k₂ hlt
    have hpow : B₀ ^ (k₁ + 1) ≤ B₀ ^ k₂ :=
      Nat.pow_le_pow_right (by dsimp [B₀]; positivity) hlt
    calc B₀ * (B₀ ^ k₁ * m₀) = B₀ ^ (k₁ + 1) * m₀ := by rw [pow_succ']; ring
      _ ≤ B₀ ^ k₂ * m₀ := Nat.mul_le_mul_right m₀ hpow
  have hstrict : StrictMono (fun k : ℕ => B₀ ^ k * m₀) := by
    intro k₁ k₂ hlt
    have h1 : B₀ ^ k₁ * m₀ < B₀ * (B₀ ^ k₁ * m₀) := by
      have hpos : 0 < B₀ ^ k₁ * m₀ := Nat.mul_pos (Nat.pow_pos (by dsimp [B₀]; positivity)) hm₀_pos
      have hB2 : 2 ≤ B₀ := by dsimp [B₀]; norm_num
      calc B₀ ^ k₁ * m₀ < 2 * (B₀ ^ k₁ * m₀) := by omega
        _ ≤ B₀ * (B₀ ^ k₁ * m₀) := Nat.mul_le_mul_right _ hB2
    exact lt_of_lt_of_le h1 (hstep_B₀ hlt)
  have hcard_I : I_bands.card = n_bands := by
    dsimp [I_bands]
    rw [Finset.card_image_of_injective _ hstrict.injective, Finset.card_range]
  refine ⟨I_bands, hcard_I ▸ hn_ge_nmin, hcard_I ▸ hn_ge_log, ?_, ?_, ?_⟩
  · -- `m_min ≤ m ∧ 200 * m ≤ r`
    intro m hm
    obtain ⟨k, hk_rng, rfl⟩ := Finset.mem_image.mp hm
    have hk_lt : k < n_bands := Finset.mem_range.mp hk_rng
    have h1_le_pow : 1 ≤ B₀ ^ k := Nat.one_le_pow k B₀ (by dsimp [B₀]; positivity)
    refine ⟨hm₀_ge_mmin.trans (Nat.le_mul_of_pos_left m₀ h1_le_pow), ?_⟩
    have hk_le_Xn : (k : ℝ) ≤ X_n :=
      (Nat.cast_le.mpr hk_lt.le).trans (Nat.floor_le (le_trans zero_le_two ((le_max_left 2 _).trans hXn_ge)))
    have hB₀k_le : ((B₀ ^ k : ℕ) : ℝ) ≤ H ^ (ε / 4) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast,
        Real.rpow_def_of_pos (lt_trans zero_lt_one hB₀_gt1),
        Real.rpow_def_of_pos hH_pos]
      refine Real.exp_le_exp.mpr ?_
      have hm := mul_le_mul_of_nonneg_left hk_le_Xn hlogB₀.le
      dsimp [X_n] at hm
      have heq : Real.log (B₀ : ℝ) * ((ε / (4 * Real.log (B₀ : ℝ))) * Real.log H) =
          Real.log H * (ε / 4) := by
        field_simp [hlogB₀.ne']
      linarith
    have h200_le : (200 : ℝ) ≤ H ^ (ε / 2) := by
      have h1 := Real.rpow_le_rpow (by positivity) hH_200 (by positivity : 0 ≤ ε / 2)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 200),
        div_mul_div_cancel₀ hε0.ne', show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one] at h1
      exact h1
    have hm₀_le : (m₀ : ℝ) ≤ (r : ℝ) * H ^ (-(3 * ε / 4)) :=
      Nat.floor_le (le_trans hH_pos.le hrH_ge_H)
    have h200m_real : ((200 * (B₀ ^ k * m₀) : ℕ) : ℝ) ≤ (r : ℝ) := by
      push_cast
      calc (200 : ℝ) * ((B₀ : ℝ) ^ k * (m₀ : ℝ))
          = (200 : ℝ) * (((B₀ ^ k : ℕ) : ℝ) * (m₀ : ℝ)) := by push_cast; rfl
        _ ≤ H ^ (ε / 2) * (H ^ (ε / 4) * ((r : ℝ) * H ^ (-(3 * ε / 4)))) :=
            mul_le_mul h200_le
              (mul_le_mul hB₀k_le hm₀_le (Nat.cast_nonneg _) (Real.rpow_nonneg hH_pos.le _))
              (by positivity) (Real.rpow_nonneg hH_pos.le _)
        _ = (r : ℝ) * (H ^ (ε / 2) * H ^ (ε / 4) * H ^ (-(3 * ε / 4))) := by ring
        _ = (r : ℝ) := by
            rw [← Real.rpow_add hH_pos, ← Real.rpow_add hH_pos,
              show ε / 2 + ε / 4 + -(3 * ε / 4) = 0 by ring, Real.rpow_zero, mul_one]
    exact Nat.cast_le.mp h200m_real
  · -- `m₁ < m₂ → 2 ^ 18 * m₁ ≤ m₂`
    intro m₁ hm₁ m₂ hm₂ hlt
    obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hm₁
    obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp hm₂
    have hk_lt : k₁ < k₂ := by
      by_contra hge
      have hle : k₂ ≤ k₁ := Nat.le_of_not_lt hge
      have hm_le : B₀ ^ k₂ * m₀ ≤ B₀ ^ k₁ * m₀ := hstrict.monotone hle
      omega
    exact hstep_B₀ hk_lt
  · -- Near-mark separation & `(r : ℝ) / (m : ℝ) ≤ 2 * H`
    intro m hm
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hm
    have hm₀_le_m : m₀ ≤ B₀ ^ k * m₀ :=
      Nat.le_mul_of_pos_left m₀ (Nat.one_le_pow k B₀ (by dsimp [B₀]; positivity))
    have hs1_le_m₀ : ⌊(r : ℝ) * H ^ (-D_star)⌋₊ + 1 ≤ m₀ := by
      have hrHD_ge : H ≤ (r : ℝ) * H ^ (-D_star) := by
        calc H = H ^ (1 : ℝ) := (Real.rpow_one H).symm
          _ = H ^ (D_star + 1) * H ^ (-D_star) := by
              rw [← Real.rpow_add hH_pos]; congr 1; ring
          _ ≤ (r : ℝ) * H ^ (-D_star) :=
              mul_le_mul_of_nonneg_right hr_pow (Real.rpow_nonneg hH_pos.le _)
      have h4_le : (4 : ℝ) ≤ H ^ (D_star - 3 * ε / 4) := by
        calc (4 : ℝ) = √((4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)).symm
          _ = √16 := by norm_num
          _ ≤ √H := Real.sqrt_le_sqrt hH16
          _ = H ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow H
          _ ≤ H ^ (D_star - 3 * ε / 4) :=
              Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
      have hfl_le : (⌊(r : ℝ) * H ^ (-D_star)⌋₊ : ℝ) ≤ (r : ℝ) * H ^ (-D_star) :=
        Nat.floor_le (le_trans hH_pos.le hrHD_ge)
      refine Nat.le_floor ?_
      push_cast
      calc (⌊(r : ℝ) * H ^ (-D_star)⌋₊ : ℝ) + 1
          ≤ (r : ℝ) * H ^ (-D_star) + 1 := by linarith
        _ ≤ 4 * ((r : ℝ) * H ^ (-D_star)) := by linarith [hH16.trans hrHD_ge]
        _ ≤ H ^ (D_star - 3 * ε / 4) * ((r : ℝ) * H ^ (-D_star)) :=
            mul_le_mul_of_nonneg_right h4_le (le_trans hH_pos.le hrHD_ge)
        _ = (r : ℝ) * (H ^ (D_star - 3 * ε / 4) * H ^ (-D_star)) := by ring
        _ = (r : ℝ) * H ^ (-(3 * ε / 4)) := by
            rw [← Real.rpow_add hH_pos, show (D_star - 3 * ε / 4) + -D_star = -(3 * ε / 4) by ring]
    have hϱ_le_m₀ : ⌊(r : ℝ) * H ^ (-ε)⌋₊ ≤ m₀ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)) (Nat.cast_nonneg r))
    refine ⟨hs1_le_m₀.trans hm₀_le_m, hϱ_le_m₀.trans hm₀_le_m, ?_⟩
    have hm_pos : (0 : ℝ) < ((B₀ ^ k * m₀ : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le hm₀_pos hm₀_le_m)
    rw [div_le_iff₀ hm_pos]
    have hm₀_lb : (1 / 2 : ℝ) * ((r : ℝ) * H ^ (-(3 * ε / 4))) ≤ (m₀ : ℝ) := by
      have hlt := Nat.sub_one_lt_floor ((r : ℝ) * H ^ (-(3 * ε / 4)))
      have hge2 : (2 : ℝ) ≤ (r : ℝ) * H ^ (-(3 * ε / 4)) := hH2.trans hrH_ge_H
      linarith
    have hH_inv_le : H⁻¹ ≤ H ^ (-(3 * ε / 4)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
    calc (r : ℝ) = (2 * H) * ((1 / 2 : ℝ) * ((r : ℝ) * H⁻¹)) := by
          field_simp [hH_pos.ne']
      _ ≤ (2 * H) * ((1 / 2 : ℝ) * ((r : ℝ) * H ^ (-(3 * ε / 4)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hH_inv_le (Nat.cast_nonneg r)) (by positivity))
            (by positivity)
      _ ≤ (2 * H) * (m₀ : ℝ) := mul_le_mul_of_nonneg_left hm₀_lb (by positivity)
      _ ≤ (2 * H) * ((B₀ ^ k * m₀ : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm₀_le_m) (by positivity)

private lemma adjacent_oriented_bond {z z' : Site} (hadj : Adjacent z z') :
    ∃ (z₀ : Site) (dir : Fin 3),
      (z₀ = z ∧ z' = z + Pi.single dir 1) ∨ (z₀ = z' ∧ z = z' + Pi.single dir 1) := by
  unfold Adjacent at hadj
  rw [Fin.sum_univ_three] at hadj
  have h0 : 0 ≤ |z 0 - z' 0| := abs_nonneg _
  have h1 : 0 ≤ |z 1 - z' 1| := abs_nonneg _
  have h2 : 0 ≤ |z 2 - z' 2| := abs_nonneg _
  have hz0 : |z 0 - z' 0| = 0 ↔ z 0 = z' 0 := by rw [abs_eq_zero, sub_eq_zero]
  have hz1 : |z 1 - z' 1| = 0 ↔ z 1 = z' 1 := by rw [abs_eq_zero, sub_eq_zero]
  have hz2 : |z 2 - z' 2| = 0 ↔ z 2 = z' 2 := by rw [abs_eq_zero, sub_eq_zero]
  have htri : (|z 0 - z' 0| = 1 ∧ |z 1 - z' 1| = 0 ∧ |z 2 - z' 2| = 0) ∨
      (|z 0 - z' 0| = 0 ∧ |z 1 - z' 1| = 1 ∧ |z 2 - z' 2| = 0) ∨
      (|z 0 - z' 0| = 0 ∧ |z 1 - z' 1| = 0 ∧ |z 2 - z' 2| = 1) := by omega
  have hcases : (|z 0 - z' 0| = 1 ∧ z 1 = z' 1 ∧ z 2 = z' 2) ∨
      (z 0 = z' 0 ∧ |z 1 - z' 1| = 1 ∧ z 2 = z' 2) ∨
      (z 0 = z' 0 ∧ z 1 = z' 1 ∧ |z 2 - z' 2| = 1) := by
    simpa only [hz0, hz1, hz2] using htri
  rcases hcases with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · rcases eq_or_eq_neg_of_abs_eq ha with hpos | hneg
    · refine ⟨z', 0, Or.inr ⟨rfl, ?_⟩⟩; funext i; fin_cases i <;> simp <;> omega
    · refine ⟨z, 0, Or.inl ⟨rfl, ?_⟩⟩; funext i; fin_cases i <;> simp <;> omega
  · rcases eq_or_eq_neg_of_abs_eq hb with hpos | hneg
    · refine ⟨z', 1, Or.inr ⟨rfl, ?_⟩⟩; funext i; fin_cases i <;> simp <;> omega
    · refine ⟨z, 1, Or.inl ⟨rfl, ?_⟩⟩; funext i; fin_cases i <;> simp <;> omega
  · rcases eq_or_eq_neg_of_abs_eq hc with hpos | hneg
    · refine ⟨z', 2, Or.inr ⟨rfl, ?_⟩⟩; funext i; fin_cases i <;> simp <;> omega
    · refine ⟨z, 2, Or.inl ⟨rfl, ?_⟩⟩; funext i; fin_cases i <;> simp <;> omega

set_option maxHeartbeats 4000000 in
/-- Unoriented-bond wrapper around `lem_A_7_join_bond_full` for any `Adjacent z z'`
(`ι z = some vz`, `ι z' = some vz'`) on `F` homogeneous in `closedCube z (C₂ * r)`:
applies `lem_A_7_join_bond_full` at `(z₀, dir)` (`z₀ ∈ {z, z'}`) and radius `r' = r - 1` so all
geometric supports and conditional-mean predicates stay strictly inside `closedCube z (2 * r)`. -/
private lemma lem_A_7_join_bond_adjacent {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hPrior : AppAPriorPaperCitations Δ E δ) :
    ∃ (cstar ω C_ope c_b c_I C_X : ℝ) (C₂_min r₀ : ℕ) (ratio_min : ℝ),
      0 < cstar ∧ 0 < ω ∧ 0 < C_ope ∧ 0 < c_b ∧ 0 < c_I ∧ 0 < C_X ∧
      60 ≤ C₂_min ∧ 21 ≤ r₀ ∧ 16 ≤ ratio_min ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        let N := firstExcessScale β δ
        ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V) (ι : Site → Option V)
          (z z' : Site) (vz vz' : V) (s r C₂ : ℕ),
          C₂_min ≤ C₂ → r₀ ≤ r → 1 ≤ s → ⌊ratio_min⌋₊ ≤ s → ratio_min * (s : ℝ) ≤ (r : ℝ) →
          ((C₂ * r : ℕ) : ℝ) ≤ cstar * (N : ℝ) →
          Adjacent z z' →
          IsHomogeneousInCube F ι β z (C₂ * r) →
          ι z = some vz → ι z' = some vz' →
          ∃ (S_π₁ S_π₂ S_ν₁ S_ν₂ : Finset Site) (π₁ π₂ ν₁ ν₂ : Site → ℝ) (b c_star : ℝ),
            S_π₁ ⊆ closedCube z (s + 1) ∧ S_π₂ ⊆ closedCube z (s + 1) ∧
            (∀ x, 0 ≤ π₁ x ∧ 0 ≤ π₂ x ∧ 0 ≤ ν₁ x ∧ 0 ≤ ν₂ x) ∧
            (∀ x, x ∉ S_π₁ → π₁ x = 0) ∧ (∀ x, x ∉ S_π₂ → π₂ x = 0) ∧
            (∀ x, x ∉ S_ν₁ → ν₁ x = 0) ∧ (∀ x, x ∉ S_ν₂ → ν₂ x = 0) ∧
            (∑ x ∈ S_π₁, π₁ x = 1) ∧ (∑ x ∈ S_π₂, π₂ x = 1) ∧
            (∑ x ∈ S_ν₁, ν₁ x = 1) ∧ (∑ x ∈ S_ν₂, ν₂ x = 1) ∧
            (∀ x, π₁ x ≤ C_ope / (s : ℝ) ^ 3 ∧ π₂ x ≤ C_ope / (s : ℝ) ^ 3) ∧
            (∀ x, ν₁ x ≤ C_X / (r : ℝ) ^ 3 ∧ ν₂ x ≤ C_X / (r : ℝ) ^ 3) ∧
            (∀ x ∈ S_ν₁ ∪ S_ν₂, x ∈ closedCube z (2 * r) ∧ x ∉ closedCube z (r / 4)) ∧
            0 < b ∧
            c_b * (criticalA s / bondNorm (s : ℝ)) ≤ b ∧
            ∃ (p : V → Prop) (_ : DecidablePred p),
              (∀ v, p v → ∃ q ∈ closedCube z (2 * r), ι q = some v) ∧
              (let π₁_F := embeddedWeight ι S_π₁ π₁
               let π₂_F := embeddedWeight ι S_π₂ π₂
               let ν₁_F := embeddedWeight ι S_ν₁ ν₁
               let ν₂_F := embeddedWeight ι S_ν₂ ν₂
               (∀ η : {v : V // ¬ p v} → Bool,
                 |AppA1Local261GProof.condMeanOn F p
                   (fun σ => linearSpin π₁_F σ * linearSpin π₂_F σ -
                     b * (spin (σ vz) * spin (σ vz'))) η - c_star| ≤
                   C_ope * b * bondNorm (r : ℝ) * ((s : ℝ) / (r : ℝ)) ^ ω) ∧
               c_I * b * bondNorm (r : ℝ) * criticalA r ≤
                 F.cov (fun σ => linearSpin π₁_F σ * linearSpin π₂_F σ)
                   (fun σ => linearSpin ν₁_F σ * linearSpin ν₂_F σ)) := by
  let pMinus : ℝ := (1 + 2 * Δ) / 2
  let pPlus : ℝ := (2 * Δ + 3 / 2) / 2
  have hpM1 : 1 < pMinus := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpM2 : pMinus < 2 * Δ := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpP1 : 2 * Δ < pPlus := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  have hpP2 : pPlus < 3 / 2 := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  obtain ⟨c_A, _, hc_A, _, _, hA_ratio⟩ :=
    h.critical.critical_pair_bounds pMinus pPlus hpM1 hpM2 hpP1 hpP2
  obtain ⟨c_d, C_d, hc_d, hC_d, hd_ratio⟩ := h.critical.bondNorm_ratio 1 zero_lt_one
  obtain ⟨cstar_7, ω, C_ope0, c_b, _, c_I0, C_X0, C₂_min, r₀_0, ratio_0,
    hc_7, hω, hC_ope0, hc_b, _, hc_I0, hC_X0, hC₂_60, hr₀_20, hrat_8, hev_7⟩ :=
    lem_A_7_join_bond_full h hPrior
  let C_ope : ℝ := C_ope0 * (c_d⁻¹ * (2 : ℝ) ^ (E + 1)) * (2 : ℝ) ^ ω
  let c_I : ℝ := c_I0 * c_A * C_d⁻¹
  let C_X : ℝ := 8 * C_X0
  let r₀ : ℕ := max 21 (r₀_0 + 1)
  let ratio_min : ℝ := 2 * ratio_0
  refine ⟨cstar_7, ω, C_ope, c_b, c_I, C_X, C₂_min, r₀, ratio_min,
    hc_7, hω, by dsimp [C_ope]; positivity, hc_b, by dsimp [c_I]; positivity,
    by dsimp [C_X]; positivity, hC₂_60, le_max_left _ _, by dsimp [ratio_min]; linarith, ?_⟩
  filter_upwards [hev_7] with β h7β
  classical
  intro N V _ _ F ι z z' vz vz' s r C₂ hC₂ hr_r0 hs1 hsmin hrat hC2r_N hadj hHom hιz hιz'
  have hsmall : ⌊ratio_0⌋₊ ≤ s :=
    (Nat.floor_mono (show ratio_0 ≤ ratio_min by dsimp [ratio_min]; linarith only [hrat_8])).trans hsmin
  obtain ⟨z₀, dir, horient⟩ := adjacent_oriented_bond hadj
  have hz₀_dist : supDist z₀ z ≤ 1 := by
    rcases horient with ⟨rfl, _⟩ | ⟨rfl, hzz'⟩
    · unfold supDist supNorm; simp
    · rw [hzz']
      unfold supDist supNorm
      refine Finset.sup_le fun i _ => ?_
      by_cases hi : i = dir
      · subst hi; simp
      · simp [hi]
  have hr21 : 21 ≤ r := (le_max_left 21 _).trans hr_r0
  have hr₀_1 : r₀_0 + 1 ≤ r := (le_max_right 21 _).trans hr_r0
  let r' : ℕ := r - 1
  have hr'_ge_r0 : r₀_0 ≤ r' := by dsimp [r']; omega
  have hr'_20 : 20 ≤ r' := hr₀_20.trans hr'_ge_r0
  have hr'_le_r : r' ≤ r := Nat.sub_le r 1
  have hr_le_2r' : (r : ℝ) ≤ 2 * (r' : ℝ) := by
    have : r ≤ 2 * r' := by dsimp [r']; omega
    exact_mod_cast this
  have hrat' : ratio_0 * (s : ℝ) ≤ (r' : ℝ) := by
    have h1 : 2 * (ratio_0 * (s : ℝ)) ≤ (r : ℝ) := by
      dsimp [ratio_min] at hrat; linarith
    have h2 : (r : ℝ) ≤ 2 * (r' : ℝ) := hr_le_2r'
    linarith
  have hC2r'_N : ((C₂ * r' : ℕ) : ℝ) ≤ cstar_7 * (N : ℝ) :=
    (Nat.cast_le.mpr (Nat.mul_le_mul_left C₂ hr'_le_r)).trans hC2r_N
  have h60 : 60 ≤ C₂ := hC₂_60.trans hC₂
  have h60r : 60 * r ≤ C₂ * r := Nat.mul_le_mul_right r h60
  have h60r' : 60 * r' ≤ C₂ * r' := Nat.mul_le_mul_right r' h60
  have hsub_C2 : closedCube z₀ (C₂ * r') ⊆ closedCube z (C₂ * r) := by
    intro q hq
    have hqd := (mem_closedCube_iff_supDist z₀ q (C₂ * r')).mp hq
    have htri := supDist_triangle q z₀ z
    have hmul : C₂ * r' + 1 ≤ C₂ * r := by
      have h1 : C₂ * (r' + 1) = C₂ * r := congrArg (C₂ * ·) (by dsimp [r']; omega)
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
    exact (mem_closedCube_iff_supDist z q (C₂ * r)).mpr
      ((htri.trans (Nat.add_le_add hqd hz₀_dist)).trans hmul)
  have hHom' : IsHomogeneousInCube F ι β z₀ (C₂ * r') :=
    isHomogeneousInCube_mono (by omega : 1 ≤ C₂ * r') hsub_C2 hHom
  obtain ⟨S_π₁, S_π₂, S_ν₁, S_ν₂, π₁, π₂, ν₁, ν₂, b, c_star,
    _, _, hSπ₁_s, hSπ₂_s, hweights_nn, hπ₁_supp, hπ₂_supp, hν₁_supp, hν₂_supp,
    hπ₁_sum, hπ₂_sum, hν₁_sum, hν₂_sum, hπ_dens, hν_dens, hSν_range,
    hb_pos, hb_lo, _, hOPE_cond, hCov_YX⟩ :=
    h7β F ι z₀ dir s r' C₂ hC₂ hr'_ge_r0 hs1 hsmall hrat' hC2r'_N hHom'
  have hSπ_sub : closedCube z₀ s ⊆ closedCube z (s + 1) := by
    intro q hq
    have hqd := (mem_closedCube_iff_supDist z₀ q s).mp hq
    have htri := supDist_triangle q z₀ z
    exact (mem_closedCube_iff_supDist z q (s + 1)).mpr (by omega)
  have hr'_pos : (0 : ℝ) < (r' : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hν_dens_r : ∀ x, ν₁ x ≤ C_X / (r : ℝ) ^ 3 ∧ ν₂ x ≤ C_X / (r : ℝ) ^ 3 := by
    intro x
    have hcube : (r : ℝ) ^ 3 ≤ 8 * (r' : ℝ) ^ 3 := by
      have h1 : (r : ℝ) ^ 3 ≤ (2 * (r' : ℝ)) ^ 3 :=
        pow_le_pow_left₀ hr_pos.le hr_le_2r' 3
      linarith [show (2 * (r' : ℝ)) ^ 3 = 8 * (r' : ℝ) ^ 3 by ring]
    have hinv : C_X0 / (r' : ℝ) ^ 3 ≤ (8 * C_X0) / (r : ℝ) ^ 3 := by
      rw [div_le_div_iff₀ (pow_pos hr'_pos 3) (pow_pos hr_pos 3)]
      nlinarith
    exact ⟨(hν_dens x).1.trans hinv, (hν_dens x).2.trans hinv⟩
  have hSν_z : ∀ x ∈ S_ν₁ ∪ S_ν₂, x ∈ closedCube z (2 * r) ∧ x ∉ closedCube z (r / 4) := by
    intro x hx
    obtain ⟨hx_2r', _, hr'_le3⟩ := hSν_range x hx
    have hxd := (mem_closedCube_iff_supDist z₀ x (2 * r')).mp hx_2r'
    have htri1 := supDist_triangle x z₀ z
    refine ⟨(mem_closedCube_iff_supDist z x (2 * r)).mpr (by dsimp [r'] at hxd; omega), ?_⟩
    intro hx_in
    have hsup := (mem_closedCube_iff_supDist z x (r / 4)).mp hx_in
    have htri2 := supDist_triangle x z z₀
    rw [supDist_comm z z₀] at htri2
    dsimp [r'] at hr'_le3
    omega
  -- Compare `criticalA r'` and `bondNorm r'` with `criticalA r` and `bondNorm r`
  have hAr'_ge : c_A * criticalA r ≤ criticalA r' := by
    have h1 := (hA_ratio r' r (by omega) hr'_le_r).1
    have hge1 : (1 : ℝ) ≤ (r : ℝ) / (r' : ℝ) := (one_le_div hr'_pos).mpr (Nat.cast_le.mpr hr'_le_r)
    have hc_le : c_A ≤ criticalA r' / criticalA r :=
      (le_mul_of_one_le_right hc_A.le (Real.one_le_rpow hge1 (by linarith))).trans h1
    exact (le_div_iff₀ (h.critical.criticalA_pos r)).mp hc_le
  obtain ⟨hdr_lo, hdr_hi⟩ := hd_ratio (r' : ℝ) (r : ℝ) (by exact_mod_cast (by omega : 1 ≤ r'))
    (Nat.cast_le.mpr hr'_le_r)
  have hdr'_pos : 0 < bondNorm (r' : ℝ) :=
    h.critical.bondNorm_pos (r' : ℝ) (by exact_mod_cast (by omega : 1 ≤ r'))
  have hdr_pos : 0 < bondNorm (r : ℝ) :=
    h.critical.bondNorm_pos (r : ℝ) (by exact_mod_cast (by omega : 1 ≤ r))
  have hdr'_ge : C_d⁻¹ * bondNorm (r : ℝ) ≤ bondNorm (r' : ℝ) := by
    have hge1 : (1 : ℝ) ≤ (r : ℝ) / (r' : ℝ) := (one_le_div hr'_pos).mpr (Nat.cast_le.mpr hr'_le_r)
    have hrpow_le1 : ((r : ℝ) / (r' : ℝ)) ^ (-E + 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hge1 (by linarith [h.critical.energy_gt])
    have hle : bondNorm (r : ℝ) ≤ C_d * bondNorm (r' : ℝ) :=
      ((div_le_iff₀ hdr'_pos).mp hdr_hi).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right hC_d.le hrpow_le1) hdr'_pos.le)
    have hm := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hC_d.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hC_d.ne', one_mul] at hm
  have hdr'_le : bondNorm (r' : ℝ) ≤ (c_d⁻¹ * (2 : ℝ) ^ (E + 1)) * bondNorm (r : ℝ) := by
    have hquot : (r : ℝ) / (r' : ℝ) ≤ 2 := (div_le_iff₀ hr'_pos).mpr hr_le_2r'
    have hquot_pos : 0 < (r : ℝ) / (r' : ℝ) := div_pos hr_pos hr'_pos
    have hrpow_ge : (2 : ℝ) ^ (-E - 1) ≤ ((r : ℝ) / (r' : ℝ)) ^ (-E - 1) :=
      Real.rpow_le_rpow_of_nonpos hquot_pos hquot (by linarith [h.critical.energy_gt])
    have hlo : (c_d * (2 : ℝ) ^ (-E - 1)) * bondNorm (r' : ℝ) ≤ bondNorm (r : ℝ) :=
      (le_div_iff₀ hdr'_pos).mp ((mul_le_mul_of_nonneg_left hrpow_ge hc_d.le).trans hdr_lo)
    have hfac_pos : 0 < c_d * (2 : ℝ) ^ (-E - 1) := by positivity
    have hm := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hfac_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hfac_pos.ne', one_mul] at hm
    refine hm.trans_eq ?_
    rw [mul_inv, show -E - 1 = -(E + 1) by ring, Real.rpow_neg zero_le_two, inv_inv]
  have he_eq : ∀ σ : V → Bool,
      edgeSpin (z₀, dir) (AppA1Local261GProof.pullConfig ι σ) = spin (σ vz) * spin (σ vz') := by
    intro σ
    rcases horient with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · dsimp [edgeSpin]; simp [AppA1Local261GProof.pullConfig, hιz, hιz']
    · dsimp [edgeSpin]; simp [AppA1Local261GProof.pullConfig, hιz, hιz', mul_comm]
  let U := AppA1Local261GProof.ballSites z₀ (C₂ * r') ((r' : ℝ) / 8)
  let p : V → Prop := fun v => ∃ q ∈ U, ι q = some v
  have hp_sub : ∀ v, p v → ∃ q ∈ closedCube z (2 * r), ι q = some v := by
    rintro v ⟨q, hqU, hιq⟩
    have hnorm : ‖scaled 1 (q - z₀)‖ ≤ (r' : ℝ) / 8 := (Finset.mem_filter.mp hqU).2
    have hsup_z₀ : (supDist q z₀ : ℝ) ≤ (r' : ℝ) / 8 :=
      (AppA1Local261GProof.supDist_le_norm_scaled_one q z₀).trans hnorm
    have hsup_nat : supDist q z₀ ≤ r' := by
      have : (supDist q z₀ : ℝ) ≤ (r' : ℝ) := hsup_z₀.trans (by linarith)
      exact Nat.cast_le.mp this
    have htri := supDist_triangle q z₀ z
    exact ⟨q, (mem_closedCube_iff_supDist z q (2 * r)).mpr (by dsimp [r'] at hsup_nat; omega), hιq⟩
  have hCope_ge : C_ope0 ≤ C_ope := by
    have hd1 := (hd_ratio 1 1 le_rfl le_rfl).1
    simp only [div_self one_ne_zero, Real.one_rpow, mul_one,
      div_self (h.critical.bondNorm_pos 1 le_rfl).ne'] at hd1
    have hcd_inv : 1 ≤ c_d⁻¹ := (one_le_inv₀ hc_d).mpr hd1
    have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (E + 1) :=
      Real.one_le_rpow one_le_two (by linarith [h.critical.energy_gt])
    have h1 : (1 : ℝ) ≤ c_d⁻¹ * (2 : ℝ) ^ (E + 1) := by nlinarith
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ω := Real.one_le_rpow one_le_two hω.le
    dsimp [C_ope]
    calc C_ope0 = C_ope0 * 1 * 1 := by ring
      _ ≤ C_ope0 * (c_d⁻¹ * (2 : ℝ) ^ (E + 1)) * (2 : ℝ) ^ ω :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hC_ope0.le) h2 zero_le_one (by positivity)
  refine ⟨S_π₁, S_π₂, S_ν₁, S_ν₂, π₁, π₂, ν₁, ν₂, b, c_star,
    hSπ₁_s.trans hSπ_sub, hSπ₂_s.trans hSπ_sub, hweights_nn,
    hπ₁_supp, hπ₂_supp, hν₁_supp, hν₂_supp,
    hπ₁_sum, hπ₂_sum, hν₁_sum, hν₂_sum,
    fun x => ⟨(hπ_dens x).1.trans (mul_le_mul_of_nonneg_right hCope_ge
      (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg s) 3))),
      (hπ_dens x).2.trans (mul_le_mul_of_nonneg_right hCope_ge
      (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg s) 3)))⟩,
    hν_dens_r, hSν_z, hb_pos, hb_lo, p, inferInstance, hp_sub, ?_, ?_⟩
  · intro η
    have hfun :
        (fun σ : V → Bool =>
          linearSpin (embeddedWeight ι S_π₁ π₁) σ * linearSpin (embeddedWeight ι S_π₂ π₂) σ -
            b * (spin (σ vz) * spin (σ vz'))) =
        (fun σ =>
          linearSpin (embeddedWeight ι S_π₁ π₁) σ * linearSpin (embeddedWeight ι S_π₂ π₂) σ -
            b * edgeSpin (z₀, dir) (AppA1Local261GProof.pullConfig ι σ)) := by
      funext σ; rw [he_eq σ]
    rw [hfun]
    have hsr' : ((s : ℝ) / (r' : ℝ)) ^ ω ≤ (2 : ℝ) ^ ω * ((s : ℝ) / (r : ℝ)) ^ ω := by
      have h1 : (s : ℝ) / (r' : ℝ) ≤ 2 * ((s : ℝ) / (r : ℝ)) := by
        rw [div_le_iff₀ hr'_pos]
        calc (s : ℝ) = ((s : ℝ) / (r : ℝ)) * (r : ℝ) := by field_simp [hr_pos.ne']
          _ ≤ ((s : ℝ) / (r : ℝ)) * (2 * (r' : ℝ)) :=
              mul_le_mul_of_nonneg_left hr_le_2r' (div_nonneg (Nat.cast_nonneg s) hr_pos.le)
          _ = 2 * ((s : ℝ) / (r : ℝ)) * (r' : ℝ) := by ring
      calc ((s : ℝ) / (r' : ℝ)) ^ ω
          ≤ (2 * ((s : ℝ) / (r : ℝ))) ^ ω :=
            Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg s) hr'_pos.le) h1 hω.le
        _ = (2 : ℝ) ^ ω * ((s : ℝ) / (r : ℝ)) ^ ω :=
            Real.mul_rpow zero_le_two (div_nonneg (Nat.cast_nonneg s) hr_pos.le)
    calc |AppA1Local261GProof.condMeanOn F p
            (fun σ => linearSpin (embeddedWeight ι S_π₁ π₁) σ *
              linearSpin (embeddedWeight ι S_π₂ π₂) σ -
              b * edgeSpin (z₀, dir) (AppA1Local261GProof.pullConfig ι σ)) η - c_star|
        ≤ C_ope0 * b * bondNorm (r' : ℝ) * ((s : ℝ) / (r' : ℝ)) ^ ω := hOPE_cond η
      _ ≤ C_ope0 * b * ((c_d⁻¹ * (2 : ℝ) ^ (E + 1)) * bondNorm (r : ℝ)) *
            ((2 : ℝ) ^ ω * ((s : ℝ) / (r : ℝ)) ^ ω) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left hdr'_le (mul_nonneg hC_ope0.le hb_pos.le))
            hsr' (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg s) hr'_pos.le) _)
            (by positivity)
      _ = C_ope * b * bondNorm (r : ℝ) * ((s : ℝ) / (r : ℝ)) ^ ω := by
          dsimp [C_ope]; ring
  · calc c_I * b * bondNorm (r : ℝ) * criticalA r
        = c_I0 * b * (C_d⁻¹ * bondNorm (r : ℝ)) * (c_A * criticalA r) := by
          dsimp [c_I]; ring
      _ ≤ c_I0 * b * bondNorm (r' : ℝ) * criticalA r' :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left hdr'_ge (mul_nonneg hc_I0.le hb_pos.le))
            hAr'_ge (mul_nonneg hc_A.le (h.critical.criticalA_pos r).le)
            (mul_nonneg (mul_nonneg hc_I0.le hb_pos.le) hdr'_pos.le)
      _ ≤ F.cov (fun σ => linearSpin (embeddedWeight ι S_π₁ π₁) σ *
            linearSpin (embeddedWeight ι S_π₂ π₂) σ)
          (fun σ => linearSpin (embeddedWeight ι S_ν₁ ν₁) σ *
            linearSpin (embeddedWeight ι S_ν₂ ν₂) σ) := hCov_YX

/-- Zero-field free-box pair correlation is monotone under `U ⊆ Λ` for `0 ≤ β` (Griffiths II). -/
private lemma freeBox_pair_mono {β : ℝ} (hβ : 0 ≤ β) {U Λ : Finset Site} (hUΛ : U ⊆ Λ)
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
    funext σ; dsimp only; simp [extend, hxΛ, hyΛ]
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
        change spin (if ha : p ⟨x, hxΛ⟩ then ξ ⟨⟨x, hxΛ⟩, ha⟩ else η ⟨⟨x, hxΛ⟩, ha⟩) *
            spin (if ha : p ⟨y, hyΛ⟩ then ξ ⟨⟨y, hyΛ⟩, ha⟩ else η ⟨⟨y, hyΛ⟩, ha⟩) = _
        dsimp only [p]
        simp only [hx, hy, ↓reduceDIte]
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
    change gibbsMean (fun a b : {a : Λ // p a} => coupling β a.1.1 b.1.1) (fun _ => 0)
        (fun ξ => spin (ξ (emb ⟨x, hx⟩)) * spin (ξ (emb ⟨y, hy⟩))) = _
    rw [← hrel']
    unfold boxExpect
    congr 1
    funext σ; dsimp only; simp [extend, hx, hy]
  rw [← hlhs, ← hrhs]
  exact hmono

/-- Translation invariance of zero-field free-box pair expectations between `cube m` and
`closedCube x m`. -/
private lemma freeBox_pair_translate (β : ℝ) (x y : Site) (m : ℕ)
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

private lemma criticalPair_self_eq_one (x : Site) : criticalPair x x = 1 := by
  unfold criticalPair criticalCorr stateCorr
  have h1 : (fun n : ℕ => boxExpect criticalCoupling (cube n) 0
      (fun σ => ∏ i : Fin 2, spin (σ (![x, x] i)))) = fun _ => (1 : ℝ) := by
    funext n
    unfold boxExpect
    have hprod : (fun σ : cube n → Bool =>
        ∏ i : Fin 2, spin (extend (cube n) σ (![x, x] i))) = fun _ => (1 : ℝ) := by
      funext σ
      rw [Fin.prod_univ_two]
      exact spin_mul_self _
    rw [hprod]
    exact gibbsMean_const _ _ 1
  rw [h1]
  exact tendsto_const_nhds.limUnder_eq

/-- Convergence, nonnegativity, and translation invariance of `criticalPair`:
`0 ≤ criticalPair x y` and `criticalPair x y = criticalPair 0 (y - x)`. -/
private lemma criticalPair_eq_sub {Δ E : ℝ} (hcrit : CriticalTheoryInputs Δ E) (x y : Site) :
    0 ≤ criticalPair x y ∧ criticalPair x y = criticalPair 0 (y - x) := by
  have hβc_nn : 0 ≤ criticalCoupling := criticalCoupling_nonneg
  have htend : ∀ a b : Site,
      Tendsto (fun n : ℕ => boxExpect criticalCoupling (cube n) 0
        (fun σ => spin (σ a) * spin (σ b))) atTop (𝓝 (criticalPair a b)) := by
    intro a b
    let obs : (Site → Bool) → ℝ := fun σ => spin (σ a) * spin (σ b)
    have hs : Continuous spin := continuous_of_discreteTopology
    have hcont : Continuous obs :=
      (hs.comp (continuous_apply a)).mul (hs.comp (continuous_apply b))
    have hbdd : ∀ σ : Site → Bool, |obs σ| ≤ 1 := fun σ => by
      dsimp [obs]; cases σ a <;> cases σ b <;> norm_num [spin]
    have ht := tendsto_integral_of_bounded hcrit.critical_state_exists hcont hbdd
    have hseq_eq : (fun n : ℕ => ∫ τ, obs τ ∂(boxLaw criticalCoupling (cube n) 0 : Measure (Site → Bool))) =
        (fun n : ℕ => boxExpect criticalCoupling (cube n) 0 obs) :=
      funext fun n => integral_boxLaw_eq_boxExpect criticalCoupling (cube n) 0 obs hcont hbdd
    rw [hseq_eq] at ht
    have hprod : (fun σ : Site → Bool => ∏ i : Fin 2, spin (σ (![a, b] i))) = obs := by
      funext σ; simp [obs, Fin.prod_univ_two]
    have hlim : criticalPair a b =
        limUnder atTop (fun n : ℕ => boxExpect criticalCoupling (cube n) 0 obs) := by
      unfold criticalPair criticalCorr stateCorr
      simp_rw [hprod]
    rwa [hlim, ht.limUnder_eq]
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

private lemma deleteVertices_isSubgraph {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (D : Finset V) : (F.deleteVertices D).IsSubgraph F := by
  intro u w
  dsimp [FiniteGraph.deleteVertices]
  split_ifs
  · exact F.nonneg u w
  · exact le_rfl

private lemma pairDeleted_le_deleteVertices_pair {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (D : Finset V) (u w : V) :
    F.pairDeleted D u w ≤ (F.deleteVertices D).pair u w := by
  unfold FiniteGraph.pairDeleted
  split_ifs
  · exact (pairDeleted_bounds (F.deleteVertices D) ∅ u w).1.trans
      (pairDeleted_bounds (F.deleteVertices D) ∅ u w).2.1
  · exact le_rfl

private lemma pairDeleted_eq_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (D : Finset V) {u w : V} (hpos : 0 < F.pairDeleted D u w) :
    u ∉ D ∧ w ∉ D ∧ F.pairDeleted D u w = (F.deleteVertices D).pair u w := by
  unfold FiniteGraph.pairDeleted at hpos ⊢
  by_cases hmem : u ∈ D ∨ w ∈ D
  · simp [hmem] at hpos
  · have hu : u ∉ D := fun h => hmem (Or.inl h)
    have hw : w ∉ D := fun h => hmem (Or.inr h)
    exact ⟨hu, hw, by simp [hmem]⟩

private lemma finiteGraph_pair_comm {V : Type*} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (u w : V) : J.pair u w = J.pair w u := by
  unfold FiniteGraph.pair FiniteGraph.expect
  congr 1; funext σ; ring

private lemma cov_sub_const_mul_left {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (Y B Z : (V → Bool) → ℝ) (b : ℝ) :
    F.cov (fun σ => Y σ - b * B σ) Z = F.cov Y Z - b * F.cov B Z := by
  let Zp := partitionFn F.J (fun _ => 0)
  have hZp : 0 < Zp := partitionFn_pos F.J (fun _ => 0)
  unfold FiniteGraph.cov gibbsCov gibbsMean
  change (∑ σ : V → Bool, weight F.J 0 σ * ((Y σ - b * B σ) * Z σ)) / Zp -
      ((∑ σ : V → Bool, weight F.J 0 σ * (Y σ - b * B σ)) / Zp) *
        ((∑ σ : V → Bool, weight F.J 0 σ * Z σ) / Zp) =
    ((∑ σ : V → Bool, weight F.J 0 σ * (Y σ * Z σ)) / Zp -
      ((∑ σ : V → Bool, weight F.J 0 σ * Y σ) / Zp) *
        ((∑ σ : V → Bool, weight F.J 0 σ * Z σ) / Zp)) -
    b * ((∑ σ : V → Bool, weight F.J 0 σ * (B σ * Z σ)) / Zp -
      ((∑ σ : V → Bool, weight F.J 0 σ * B σ) / Zp) *
        ((∑ σ : V → Bool, weight F.J 0 σ * Z σ) / Zp))
  have h1 : (∑ σ : V → Bool, weight F.J 0 σ * ((Y σ - b * B σ) * Z σ)) =
      (∑ σ : V → Bool, weight F.J 0 σ * (Y σ * Z σ)) -
        b * (∑ σ : V → Bool, weight F.J 0 σ * (B σ * Z σ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ => by ring
  have h2 : (∑ σ : V → Bool, weight F.J 0 σ * (Y σ - b * B σ)) =
      (∑ σ : V → Bool, weight F.J 0 σ * Y σ) -
        b * (∑ σ : V → Bool, weight F.J 0 σ * B σ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ => by ring
  rw [h1, h2]
  field_simp [hZp.ne']
  ring

private lemma bandSet_nonempty_and_dist (z : Site) {m : ℕ} (hm1 : 1 ≤ m) :
    (bandSet z m).Nonempty ∧
    (∀ y ∈ bandSet z m, 2 * m ≤ supDist y z ∧ supDist y z ≤ 6 * m) := by
  refine ⟨⟨z + Pi.single 0 ((3 * m : ℕ) : ℤ), Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩, ?_⟩
  · simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    by_cases hi : i = 0
    · subst hi; simp only [Pi.add_apply, Pi.single_eq_same]; omega
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]; omega
  · simp only [openCube, Fintype.mem_piFinset, Finset.mem_Ioo]
    intro hall
    have h0 := hall 0
    simp only [Pi.add_apply, Pi.single_eq_same] at h0
    omega
  · intro y hy
    obtain ⟨hy6, hy_not2⟩ := Finset.mem_sdiff.mp hy
    refine ⟨?_, (mem_closedCube_iff_supDist z y (6 * m)).mp hy6⟩
    by_contra hlt
    apply hy_not2
    simp only [openCube, Fintype.mem_piFinset, Finset.mem_Ioo]
    intro i
    have hi : ((y - z) i).natAbs < 2 * m :=
      lt_of_le_of_lt
        (Finset.le_sup (f := fun k : Fin 3 => ((y - z) k).natAbs) (Finset.mem_univ i))
        (Nat.lt_of_not_le hlt)
    have habs : |y i - z i| < ((2 * m : ℕ) : ℤ) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast hi
    have hlt_abs := abs_lt.mp habs
    omega

/-- Reusable row-`a_m` upper bound and band-variation wrapper for any near mark `qx ∈ closedCube z m`
(`ι qx = some x`) and far mark `a` outside `closedCube z (8 * m - 1)` on `J' = F.deleteVertices D`. -/
private lemma band_row_variation_of_cut
    {pMinus pPlus c_A C_A P' C_band ν₀ C_var : ℝ}
    (hpM1 : 1 < pMinus) (hpP_nn : 0 ≤ pPlus)
    (hc_A : 0 < c_A) (hC_A : 0 < C_A) (hP'1 : 1 ≤ P') (hC_band : 1 ≤ C_band)
    (hA_pos : ∀ k : ℕ, 0 < criticalA k)
    (hA_ratio : ∀ r r' : ℕ, 1 ≤ r → r ≤ r' →
      c_A * ((r' : ℝ) / (r : ℝ)) ^ pMinus ≤ criticalA r / criticalA r' ∧
      criticalA r / criticalA r' ≤ C_A * ((r' : ℝ) / (r : ℝ)) ^ pPlus)
    {C_J1 C₃ P₁ : ℝ} (hC_J1 : 1 ≤ C_J1)
    (hVar : ∀ (H K A_r A_m N₁ a_m b_m : ℝ),
      2 ≤ H → 1 ≤ K → 0 < A_r → 0 < A_m → 0 < N₁ → 0 < a_m → 0 < b_m →
      A_r ≤ max 1 c_A⁻¹ * A_m →
      a_m ≤ max 1 (C_J1 * c_A⁻¹ * C_A * (2 : ℝ) ^ pPlus) * H ^ pPlus * A_r →
      b_m ≤ C₃ * N₁ →
      H ^ (-P₁) * N₁ ≤ C_band * K ^ P' * a_m * b_m / A_m →
      |Real.log (a_m / A_r)| + |Real.log (b_m / N₁)| ≤ C_var * (1 + Real.log H + Real.log K))
    {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (ι : Site → Option V) (vxOf : Site → V)
    (z : Site) (C₂ r m : ℕ) (H N_unit : ℝ) (D : Finset V) (qx : Site) (x a : V)
    (hH2 : 2 ≤ H) (hm1 : 1 ≤ m) (h200m : 200 * m ≤ r) (h60 : 60 ≤ C₂)
    (hrm_H : (r : ℝ) / (m : ℝ) ≤ 2 * H)
    (hι_vx : ∀ q ∈ closedCube z (C₂ * r), ι q = some (vxOf q))
    (hJ1_A : ∀ q₁ ∈ closedCube z (20 * r), ∀ q₂ ∈ closedCube z (20 * r), q₁ ≠ q₂ →
      ∀ v₁ v₂, ι q₁ = some v₁ → ι q₂ = some v₂ →
        F.pair v₁ v₂ ≤ C_J1 * criticalA (supDist q₁ q₂))
    (hBandCut_m :
      let J' := F.deleteVertices D
      let K := bandLoss F J' ι z m ν₀
      let Vm := embeddedUniform ι (bandSet z m)
      J'.pair x a ≤ C_band * K ^ P' *
        J'.pairMeasure (fun q => if q = x then 1 else 0) Vm *
        J'.pairMeasure (fun q => if q = a then 1 else 0) Vm / criticalA m)
    (hqx_m : qx ∈ closedCube z m) (hιx : ι qx = some x)
    (hN_pos : 0 < N_unit)
    (hpair_lb : H ^ (-P₁) * N_unit ≤ (F.deleteVertices D).pair x a)
    (hbm_ub : (F.deleteVertices D).pairMeasure (fun q => if q = a then 1 else 0)
        (embeddedUniform ι (bandSet z m)) ≤ C₃ * N_unit) :
    let J' := F.deleteVertices D
    let Vm := embeddedUniform ι (bandSet z m)
    let a_m := J'.pairMeasure (fun q => if q = x then 1 else 0) Vm
    let b_m := J'.pairMeasure (fun q => if q = a then 1 else 0) Vm
    0 < a_m ∧ 0 < b_m ∧
    |Real.log (a_m / criticalA r)| + |Real.log (b_m / N_unit)| ≤
      C_var * (1 + Real.log H + Real.log (bandLoss F J' ι z m ν₀)) := by
  intro J' Vm a_m b_m
  have hH_pos : 0 < H := by linarith
  have hJF : J'.IsSubgraph F := deleteVertices_isSubgraph F D
  have hAr_pos : 0 < criticalA r := hA_pos r
  have hAm_pos : 0 < criticalA m := hA_pos m
  have hK1 : 1 ≤ bandLoss F J' ι z m ν₀ := bandLoss_ge_one F J' hJF ι z m ν₀ hAm_pos
  have hm_le_r : m ≤ r := by omega
  have hAr_Am : criticalA r ≤ max 1 c_A⁻¹ * criticalA m := by
    have h1 := (hA_ratio m r hm1 hm_le_r).1
    have hge1 : (1 : ℝ) ≤ (r : ℝ) / (m : ℝ) :=
      (one_le_div (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr hm_le_r)
    have hc_le : c_A ≤ criticalA m / criticalA r :=
      (le_mul_of_one_le_right hc_A.le (Real.one_le_rpow hge1 (by linarith))).trans h1
    have h2 := (le_div_iff₀ hAr_pos).mp hc_le
    have hm' := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc_A.le)
    rw [← mul_assoc, inv_mul_cancel₀ hc_A.ne', one_mul] at hm'
    exact hm'.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) hAm_pos.le)
  -- Upper bound on `a_m`
  have h60r : 60 * r ≤ C₂ * r := Nat.mul_le_mul_right r h60
  obtain ⟨hband_ne, hband_dist⟩ := bandSet_nonempty_and_dist z hm1
  have hband_C2r : bandSet z m ⊆ closedCube z (C₂ * r) := fun y hy =>
    (mem_closedCube_iff_supDist z y (C₂ * r)).mpr (by have := (hband_dist y hy).2; omega)
  have ham_eq : a_m = ∑ y ∈ bandSet z m, uniformWeight (bandSet z m) y * J'.pair x (vxOf y) :=
    (embeddedWeight_identities ι (bandSet z m) vxOf (fun y hy => hι_vx y (hband_C2r hy))).2.1
      J' x (uniformWeight (bandSet z m))
  have hAm_Ar : criticalA m ≤ (C_A * (2 : ℝ) ^ pPlus) * H ^ pPlus * criticalA r := by
    have hrat := (div_le_iff₀ hAr_pos).mp (hA_ratio m r hm1 hm_le_r).2
    have hquot_nn : 0 ≤ (r : ℝ) / (m : ℝ) := by positivity
    calc criticalA m ≤ C_A * ((r : ℝ) / (m : ℝ)) ^ pPlus * criticalA r := hrat
      _ ≤ C_A * (2 * H) ^ pPlus * criticalA r :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hquot_nn hrm_H hpP_nn) hC_A.le)
            hAr_pos.le
      _ = (C_A * (2 : ℝ) ^ pPlus) * H ^ pPlus * criticalA r := by
          rw [Real.mul_rpow zero_le_two hH_pos.le]; ring
  have ham_ub : a_m ≤ max 1 (C_J1 * c_A⁻¹ * C_A * (2 : ℝ) ^ pPlus) * H ^ pPlus * criticalA r := by
    rw [ham_eq]
    have hUW_sum : ∑ y ∈ bandSet z m, uniformWeight (bandSet z m) y = 1 := by
      unfold uniformWeight
      simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hband_ne.card_pos.ne')
    have hpt : ∀ y ∈ bandSet z m,
        J'.pair x (vxOf y) ≤
          max 1 (C_J1 * c_A⁻¹ * C_A * (2 : ℝ) ^ pPlus) * H ^ pPlus * criticalA r := by
      intro y hy
      obtain ⟨hy_lo, hy_hi⟩ := hband_dist y hy
      have hqx_d := (mem_closedCube_iff_supDist z qx m).mp hqx_m
      have htri := supDist_triangle y qx z
      rw [supDist_comm y qx] at htri
      have hm_le_d : m ≤ supDist qx y := by omega
      have hqxy_ne : qx ≠ y := by
        intro hEq; subst hEq
        have : supDist qx qx = 0 := by unfold supDist supNorm; simp
        omega
      have hqx_20 : qx ∈ closedCube z (20 * r) :=
        (mem_closedCube_iff_supDist z qx (20 * r)).mpr (by omega)
      have hy_20 : y ∈ closedCube z (20 * r) :=
        (mem_closedCube_iff_supDist z y (20 * r)).mpr (by omega)
      have hJF_pair : J'.pair x (vxOf y) ≤ F.pair x (vxOf y) := by
        unfold FiniteGraph.pair FiniteGraph.expect
        have hsp : (spinProd (Pi.single x 1 + Pi.single (vxOf y) 1) : (V → Bool) → ℝ) =
            (fun σ => spin (σ x) * spin (σ (vxOf y))) := by
          funext σ; rw [spinProd_add, spinProd_single, spinProd_single]
        rw [← hsp]
        exact gibbsMean_spinProd_mono J'.J F.J J'.nonneg hJF
          (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl) _
      have h1 := hJF_pair.trans (hJ1_A qx hqx_20 y hy_20 hqxy_ne x (vxOf y) hιx (hι_vx y (hband_C2r hy)))
      have hAd_Am : criticalA (supDist qx y) ≤ c_A⁻¹ * criticalA m := by
        have hr1 := (hA_ratio m (supDist qx y) hm1 hm_le_d).1
        have hge1 : (1 : ℝ) ≤ (supDist qx y : ℝ) / (m : ℝ) :=
          (one_le_div (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr hm_le_d)
        have hc_le : c_A ≤ criticalA m / criticalA (supDist qx y) :=
          (le_mul_of_one_le_right hc_A.le (Real.one_le_rpow hge1 (by linarith))).trans hr1
        have h2 := (le_div_iff₀ (hA_pos (supDist qx y))).mp hc_le
        have hm' := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc_A.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hc_A.ne', one_mul] at hm'
      calc J'.pair x (vxOf y)
          ≤ C_J1 * (c_A⁻¹ * ((C_A * (2 : ℝ) ^ pPlus) * H ^ pPlus * criticalA r)) :=
            h1.trans (mul_le_mul_of_nonneg_left
              (hAd_Am.trans (mul_le_mul_of_nonneg_left hAm_Ar (inv_nonneg.mpr hc_A.le)))
              (zero_le_one.trans hC_J1))
        _ = (C_J1 * c_A⁻¹ * C_A * (2 : ℝ) ^ pPlus) * H ^ pPlus * criticalA r := by ring
        _ ≤ max 1 (C_J1 * c_A⁻¹ * C_A * (2 : ℝ) ^ pPlus) * H ^ pPlus * criticalA r :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.rpow_nonneg hH_pos.le _))
              hAr_pos.le
    calc ∑ y ∈ bandSet z m, uniformWeight (bandSet z m) y * J'.pair x (vxOf y)
        ≤ ∑ y ∈ bandSet z m, uniformWeight (bandSet z m) y *
            (max 1 (C_J1 * c_A⁻¹ * C_A * (2 : ℝ) ^ pPlus) * H ^ pPlus * criticalA r) :=
          Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hpt y hy)
            (by unfold uniformWeight; split_ifs <;> positivity)
      _ = (∑ y ∈ bandSet z m, uniformWeight (bandSet z m) y) *
            (max 1 (C_J1 * c_A⁻¹ * C_A * (2 : ℝ) ^ pPlus) * H ^ pPlus * criticalA r) :=
          (Finset.sum_mul _ _ _).symm
      _ = max 1 (C_J1 * c_A⁻¹ * C_A * (2 : ℝ) ^ pPlus) * H ^ pPlus * criticalA r := by
          rw [hUW_sum, one_mul]
  -- Positivity `0 < a_m` and `0 < b_m` from `0 < H ^ (-P₁) * N_unit ≤ C_band * K ^ P' * a_m * b_m / A_m`
  have ham_nn : 0 ≤ a_m :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ =>
      mul_nonneg (mul_nonneg (by dsimp only; split_ifs <;> positivity) (embeddedUniform_nonneg _ _ w))
        ((pairDeleted_bounds J' ∅ u w).1.trans (pairDeleted_bounds J' ∅ u w).2.1)
  have hbm_nn : 0 ≤ b_m :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ =>
      mul_nonneg (mul_nonneg (by dsimp only; split_ifs <;> positivity) (embeddedUniform_nonneg _ _ w))
        ((pairDeleted_bounds J' ∅ u w).1.trans (pairDeleted_bounds J' ∅ u w).2.1)
  have hcut_lb : H ^ (-P₁) * N_unit ≤
      C_band * (bandLoss F J' ι z m ν₀) ^ P' * a_m * b_m / criticalA m :=
    hpair_lb.trans hBandCut_m
  have hprod_pos : 0 < C_band * (bandLoss F J' ι z m ν₀) ^ P' * a_m * b_m / criticalA m :=
    lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hH_pos _) hN_pos) hcut_lb
  have ham_pos : 0 < a_m := by
    rcases eq_or_lt_of_le ham_nn with h0 | hgt
    · rw [← h0, mul_zero, zero_mul, zero_div] at hprod_pos
      exact absurd hprod_pos (lt_irrefl 0)
    · exact hgt
  have hbm_pos : 0 < b_m := by
    rcases eq_or_lt_of_le hbm_nn with h0 | hgt
    · rw [← h0, mul_zero, zero_div] at hprod_pos
      exact absurd hprod_pos (lt_irrefl 0)
    · exact hgt
  exact ⟨ham_pos, hbm_pos,
    hVar H (bandLoss F J' ι z m ν₀) (criticalA r) (criticalA m) N_unit a_m b_m
      hH2 hK1 hAr_pos hAm_pos hN_pos ham_pos hbm_pos hAr_Am ham_ub hbm_ub hcut_lb⟩

/-- **Verbatim statement of version 3 Theorem A.1 (`join:main`, TeX lines 501–515)**
(definitionally identical to `AppA2_OrderPropA14.ThmA1JoinOne δ`). -/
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

/-- **Verbatim statement of version 3 Theorem A.2 (`join:two`, TeX lines 526–535)**
(definitionally identical to `AppA2_OrderPropA14.ThmA2JoinTwo δ`). -/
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

set_option maxHeartbeats 4000000 in
/-- Shared Step 1(a)-(b) proof for the inner family `I` (`Good_I` mass `≥ (3/4) * I` and row
log-variation across `I_bands`) used identically in both Theorem A.1 and Theorem A.2. -/
private lemma inner_family_good_I
    {Δ E : ℝ} (hcrit : CriticalTheoryInputs Δ E)
    {pMinus pPlus c_A C_A c_d P' C_band ν₀ C_tail C_J1 C_ope c_b c_I C_X : ℝ}
    (hpM1 : 1 < pMinus) (_hpP1 : 2 * Δ < pPlus) (hpP2 : pPlus < 3 / 2)
    (hc_A : 0 < c_A) (hC_A : 0 < C_A) (hc_d : 0 < c_d)
    (hP'1 : 1 ≤ P') (hC_band : 1 ≤ C_band) (hC_tail : 1 ≤ C_tail) (hC_J1 : 1 ≤ C_J1)
    (hC_ope : 0 < C_ope) (hc_b : 0 < c_b) (hc_I : 0 < c_I) (hC_X : 0 < C_X)
    (hA_ratio : ∀ r r' : ℕ, 1 ≤ r → r ≤ r' →
      c_A * ((r' : ℝ) / (r : ℝ)) ^ pMinus ≤ criticalA r / criticalA r' ∧
      criticalA r / criticalA r' ≤ C_A * ((r' : ℝ) / (r : ℝ)) ^ pPlus)
    (hd_ratio : ∀ u r : ℝ, 1 ≤ u → u ≤ r →
      c_d * (r / u) ^ (-E - 1) ≤ bondNorm r / bondNorm u)
    {D_star P₁_I L_I L_tot C_L C_var_I C_var : ℝ}
    (hL_I_le : L_I ≤ L_tot) (hC_var_I_le : C_var_I ≤ C_var)
    (hVar_I : ∀ (H K A_r A_m N₁ a_m b_m : ℝ),
      2 ≤ H → 1 ≤ K → 0 < A_r → 0 < A_m → 0 < N₁ → 0 < a_m → 0 < b_m →
      A_r ≤ max 1 c_A⁻¹ * A_m →
      a_m ≤ max 1 (C_J1 * c_A⁻¹ * C_A * (2 : ℝ) ^ pPlus) * H ^ pPlus * A_r →
      b_m ≤ max 1 (max (C_J1 * C_A * (11 : ℝ) ^ pPlus) (C_J1 * c_A⁻¹)) * N₁ →
      H ^ (-P₁_I) * N₁ ≤ C_band * K ^ P' * a_m * b_m / A_m →
      |Real.log (a_m / A_r)| + |Real.log (b_m / N₁)| ≤
        C_var_I * (1 + Real.log H + Real.log K))
    {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (rc : RandomCurrentModel F) (ι : Site → Option V) (vxOf : Site → V)
    (z : Site) (C₂ s r : ℕ) (H b : ℝ) (I_bands : Finset ℕ)
    (S_π₁ S_π₂ S_ν₁ S_ν₂ : Finset Site) (π₁ π₂ ν₁ ν₂ : Site → ℝ)
    (h60 : 60 ≤ C₂) (hs1 : 1 ≤ s) (hr20 : 20 ≤ r) (hH2 : 2 ≤ H)
    (hrs_ub : (r : ℝ) / (s : ℝ) ≤ 2 * H ^ D_star)
    (hι_vx : ∀ q ∈ closedCube z (C₂ * r), ι q = some (vxOf q))
    (hemb_inj : ∀ q₁ ∈ closedCube z (C₂ * r), ∀ q₂ ∈ closedCube z (C₂ * r),
      ι q₁ = ι q₂ → q₁ = q₂)
    (hI_bounds : ∀ m ∈ I_bands, 1 ≤ m ∧ 200 * m ≤ r)
    (hI_near : ∀ m ∈ I_bands, s + 1 ≤ m ∧ (r : ℝ) / (m : ℝ) ≤ 2 * H)
    (hSπ₁_s : S_π₁ ⊆ closedCube z (s + 1)) (hSπ₂_s : S_π₂ ⊆ closedCube z (s + 1))
    (hweights_nn : ∀ x, 0 ≤ π₁ x ∧ 0 ≤ π₂ x ∧ 0 ≤ ν₁ x ∧ 0 ≤ ν₂ x)
    (hπ₁_sum : ∑ x ∈ S_π₁, π₁ x = 1) (hπ₂_sum : ∑ x ∈ S_π₂, π₂ x = 1)
    (hν₁_sum : ∑ x ∈ S_ν₁, ν₁ x = 1) (hν₂_sum : ∑ x ∈ S_ν₂, ν₂ x = 1)
    (hπ₂_dens : ∀ x, π₂ x ≤ C_ope / (s : ℝ) ^ 3)
    (hν₂_dens : ∀ x, ν₂ x ≤ C_X / (r : ℝ) ^ 3)
    (hSν₁_range : ∀ x ∈ S_ν₁, x ∈ closedCube z (2 * r) ∧ x ∉ closedCube z (r / 4))
    (hSν₂_range : ∀ x ∈ S_ν₂, x ∈ closedCube z (2 * r) ∧ x ∉ closedCube z (r / 4))
    (hb_pos : 0 < b) (hb_lo : c_b * (criticalA s / bondNorm (s : ℝ)) ≤ b)
    (hJ1_A : ∀ q₁ ∈ closedCube z (20 * r), ∀ q₂ ∈ closedCube z (20 * r), q₁ ≠ q₂ →
      ∀ v₁ v₂, ι q₁ = some v₁ → ι q₂ = some v₂ →
        F.pair v₁ v₂ ≤ C_J1 * criticalA (supDist q₁ q₂))
    (hBandCut : ∀ (J : FiniteGraph V) (m : ℕ),
      J.IsSubgraph F → 1 ≤ m → closedCube z (20 * m) ⊆ closedCube z (C₂ * r) →
      let K := bandLoss F J ι z m ν₀
      let Vm := embeddedUniform ι (bandSet z m)
      ∀ (qx : Site) (vx j : V), qx ∈ closedCube z m → ι qx = some vx →
        (∀ y ∈ closedCube z (8 * m - 1), ι y ≠ some j) →
        J.pair vx j ≤ C_band * K ^ P' *
          J.pairMeasure (fun q => if q = vx then 1 else 0) Vm *
          J.pairMeasure (fun q => if q = j then 1 else 0) Vm / criticalA m)
    (hA5_part2 : ∀ (π ν : V → ℝ),
      (∀ v, 0 ≤ π v ∧ 0 ≤ ν v) →
      (∑ D : Finset V,
        if C_L * (I_bands.card : ℝ) < ∑ m ∈ I_bands, bandLoss F (F.deleteVertices D) ι z m ν₀
        then compWeightMeasure rc π ν D else 0) ≤
        C_tail * Real.exp (-(L_tot * (I_bands.card : ℝ))) *
          √(F.pairMeasure π π * F.pairMeasure ν ν))
    (hExc_val :
      let c_I_pow := (c_I / 2) * c_b * c_A * c_d * (2 : ℝ) ^ (-(E + 1))
      let C₃_I := max 1 (max (C_J1 * C_A * (11 : ℝ) ^ pPlus) (C_J1 * c_A⁻¹))
      let C_dens_π := C_ope * (C_A / criticalA 1) + 26 * C_ope * C_J1 * C_A + C_J1 * c_A⁻¹
      let C_dens_ν := C_X * (C_A / criticalA 1) + 26 * C_X * C_J1 * C_A + C_J1 * c_A⁻¹
      let C_I_exc := max C₃_I (C₃_I * C_tail * √(C_dens_π * C_A * (2 : ℝ) ^ pPlus * C_dens_ν))
      let C₁_I := max 1 (D_star * pPlus)
      (C_I_exc / c_I_pow) * H ^ (-P₁_I + C₁_I / 2) +
        (C_I_exc / c_I_pow) * Real.exp (-(L_I * (I_bands.card : ℝ))) * H ^ (C₁_I / 2) ≤
        (1 / 4 : ℝ) * H ^ (-(D_star * (E + 1))))
    (hI_ne : I_bands.Nonempty)
    (hI_lb :
      let π₁_F := embeddedWeight ι S_π₁ π₁
      let π₂_F := embeddedWeight ι S_π₂ π₂
      let ν₁_F := embeddedWeight ι S_ν₁ ν₁
      let ν₂_F := embeddedWeight ι S_ν₂ ν₂
      (c_I / 2) * b * bondNorm (r : ℝ) * criticalA r ≤
        ∑ x : V, ∑ y : V, ∑ u : V, ∑ w : V, π₁_F x * π₂_F y * ν₁_F u * ν₂_F w * rc.M y w x u) :
    let π₁_F := embeddedWeight ι S_π₁ π₁
    let π₂_F := embeddedWeight ι S_π₂ π₂
    let ν₁_F := embeddedWeight ι S_ν₁ ν₁
    let ν₂_F := embeddedWeight ι S_ν₂ ν₂
    let I := ∑ x : V, ∑ y : V, ∑ u : V, ∑ w : V, π₁_F x * π₂_F y * ν₁_F u * ν₂_F w * rc.M y w x u
    ∃ Good_I : V → V → V → V → Finset V → Bool,
      (∀ x y u w D, Good_I x y u w D = true →
        0 < (F.deleteVertices D).pair x u ∧
        ∑ m ∈ I_bands, bandLoss F (F.deleteVertices D) ι z m ν₀ ≤
          C_L * (I_bands.card : ℝ) ∧
        ∀ m ∈ I_bands,
          let J' := F.deleteVertices D
          let Vm := embeddedUniform ι (bandSet z m)
          let a_m := J'.pairMeasure (fun q => if q = x then 1 else 0) Vm
          let b_m := J'.pairMeasure (fun q => if q = u then 1 else 0) Vm
          0 < a_m ∧ 0 < b_m ∧
          |Real.log (a_m / criticalA r)| + |Real.log (b_m / criticalA r)| ≤
            C_var * (1 + Real.log H + Real.log (bandLoss F J' ι z m ν₀))) ∧
      (3 / 4 : ℝ) * I ≤
        ∑ x : V, ∑ y : V, ∑ u : V, ∑ w : V, ∑ D : Finset V,
          if Good_I x y u w D = true then
            π₁_F x * π₂_F y * ν₁_F u * ν₂_F w * rc.compWeight y w D * F.pairDeleted D x u
          else 0 := by
  classical
  intro π₁_F π₂_F ν₁_F ν₂_F I
  have h60r : 60 * r ≤ C₂ * r := Nat.mul_le_mul_right r h60
  have hA1_pos : 0 < criticalA 1 := hcrit.criticalA_pos 1
  have hc_A_inv : 0 < c_A⁻¹ := inv_pos.mpr hc_A
  have hH_pos : 0 < H := by linarith
  have hH1 : 1 ≤ H := by linarith
  have hAr_pos : 0 < criticalA r := hcrit.criticalA_pos r
  have hpP_nn : 0 ≤ pPlus := by linarith [hcrit.delta_gt]
  obtain ⟨m_sample, hm_sample⟩ := hI_ne
  have hs1_le_r200 : s + 1 ≤ r / 200 := by
    have h1 := (hI_near m_sample hm_sample).1
    have h2 := (hI_bounds m_sample hm_sample).2
    omega
  have hs_le_r : s ≤ r := by omega
  let C₃_I : ℝ := max 1 (max (C_J1 * C_A * (11 : ℝ) ^ pPlus) (C_J1 * c_A⁻¹))
  -- Near-far pair bound `F.pair vx vu ≤ C₃_I * criticalA r`
  have hpair_far_near : ∀ (qx qu : Site) (vx vu : V),
      supDist qx z ≤ r / 10 → qu ∈ closedCube z (2 * r) → qu ∉ closedCube z (r / 4) →
      ι qx = some vx → ι qu = some vu →
      F.pair vx vu ≤ C₃_I * criticalA r := by
    intro qx qu vx vu hqx hqu_2r hqu_not hιx hιu
    have hqx_20 : qx ∈ closedCube z (20 * r) :=
      (mem_closedCube_iff_supDist z qx (20 * r)).mpr (by omega)
    have hqu_20 : qu ∈ closedCube z (20 * r) :=
      AppA1Local261GProof.closedCube_mono z (by omega) hqu_2r
    have hqu_gt : r / 4 < supDist qu z := by
      by_contra hle; exact hqu_not ((mem_closedCube_iff_supDist z qu (r / 4)).mpr (by omega))
    have htri := supDist_triangle qu qx z
    rw [supDist_comm qu qx] at htri
    have hdist_lo : r / 10 ≤ supDist qx qu := by omega
    have hxy_ne : qx ≠ qu := by
      intro hEq; subst hEq
      have : supDist qx qx = 0 := by unfold supDist supNorm; simp
      omega
    have h1 := hJ1_A qx hqx_20 qu hqu_20 hxy_ne vx vu hιx hιu
    by_cases hle_r : supDist qx qu ≤ r
    · have hrat := (div_le_iff₀ hAr_pos).mp (hA_ratio (supDist qx qu) r (by omega) hle_r).2
      have hquot : (r : ℝ) / (supDist qx qu : ℝ) ≤ 11 := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
        exact_mod_cast (by omega : r ≤ 11 * supDist qx qu)
      have hle_C3 : C_J1 * C_A * (11 : ℝ) ^ pPlus ≤ C₃_I :=
        (le_max_left _ _).trans (le_max_right 1 _)
      calc F.pair vx vu ≤ C_J1 * criticalA (supDist qx qu) := h1
        _ ≤ C_J1 * (C_A * (11 : ℝ) ^ pPlus * criticalA r) :=
            mul_le_mul_of_nonneg_left
              (hrat.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (by positivity) hquot hpP_nn) hC_A.le) hAr_pos.le))
              (zero_le_one.trans hC_J1)
        _ = (C_J1 * C_A * (11 : ℝ) ^ pPlus) * criticalA r := by ring
        _ ≤ C₃_I * criticalA r := mul_le_mul_of_nonneg_right hle_C3 hAr_pos.le
    · have hr_le_d : r ≤ supDist qx qu := by omega
      have h1' := (hA_ratio r (supDist qx qu) (by omega) hr_le_d).1
      have hge1 : (1 : ℝ) ≤ (supDist qx qu : ℝ) / (r : ℝ) :=
        (one_le_div (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr hr_le_d)
      have hc_le : c_A ≤ criticalA r / criticalA (supDist qx qu) :=
        (le_mul_of_one_le_right hc_A.le (Real.one_le_rpow hge1 (by linarith))).trans h1'
      have h2 := (le_div_iff₀ (hcrit.criticalA_pos (supDist qx qu))).mp hc_le
      have hm := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc_A.le)
      rw [← mul_assoc, inv_mul_cancel₀ hc_A.ne', one_mul] at hm
      have hle_C3 : C_J1 * c_A⁻¹ ≤ C₃_I :=
        (le_max_right _ _).trans (le_max_right 1 _)
      calc F.pair vx vu ≤ C_J1 * criticalA (supDist qx qu) := h1
        _ ≤ C_J1 * (c_A⁻¹ * criticalA r) :=
            mul_le_mul_of_nonneg_left hm (zero_le_one.trans hC_J1)
        _ = (C_J1 * c_A⁻¹) * criticalA r := by ring
        _ ≤ C₃_I * criticalA r := mul_le_mul_of_nonneg_right hle_C3 hAr_pos.le
  have hemb_supp : ∀ (S : Finset Site) (w : Site → ℝ) (v : V),
      embeddedWeight ι S w v ≠ 0 → ∃ q ∈ S, ι q = some v := by
    intro S w v hne
    by_contra hno
    push Not at hno
    apply hne
    unfold embeddedWeight
    exact Finset.sum_eq_zero fun q hq => by simp [hno q hq]
  let HighLoss (D : Finset V) : Prop :=
    C_L * (I_bands.card : ℝ) < ∑ m ∈ I_bands, bandLoss F (F.deleteVertices D) ι z m ν₀
  let Good_I (x y u w : V) (D : Finset V) : Bool :=
    decide (π₁_F x ≠ 0 ∧ ν₁_F u ≠ 0 ∧
      H ^ (-P₁_I) * criticalA r ≤ F.pairDeleted D x u ∧
      ∑ m ∈ I_bands, bandLoss F (F.deleteVertices D) ι z m ν₀ ≤ C_L * (I_bands.card : ℝ))
  refine ⟨Good_I, ?_, ?_⟩
  · -- Part 1: Properties of `Good_I x y u w D = true`
    intro x y u w D hgood
    have hg : π₁_F x ≠ 0 ∧ ν₁_F u ≠ 0 ∧
        H ^ (-P₁_I) * criticalA r ≤ F.pairDeleted D x u ∧
        ∑ m ∈ I_bands, bandLoss F (F.deleteVertices D) ι z m ν₀ ≤ C_L * (I_bands.card : ℝ) := by
      simpa [Good_I] using hgood
    obtain ⟨hπx, hνu, hpair_lb, hloss_le⟩ := hg
    have hpd_pos : 0 < F.pairDeleted D x u :=
      lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hH_pos _) hAr_pos) hpair_lb
    have hpd_eq := (pairDeleted_eq_of_pos F D hpd_pos).2.2
    rw [hpd_eq] at hpd_pos hpair_lb
    refine ⟨hpd_pos, hloss_le, ?_⟩
    intro m hm
    obtain ⟨hm1, h200m⟩ := hI_bounds m hm
    obtain ⟨hs1_m, hrm_H⟩ := hI_near m hm
    obtain ⟨qx, hqxS, hιx⟩ := hemb_supp S_π₁ π₁ x hπx
    have hqx_m : qx ∈ closedCube z m :=
      AppA1Local261GProof.closedCube_mono z hs1_m (hSπ₁_s hqxS)
    obtain ⟨qu, hquS, hιu⟩ := hemb_supp S_ν₁ ν₁ u hνu
    obtain ⟨hqu_2r, hqu_not4⟩ := hSν₁_range qu hquS
    have hu_out8 : ∀ qy ∈ closedCube z (8 * m - 1), ι qy ≠ some u := by
      intro qy hqy hιqy
      have hqy_C2r : qy ∈ closedCube z (C₂ * r) :=
        AppA1Local261GProof.closedCube_mono z (by omega) hqy
      have hqu_C2r : qu ∈ closedCube z (C₂ * r) :=
        AppA1Local261GProof.closedCube_mono z (by omega) hqu_2r
      have hEq : qy = qu := hemb_inj qy hqy_C2r qu hqu_C2r (hιqy.trans hιu.symm)
      subst hEq
      exact hqu_not4 (AppA1Local261GProof.closedCube_mono z (by omega) hqy)
    have h20m_C2r : closedCube z (20 * m) ⊆ closedCube z (C₂ * r) :=
      AppA1Local261GProof.closedCube_mono z (by omega)
    let J' := F.deleteVertices D
    have hJF : J'.IsSubgraph F := deleteVertices_isSubgraph F D
    have hcut_m := hBandCut J' m hJF hm1 h20m_C2r qx x u hqx_m hιx hu_out8
    -- Bound `b_m ≤ C₃_I * criticalA r`
    obtain ⟨hband_ne, hband_dist⟩ := bandSet_nonempty_and_dist z hm1
    have hband_C2r : bandSet z m ⊆ closedCube z (C₂ * r) := fun qy hqy =>
      (mem_closedCube_iff_supDist z qy (C₂ * r)).mpr (by have := (hband_dist qy hqy).2; omega)
    have hbm_eq : J'.pairMeasure (fun q => if q = u then 1 else 0) (embeddedUniform ι (bandSet z m)) =
        ∑ qy ∈ bandSet z m, uniformWeight (bandSet z m) qy * J'.pair u (vxOf qy) :=
      (embeddedWeight_identities ι (bandSet z m) vxOf (fun qy hqy => hι_vx qy (hband_C2r hqy))).2.1
        J' u (uniformWeight (bandSet z m))
    have hbm_ub : J'.pairMeasure (fun q => if q = u then 1 else 0) (embeddedUniform ι (bandSet z m)) ≤
        C₃_I * criticalA r := by
      rw [hbm_eq]
      have hUW_sum : ∑ qy ∈ bandSet z m, uniformWeight (bandSet z m) qy = 1 := by
        unfold uniformWeight
        simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hband_ne.card_pos.ne')
      have hpt : ∀ qy ∈ bandSet z m, J'.pair u (vxOf qy) ≤ C₃_I * criticalA r := by
        intro qy hqy
        have hqy_d : supDist qy z ≤ r / 10 := by have := (hband_dist qy hqy).2; omega
        have hJF_pair : J'.pair (vxOf qy) u ≤ F.pair (vxOf qy) u := by
          unfold FiniteGraph.pair FiniteGraph.expect
          have hsp : (spinProd (Pi.single (vxOf qy) 1 + Pi.single u 1) : (V → Bool) → ℝ) =
              (fun σ => spin (σ (vxOf qy)) * spin (σ u)) := by
            funext σ; rw [spinProd_add, spinProd_single, spinProd_single]
          rw [← hsp]
          exact gibbsMean_spinProd_mono J'.J F.J J'.nonneg hJF
            (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl) _
        rw [finiteGraph_pair_comm J' u (vxOf qy)]
        exact hJF_pair.trans (hpair_far_near qy qu (vxOf qy) u hqy_d hqu_2r hqu_not4
          (hι_vx qy (hband_C2r hqy)) hιu)
      calc ∑ qy ∈ bandSet z m, uniformWeight (bandSet z m) qy * J'.pair u (vxOf qy)
          ≤ ∑ qy ∈ bandSet z m, uniformWeight (bandSet z m) qy * (C₃_I * criticalA r) :=
            Finset.sum_le_sum fun qy hqy => mul_le_mul_of_nonneg_left (hpt qy hqy)
              (by unfold uniformWeight; split_ifs <;> positivity)
        _ = (∑ qy ∈ bandSet z m, uniformWeight (bandSet z m) qy) * (C₃_I * criticalA r) :=
            (Finset.sum_mul _ _ _).symm
        _ = C₃_I * criticalA r := by rw [hUW_sum, one_mul]
    obtain ⟨ham_pos, hbm_pos, hlog_var⟩ :=
      band_row_variation_of_cut hpM1 hpP_nn hc_A hC_A hP'1 hC_band hcrit.criticalA_pos hA_ratio
        hC_J1 hVar_I F ι vxOf z C₂ r m H (criticalA r) D qx x u
        hH2 hm1 h200m h60 hrm_H hι_vx hJ1_A hcut_m hqx_m hιx hAr_pos hpair_lb hbm_ub
    have hK1 : 1 ≤ bandLoss F J' ι z m ν₀ :=
      bandLoss_ge_one F J' hJF ι z m ν₀ (hcrit.criticalA_pos m)
    have hlog_nn : 0 ≤ 1 + Real.log H + Real.log (bandLoss F J' ι z m ν₀) :=
      add_nonneg (add_nonneg zero_le_one (Real.log_nonneg hH1)) (Real.log_nonneg hK1)
    exact ⟨ham_pos, hbm_pos, hlog_var.trans (mul_le_mul_of_nonneg_right hC_var_I_le hlog_nn)⟩
  · -- Part 2: Non-excluded mass `≥ (3 / 4) * I`
    have hSπ₁_C2r : S_π₁ ⊆ closedCube z (C₂ * r) :=
      hSπ₁_s.trans (AppA1Local261GProof.closedCube_mono z (by omega))
    have hSπ₂_C2r : S_π₂ ⊆ closedCube z (C₂ * r) :=
      hSπ₂_s.trans (AppA1Local261GProof.closedCube_mono z (by omega))
    have hSν₁_C2r : S_ν₁ ⊆ closedCube z (C₂ * r) := fun q hq =>
      AppA1Local261GProof.closedCube_mono z (by omega) (hSν₁_range q hq).1
    have hSν₂_C2r : S_ν₂ ⊆ closedCube z (C₂ * r) := fun q hq =>
      AppA1Local261GProof.closedCube_mono z (by omega) (hSν₂_range q hq).1
    have hπ₁F_nn : ∀ v, 0 ≤ π₁_F v := fun v =>
      Finset.sum_nonneg fun q _ => by split_ifs; exact (hweights_nn q).1; exact le_rfl
    have hπ₂F_nn : ∀ v, 0 ≤ π₂_F v := fun v =>
      Finset.sum_nonneg fun q _ => by split_ifs; exact (hweights_nn q).2.1; exact le_rfl
    have hν₁F_nn : ∀ v, 0 ≤ ν₁_F v := fun v =>
      Finset.sum_nonneg fun q _ => by split_ifs; exact (hweights_nn q).2.2.1; exact le_rfl
    have hν₂F_nn : ∀ v, 0 ≤ ν₂_F v := fun v =>
      Finset.sum_nonneg fun q _ => by split_ifs; exact (hweights_nn q).2.2.2; exact le_rfl
    have hπ₁F_sum1 : ∑ x : V, π₁_F x = 1 := by
      rw [(embeddedWeight_identities ι S_π₁ vxOf (fun q hq => hι_vx q (hSπ₁_C2r hq))).1 π₁]
      exact hπ₁_sum
    have hν₁F_sum1 : ∑ u : V, ν₁_F u = 1 := by
      rw [(embeddedWeight_identities ι S_ν₁ vxOf (fun q hq => hι_vx q (hSν₁_C2r hq))).1 ν₁]
      exact hν₁_sum
    -- Decompose `I = Kept + Bad`
    let term (x y u w : V) (D : Finset V) : ℝ :=
      π₁_F x * π₂_F y * ν₁_F u * ν₂_F w * rc.compWeight y w D * F.pairDeleted D x u
    have hI_split :
        I = (∑ x : V, ∑ y : V, ∑ u : V, ∑ w : V, ∑ D : Finset V,
              if Good_I x y u w D = true then term x y u w D else 0) +
            (∑ x : V, ∑ y : V, ∑ u : V, ∑ w : V, ∑ D : Finset V,
              if Good_I x y u w D = false then term x y u w D else 0) := by
      dsimp [I, RandomCurrentModel.M, term]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun D _ => ?_
      cases Good_I x y u w D <;> simp [mul_assoc]
    -- Pointwise bound on `if Good_I = false then term else 0`
    have hbad_pt : ∀ x y u w D,
        (if Good_I x y u w D = false then term x y u w D else 0) ≤
        π₁_F x * π₂_F y * ν₁_F u * ν₂_F w * rc.compWeight y w D * (H ^ (-P₁_I) * criticalA r) +
        (if HighLoss D then
          π₁_F x * π₂_F y * ν₁_F u * ν₂_F w * rc.compWeight y w D * (C₃_I * criticalA r)
        else 0) := by
      intro x y u w D
      have hw_nn : 0 ≤ π₁_F x * π₂_F y * ν₁_F u * ν₂_F w * rc.compWeight y w D :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hπ₁F_nn x) (hπ₂F_nn y)) (hν₁F_nn u))
          (hν₂F_nn w)) (rc.compWeight_nonneg y w D)
      have hrhs1_nn : 0 ≤ π₁_F x * π₂_F y * ν₁_F u * ν₂_F w * rc.compWeight y w D *
          (H ^ (-P₁_I) * criticalA r) :=
        mul_nonneg hw_nn (mul_nonneg (Real.rpow_nonneg hH_pos.le _) hAr_pos.le)
      have hrhs2_nn : 0 ≤ if HighLoss D then
          π₁_F x * π₂_F y * ν₁_F u * ν₂_F w * rc.compWeight y w D * (C₃_I * criticalA r) else 0 := by
        split_ifs
        · exact mul_nonneg hw_nn (mul_nonneg (zero_le_one.trans (le_max_left 1 _)) hAr_pos.le)
        · exact le_rfl
      cases hg : Good_I x y u w D with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hπ0 : π₁_F x = 0
        · have h0_t : term x y u w D = 0 := by dsimp [term]; simp [hπ0]
          rw [h0_t]; linarith
        · by_cases hν0 : ν₁_F u = 0
          · have h0_t : term x y u w D = 0 := by dsimp [term]; simp [hν0]
            rw [h0_t]; linarith
          · have hnot : ¬ (H ^ (-P₁_I) * criticalA r ≤ F.pairDeleted D x u ∧
                ∑ m ∈ I_bands, bandLoss F (F.deleteVertices D) ι z m ν₀ ≤
                  C_L * (I_bands.card : ℝ)) := by
              intro hboth
              have ht : Good_I x y u w D = true := by
                simp [Good_I, hπ0, hν0, hboth.1, hboth.2]
              exact Bool.false_ne_true (hg.symm.trans ht)
            by_cases hlt_p : F.pairDeleted D x u < H ^ (-P₁_I) * criticalA r
            · have h1 : term x y u w D ≤
                  π₁_F x * π₂_F y * ν₁_F u * ν₂_F w * rc.compWeight y w D *
                    (H ^ (-P₁_I) * criticalA r) :=
                mul_le_mul_of_nonneg_left hlt_p.le hw_nn
              linarith
            · have hHL : HighLoss D := by
                dsimp [HighLoss]
                by_contra hle_L
                exact hnot ⟨not_lt.mp hlt_p, not_lt.mp hle_L⟩
              simp only [hHL, ↓reduceIte]
              obtain ⟨qx, hqxS, hιx⟩ := hemb_supp S_π₁ π₁ x hπ0
              obtain ⟨qu, hquS, hιu⟩ := hemb_supp S_ν₁ ν₁ u hν0
              have hqx_d : supDist qx z ≤ r / 10 := by
                have := (mem_closedCube_iff_supDist z qx (s + 1)).mp (hSπ₁_s hqxS)
                omega
              obtain ⟨hqu_2r, hqu_not4⟩ := hSν₁_range qu hquS
              have hpd_ub : F.pairDeleted D x u ≤ C₃_I * criticalA r :=
                (pairDeleted_bounds F D x u).2.1.trans
                  (hpair_far_near qx qu x u hqx_d hqu_2r hqu_not4 hιx hιu)
              have h2 : term x y u w D ≤
                  π₁_F x * π₂_F y * ν₁_F u * ν₂_F w * rc.compWeight y w D *
                    (C₃_I * criticalA r) :=
                mul_le_mul_of_nonneg_left hpd_ub hw_nn
              linarith
      | true =>
        simp only [Bool.true_eq_false, ↓reduceIte]; linarith
    -- Bound `F.pairMeasure π₂_F ν₂_F ≤ C₃_I * criticalA r`
    have hpm_π₂_ν₂ : F.pairMeasure π₂_F ν₂_F ≤ C₃_I * criticalA r := by
      dsimp [FiniteGraph.pairMeasure, π₂_F, ν₂_F, embeddedWeight]
      have h1 : ∀ y : V,
          (∑ w : V, (∑ qy ∈ S_π₂, if ι qy = some y then π₂ qy else 0) *
            (∑ qw ∈ S_ν₂, if ι qw = some w then ν₂ qw else 0) * F.pair y w) =
          ∑ qy ∈ S_π₂, ∑ qw ∈ S_ν₂,
            (if ι qy = some y then π₂ qy else 0) * (ν₂ qw * F.pair y (vxOf qw)) := by
        intro y
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun qy _ => ?_
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun qw hqw => ?_
        rw [Finset.sum_eq_single (vxOf qw)
          (fun w _ hw => by
            have hne : ι qw ≠ some w :=
              fun hEq => hw (Option.some.inj (hEq.symm.trans (hι_vx qw (hSν₂_C2r hqw))))
            simp only [hne, ↓reduceIte, mul_zero, zero_mul])
          (fun h0 => absurd (Finset.mem_univ _) h0)]
        simp only [hι_vx qw (hSν₂_C2r hqw), ↓reduceIte, mul_assoc]
      simp_rw [h1]
      rw [Finset.sum_comm]
      have h2 :
          (∑ qy ∈ S_π₂, ∑ y : V, ∑ qw ∈ S_ν₂,
            (if ι qy = some y then π₂ qy else 0) * (ν₂ qw * F.pair y (vxOf qw))) =
          ∑ qy ∈ S_π₂, ∑ qw ∈ S_ν₂, π₂ qy * ν₂ qw * F.pair (vxOf qy) (vxOf qw) := by
        refine Finset.sum_congr rfl fun qy hqy => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun qw _ => ?_
        rw [Finset.sum_eq_single (vxOf qy)
          (fun y _ hy => by
            have hne : ι qy ≠ some y :=
              fun hEq => hy (Option.some.inj (hEq.symm.trans (hι_vx qy (hSπ₂_C2r hqy))))
            simp only [hne, ↓reduceIte, zero_mul])
          (fun h0 => absurd (Finset.mem_univ _) h0)]
        simp only [hι_vx qy (hSπ₂_C2r hqy), ↓reduceIte, mul_assoc]
      rw [h2]
      calc ∑ qy ∈ S_π₂, ∑ qw ∈ S_ν₂, π₂ qy * ν₂ qw * F.pair (vxOf qy) (vxOf qw)
          ≤ ∑ qy ∈ S_π₂, ∑ qw ∈ S_ν₂, π₂ qy * ν₂ qw * (C₃_I * criticalA r) := by
            refine Finset.sum_le_sum fun qy hqy => Finset.sum_le_sum fun qw hqw => ?_
            have hqy_d : supDist qy z ≤ r / 10 := by
              have := (mem_closedCube_iff_supDist z qy (s + 1)).mp (hSπ₂_s hqy)
              omega
            obtain ⟨hqw_2r, hqw_not4⟩ := hSν₂_range qw hqw
            exact mul_le_mul_of_nonneg_left
              (hpair_far_near qy qw (vxOf qy) (vxOf qw) hqy_d hqw_2r hqw_not4
                (hι_vx qy (hSπ₂_C2r hqy)) (hι_vx qw (hSν₂_C2r hqw)))
              (mul_nonneg (hweights_nn qy).2.1 (hweights_nn qw).2.2.2)
        _ = (∑ qy ∈ S_π₂, π₂ qy) * (∑ qw ∈ S_ν₂, ν₂ qw) * (C₃_I * criticalA r) := by
            trans (∑ qy ∈ S_π₂, π₂ qy * ((∑ qw ∈ S_ν₂, ν₂ qw) * (C₃_I * criticalA r)))
            · refine Finset.sum_congr rfl fun qy _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun qw _ => by ring
            · rw [← Finset.sum_mul, mul_assoc]
        _ = C₃_I * criticalA r := by rw [hπ₂_sum, hν₂_sum, one_mul, one_mul]
    -- Sum of first bad piece
    let C₁_I : ℝ := max 1 (D_star * pPlus)
    let C_dens_π : ℝ := C_ope * (C_A / criticalA 1) + 26 * C_ope * C_J1 * C_A + C_J1 * c_A⁻¹
    let C_dens_ν : ℝ := C_X * (C_A / criticalA 1) + 26 * C_X * C_J1 * C_A + C_J1 * c_A⁻¹
    let C_I_exc : ℝ :=
      max C₃_I (C₃_I * C_tail * √(C_dens_π * C_A * (2 : ℝ) ^ pPlus * C_dens_ν))
    have hsum_bad1 :
        (∑ x : V, ∑ y : V, ∑ u : V, ∑ w : V, ∑ D : Finset V,
          π₁_F x * π₂_F y * ν₁_F u * ν₂_F w * rc.compWeight y w D * (H ^ (-P₁_I) * criticalA r)) ≤
        C_I_exc * H ^ (-P₁_I + C₁_I / 2) * criticalA r ^ 2 := by
      have hfactor :
          (∑ x : V, ∑ y : V, ∑ u : V, ∑ w : V, ∑ D : Finset V,
            π₁_F x * π₂_F y * ν₁_F u * ν₂_F w * rc.compWeight y w D * (H ^ (-P₁_I) * criticalA r)) =
          (H ^ (-P₁_I) * criticalA r) * (∑ x : V, π₁_F x) * (∑ u : V, ν₁_F u) *
            F.pairMeasure π₂_F ν₂_F := by
        unfold FiniteGraph.pairMeasure
        have hD : ∀ x y u w,
            (∑ D : Finset V,
              π₁_F x * π₂_F y * ν₁_F u * ν₂_F w * rc.compWeight y w D *
                (H ^ (-P₁_I) * criticalA r)) =
            (H ^ (-P₁_I) * criticalA r) * π₁_F x * ν₁_F u * (π₂_F y * ν₂_F w * F.pair y w) := by
          intro x y u w
          calc (∑ D : Finset V,
                π₁_F x * π₂_F y * ν₁_F u * ν₂_F w * rc.compWeight y w D *
                  (H ^ (-P₁_I) * criticalA r))
              = (π₁_F x * π₂_F y * ν₁_F u * ν₂_F w * (H ^ (-P₁_I) * criticalA r)) *
                  (∑ D : Finset V, rc.compWeight y w D) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun D _ => by ring
            _ = (H ^ (-P₁_I) * criticalA r) * π₁_F x * ν₁_F u *
                  (π₂_F y * ν₂_F w * F.pair y w) := by
                rw [rc.compWeight_sum_eq_pair]; ring
        simp_rw [hD]
        trans (∑ x : V, ∑ u : V, ∑ y : V, ∑ w : V,
          ((H ^ (-P₁_I) * criticalA r) * π₁_F x * ν₁_F u) * (π₂_F y * ν₂_F w * F.pair y w))
        · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
        · simp_rw [← Finset.mul_sum]
          simp_rw [← Finset.sum_mul]
          congr 1
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hfactor, hπ₁F_sum1, hν₁F_sum1, mul_one, mul_one]
      have hpow_le : H ^ (-P₁_I) ≤ H ^ (-P₁_I + C₁_I / 2) :=
        Real.rpow_le_rpow_of_exponent_le hH1
          (by have : 1 ≤ C₁_I := le_max_left 1 _; linarith)
      calc (H ^ (-P₁_I) * criticalA r) * F.pairMeasure π₂_F ν₂_F
          ≤ (H ^ (-P₁_I) * criticalA r) * (C₃_I * criticalA r) :=
            mul_le_mul_of_nonneg_left hpm_π₂_ν₂ (by positivity)
        _ = C₃_I * H ^ (-P₁_I) * criticalA r ^ 2 := by ring
        _ ≤ C_I_exc * H ^ (-P₁_I + C₁_I / 2) * criticalA r ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (le_max_left C₃_I _) hpow_le
                (Real.rpow_nonneg hH_pos.le _)
                (le_trans (zero_le_one.trans (le_max_left 1 _)) (le_max_left C₃_I _)))
              (sq_nonneg _)
    -- Density bounds `F.pairMeasure π₂_F π₂_F` and `F.pairMeasure ν₂_F ν₂_F`
    have hpm_π₂_self :
        F.pairMeasure π₂_F π₂_F ≤
          (C_dens_π * C_A * (2 : ℝ) ^ pPlus) * H ^ C₁_I * criticalA r := by
      rw [(embeddedWeight_identities ι S_π₂ vxOf (fun q hq => hι_vx q (hSπ₂_C2r hq))).2.2 F π₂ π₂]
      have hSπ₂_20 : S_π₂ ⊆ closedCube z (20 * r) :=
        hSπ₂_s.trans (AppA1Local261GProof.closedCube_mono z (by omega))
      have hd1 := pair_sum_le_of_density hpM1 (by linarith : pPlus < 2) hc_A hC_A
        hcrit.criticalA_pos hA_ratio S_π₂ s hs1 hC_ope (zero_lt_one.trans_le hC_J1)
        (fun qx qy => F.pair (vxOf qx) (vxOf qy))
        (fun qx qy => (pairDeleted_bounds F ∅ (vxOf qx) (vxOf qy)).1.trans
          (pairDeleted_bounds F ∅ (vxOf qx) (vxOf qy)).2.1)
        (fun qx _ => (pairDeleted_bounds F ∅ (vxOf qx) (vxOf qx)).2.2)
        (fun qx hqx qy hqy hne => hJ1_A qx (hSπ₂_20 hqx) qy (hSπ₂_20 hqy) hne
          (vxOf qx) (vxOf qy) (hι_vx qx (hSπ₂_C2r hqx)) (hι_vx qy (hSπ₂_C2r hqy)))
        π₂ (fun q => (hweights_nn q).2.1) hπ₂_sum.le (fun q _ => hπ₂_dens q)
      have hAs_Ar : criticalA s ≤ (C_A * (2 : ℝ) ^ pPlus) * H ^ C₁_I * criticalA r := by
        have hrat := (div_le_iff₀ hAr_pos).mp (hA_ratio s r hs1 hs_le_r).2
        calc criticalA s ≤ C_A * ((r : ℝ) / (s : ℝ)) ^ pPlus * criticalA r := hrat
          _ ≤ C_A * (2 * H ^ D_star) ^ pPlus * criticalA r :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (by positivity) hrs_ub hpP_nn) hC_A.le)
                hAr_pos.le
          _ = (C_A * (2 : ℝ) ^ pPlus) * H ^ (D_star * pPlus) * criticalA r := by
              rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg hH_pos.le _),
                ← Real.rpow_mul hH_pos.le]
              ring
          _ ≤ (C_A * (2 : ℝ) ^ pPlus) * H ^ C₁_I * criticalA r :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le hH1 (le_max_right 1 _)) (by positivity))
                hAr_pos.le
      calc ∑ qx ∈ S_π₂, ∑ qy ∈ S_π₂, π₂ qx * π₂ qy * F.pair (vxOf qx) (vxOf qy)
          ≤ C_dens_π * criticalA s := hd1
        _ ≤ C_dens_π * ((C_A * (2 : ℝ) ^ pPlus) * H ^ C₁_I * criticalA r) :=
            mul_le_mul_of_nonneg_left hAs_Ar (by dsimp [C_dens_π]; positivity)
        _ = (C_dens_π * C_A * (2 : ℝ) ^ pPlus) * H ^ C₁_I * criticalA r := by ring
    have hpm_ν₂_self : F.pairMeasure ν₂_F ν₂_F ≤ C_dens_ν * criticalA r := by
      rw [(embeddedWeight_identities ι S_ν₂ vxOf (fun q hq => hι_vx q (hSν₂_C2r hq))).2.2 F ν₂ ν₂]
      have hSν₂_20 : S_ν₂ ⊆ closedCube z (20 * r) := fun q hq =>
        AppA1Local261GProof.closedCube_mono z (by omega) (hSν₂_range q hq).1
      exact pair_sum_le_of_density hpM1 (by linarith : pPlus < 2) hc_A hC_A
        hcrit.criticalA_pos hA_ratio S_ν₂ r (by omega) hC_X (zero_lt_one.trans_le hC_J1)
        (fun qx qy => F.pair (vxOf qx) (vxOf qy))
        (fun qx qy => (pairDeleted_bounds F ∅ (vxOf qx) (vxOf qy)).1.trans
          (pairDeleted_bounds F ∅ (vxOf qx) (vxOf qy)).2.1)
        (fun qx _ => (pairDeleted_bounds F ∅ (vxOf qx) (vxOf qx)).2.2)
        (fun qx hqx qy hqy hne => hJ1_A qx (hSν₂_20 hqx) qy (hSν₂_20 hqy) hne
          (vxOf qx) (vxOf qy) (hι_vx qx (hSν₂_C2r hqx)) (hι_vx qy (hSν₂_C2r hqy)))
        ν₂ (fun q => (hweights_nn q).2.2.2) hν₂_sum.le (fun q _ => hν₂_dens q)
    -- Sum of second bad piece
    have hsum_bad2 :
        (∑ x : V, ∑ y : V, ∑ u : V, ∑ w : V, ∑ D : Finset V,
          if HighLoss D then
            π₁_F x * π₂_F y * ν₁_F u * ν₂_F w * rc.compWeight y w D * (C₃_I * criticalA r)
          else 0) ≤
        C_I_exc * Real.exp (-(L_I * (I_bands.card : ℝ))) * H ^ (C₁_I / 2) * criticalA r ^ 2 := by
      have hfactor2 :
          (∑ x : V, ∑ y : V, ∑ u : V, ∑ w : V, ∑ D : Finset V,
            if HighLoss D then
              π₁_F x * π₂_F y * ν₁_F u * ν₂_F w * rc.compWeight y w D * (C₃_I * criticalA r)
            else 0) =
          (C₃_I * criticalA r) * (∑ x : V, π₁_F x) * (∑ u : V, ν₁_F u) *
            (∑ D : Finset V, if HighLoss D then compWeightMeasure rc π₂_F ν₂_F D else 0) := by
        unfold compWeightMeasure
        have h1 : ∀ x y u w D,
            (if HighLoss D then
              π₁_F x * π₂_F y * ν₁_F u * ν₂_F w * rc.compWeight y w D * (C₃_I * criticalA r)
            else 0) =
            ((C₃_I * criticalA r) * π₁_F x * ν₁_F u) *
              (if HighLoss D then π₂_F y * ν₂_F w * rc.compWeight y w D else 0) := by
          intro x y u w D; split_ifs <;> ring
        simp_rw [h1]
        trans (∑ x : V, ∑ u : V, ∑ y : V, ∑ w : V, ∑ D : Finset V,
          ((C₃_I * criticalA r) * π₁_F x * ν₁_F u) *
            (if HighLoss D then π₂_F y * ν₂_F w * rc.compWeight y w D else 0))
        · exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
        · trans (∑ x : V, ∑ u : V, ∑ D : Finset V,
            ((C₃_I * criticalA r) * π₁_F x * ν₁_F u) *
              (if HighLoss D then ∑ y : V, ∑ w : V, π₂_F y * ν₂_F w * rc.compWeight y w D else 0))
          · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
            trans (∑ y : V, ∑ D : Finset V, ∑ w : V,
              ((C₃_I * criticalA r) * π₁_F x * ν₁_F u) *
                (if HighLoss D then π₂_F y * ν₂_F w * rc.compWeight y w D else 0))
            · exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun D _ => ?_
              by_cases hH : HighLoss D
              · simp only [hH, ↓reduceIte]; simp_rw [← Finset.mul_sum]
              · simp [hH]
          · simp_rw [← Finset.mul_sum]
            simp_rw [← Finset.sum_mul]
            congr 1
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hfactor2, hπ₁F_sum1, hν₁F_sum1, mul_one, mul_one]
      have htail := hA5_part2 π₂_F ν₂_F (fun v => ⟨hπ₂F_nn v, hν₂F_nn v⟩)
      have hexp_le : Real.exp (-(L_tot * (I_bands.card : ℝ))) ≤
          Real.exp (-(L_I * (I_bands.card : ℝ))) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hL_I_le (Nat.cast_nonneg _)))
      have hpm_nn_π : 0 ≤ F.pairMeasure π₂_F π₂_F :=
        Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ =>
          mul_nonneg (mul_nonneg (hπ₂F_nn u) (hπ₂F_nn w))
            ((pairDeleted_bounds F ∅ u w).1.trans (pairDeleted_bounds F ∅ u w).2.1)
      have hsqrt_prod :
          √(F.pairMeasure π₂_F π₂_F * F.pairMeasure ν₂_F ν₂_F) ≤
          √(C_dens_π * C_A * (2 : ℝ) ^ pPlus * C_dens_ν) * H ^ (C₁_I / 2) * criticalA r := by
        have hprod_le :
            F.pairMeasure π₂_F π₂_F * F.pairMeasure ν₂_F ν₂_F ≤
            (C_dens_π * C_A * (2 : ℝ) ^ pPlus * C_dens_ν) *
              (H ^ (C₁_I / 2) * criticalA r) ^ 2 := by
          calc F.pairMeasure π₂_F π₂_F * F.pairMeasure ν₂_F ν₂_F
              ≤ ((C_dens_π * C_A * (2 : ℝ) ^ pPlus) * H ^ C₁_I * criticalA r) *
                  (C_dens_ν * criticalA r) :=
                mul_le_mul hpm_π₂_self hpm_ν₂_self
                  (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ =>
                    mul_nonneg (mul_nonneg (hν₂F_nn u) (hν₂F_nn w))
                      ((pairDeleted_bounds F ∅ u w).1.trans (pairDeleted_bounds F ∅ u w).2.1))
                  (by dsimp [C_dens_π]; positivity)
            _ = (C_dens_π * C_A * (2 : ℝ) ^ pPlus * C_dens_ν) *
                  (H ^ C₁_I * criticalA r ^ 2) := by ring
            _ = (C_dens_π * C_A * (2 : ℝ) ^ pPlus * C_dens_ν) *
                  (H ^ (C₁_I / 2) * criticalA r) ^ 2 := by
                have hHsq : (H ^ (C₁_I / 2)) ^ 2 = H ^ C₁_I := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le]
                  congr 1; push_cast; ring
                rw [mul_pow, hHsq]
        refine (Real.sqrt_le_sqrt hprod_le).trans_eq ?_
        rw [Real.sqrt_mul (by dsimp [C_dens_π, C_dens_ν]; positivity),
          Real.sqrt_sq (by positivity)]
        ring
      have hC3_pos : 0 < C₃_I * criticalA r :=
        mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) hAr_pos
      calc (C₃_I * criticalA r) *
            (∑ D : Finset V, if HighLoss D then compWeightMeasure rc π₂_F ν₂_F D else 0)
          ≤ (C₃_I * criticalA r) *
              (C_tail * Real.exp (-(L_I * (I_bands.card : ℝ))) *
                (√(C_dens_π * C_A * (2 : ℝ) ^ pPlus * C_dens_ν) * H ^ (C₁_I / 2) * criticalA r)) :=
            mul_le_mul_of_nonneg_left
              (htail.trans (mul_le_mul
                (mul_le_mul_of_nonneg_left hexp_le (zero_le_one.trans hC_tail))
                hsqrt_prod (Real.sqrt_nonneg _) (by positivity)))
              hC3_pos.le
        _ = (C₃_I * C_tail * √(C_dens_π * C_A * (2 : ℝ) ^ pPlus * C_dens_ν)) *
              Real.exp (-(L_I * (I_bands.card : ℝ))) * H ^ (C₁_I / 2) * criticalA r ^ 2 := by
            ring
        _ ≤ C_I_exc * Real.exp (-(L_I * (I_bands.card : ℝ))) * H ^ (C₁_I / 2) * criticalA r ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
                (Real.rpow_nonneg hH_pos.le _))
              (sq_nonneg _)
    -- Lower bound `c_I_pow * H ^ (-(D_star * (E + 1))) * criticalA r ^ 2 ≤ I`
    let c_I_pow : ℝ := (c_I / 2) * c_b * c_A * c_d * (2 : ℝ) ^ (-(E + 1))
    have hc_I_pow_pos : 0 < c_I_pow := by dsimp [c_I_pow]; positivity
    have hI_pow_lb : c_I_pow * H ^ (-(D_star * (E + 1))) * criticalA r ^ 2 ≤ I := by
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      have hds_pos : 0 < bondNorm (s : ℝ) :=
        hcrit.bondNorm_pos (s : ℝ) (by exact_mod_cast hs1)
      have hAs_ge : c_A * criticalA r ≤ criticalA s := by
        have h1 := (hA_ratio s r hs1 hs_le_r).1
        have hge1 : (1 : ℝ) ≤ (r : ℝ) / (s : ℝ) := (one_le_div hs_pos).mpr (Nat.cast_le.mpr hs_le_r)
        have hc_le : c_A ≤ criticalA s / criticalA r :=
          (le_mul_of_one_le_right hc_A.le (Real.one_le_rpow hge1 (by linarith))).trans h1
        exact (le_div_iff₀ hAr_pos).mp hc_le
      have hd_quot :
          c_d * (2 : ℝ) ^ (-(E + 1)) * H ^ (-(D_star * (E + 1))) ≤
            bondNorm (r : ℝ) / bondNorm (s : ℝ) := by
        have hd1 := hd_ratio (s : ℝ) (r : ℝ) (by exact_mod_cast hs1) (Nat.cast_le.mpr hs_le_r)
        have hrpow :
            (2 * H ^ D_star) ^ (-E - 1) ≤ ((r : ℝ) / (s : ℝ)) ^ (-E - 1) :=
          Real.rpow_le_rpow_of_nonpos (div_pos hr_pos hs_pos) hrs_ub
            (by linarith [hcrit.energy_gt])
        have heq_pow :
            (2 * H ^ D_star) ^ (-E - 1) =
              (2 : ℝ) ^ (-(E + 1)) * H ^ (-(D_star * (E + 1))) := by
          rw [show -E - 1 = -(E + 1) by ring,
            Real.mul_rpow zero_le_two (Real.rpow_nonneg hH_pos.le _),
            ← Real.rpow_mul hH_pos.le]
          congr 2; ring
        calc c_d * (2 : ℝ) ^ (-(E + 1)) * H ^ (-(D_star * (E + 1)))
            = c_d * (2 * H ^ D_star) ^ (-E - 1) := by rw [heq_pow]; ring
          _ ≤ c_d * ((r : ℝ) / (s : ℝ)) ^ (-E - 1) :=
              mul_le_mul_of_nonneg_left hrpow hc_d.le
          _ ≤ bondNorm (r : ℝ) / bondNorm (s : ℝ) := hd1
      have hbd_lb :
          c_b * c_A * c_d * (2 : ℝ) ^ (-(E + 1)) * H ^ (-(D_star * (E + 1))) * criticalA r ≤
            b * bondNorm (r : ℝ) := by
        calc c_b * c_A * c_d * (2 : ℝ) ^ (-(E + 1)) * H ^ (-(D_star * (E + 1))) * criticalA r
            = c_b * (c_A * criticalA r) *
                (c_d * (2 : ℝ) ^ (-(E + 1)) * H ^ (-(D_star * (E + 1)))) := by ring
          _ ≤ c_b * criticalA s * (bondNorm (r : ℝ) / bondNorm (s : ℝ)) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left hAs_ge hc_b.le)
                hd_quot (by positivity) (mul_nonneg hc_b.le (hcrit.criticalA_pos s).le)
          _ = (c_b * (criticalA s / bondNorm (s : ℝ))) * bondNorm (r : ℝ) := by ring
          _ ≤ b * bondNorm (r : ℝ) :=
              mul_le_mul_of_nonneg_right hb_lo
                (hcrit.bondNorm_pos (r : ℝ) (by exact_mod_cast (by omega : 1 ≤ r))).le
      calc c_I_pow * H ^ (-(D_star * (E + 1))) * criticalA r ^ 2
          = (c_I / 2) *
              (c_b * c_A * c_d * (2 : ℝ) ^ (-(E + 1)) * H ^ (-(D_star * (E + 1))) * criticalA r) *
              criticalA r := by dsimp [c_I_pow]; ring
        _ ≤ (c_I / 2) * (b * bondNorm (r : ℝ)) * criticalA r :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hbd_lb (by positivity)) hAr_pos.le
        _ = (c_I / 2) * b * bondNorm (r : ℝ) * criticalA r := by ring
        _ ≤ I := hI_lb
    -- Sum `hbad_pt` over `x, y, u, w, D` and conclude `(3 / 4) * I ≤ Kept`
    have hbad_sum :
        (∑ x : V, ∑ y : V, ∑ u : V, ∑ w : V, ∑ D : Finset V,
          if Good_I x y u w D = false then term x y u w D else 0) ≤
        (1 / 4 : ℝ) * I := by
      have h1 :
          (∑ x : V, ∑ y : V, ∑ u : V, ∑ w : V, ∑ D : Finset V,
            if Good_I x y u w D = false then term x y u w D else 0) ≤
          (∑ x : V, ∑ y : V, ∑ u : V, ∑ w : V, ∑ D : Finset V,
            π₁_F x * π₂_F y * ν₁_F u * ν₂_F w * rc.compWeight y w D *
              (H ^ (-P₁_I) * criticalA r)) +
          (∑ x : V, ∑ y : V, ∑ u : V, ∑ w : V, ∑ D : Finset V,
            if HighLoss D then
              π₁_F x * π₂_F y * ν₁_F u * ν₂_F w * rc.compWeight y w D * (C₃_I * criticalA r)
            else 0) := by
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ =>
            Finset.sum_le_sum fun D _ => hbad_pt x y u w D
      have hexc_mul :
          C_I_exc * H ^ (-P₁_I + C₁_I / 2) * criticalA r ^ 2 +
            C_I_exc * Real.exp (-(L_I * (I_bands.card : ℝ))) * H ^ (C₁_I / 2) * criticalA r ^ 2 ≤
          (1 / 4 : ℝ) * (c_I_pow * H ^ (-(D_star * (E + 1))) * criticalA r ^ 2) := by
        have hm := mul_le_mul_of_nonneg_left hExc_val (mul_nonneg hc_I_pow_pos.le (sq_nonneg (criticalA r)))
        have hl :
            (c_I_pow * criticalA r ^ 2) *
              ((C_I_exc / c_I_pow) * H ^ (-P₁_I + C₁_I / 2) +
                (C_I_exc / c_I_pow) * Real.exp (-(L_I * (I_bands.card : ℝ))) * H ^ (C₁_I / 2)) =
            C_I_exc * H ^ (-P₁_I + C₁_I / 2) * criticalA r ^ 2 +
              C_I_exc * Real.exp (-(L_I * (I_bands.card : ℝ))) * H ^ (C₁_I / 2) *
                criticalA r ^ 2 := by
          field_simp [hc_I_pow_pos.ne']
        rw [hl] at hm
        linarith
      calc (∑ x : V, ∑ y : V, ∑ u : V, ∑ w : V, ∑ D : Finset V,
              if Good_I x y u w D = false then term x y u w D else 0)
          ≤ C_I_exc * H ^ (-P₁_I + C₁_I / 2) * criticalA r ^ 2 +
              C_I_exc * Real.exp (-(L_I * (I_bands.card : ℝ))) * H ^ (C₁_I / 2) *
                criticalA r ^ 2 :=
            h1.trans (add_le_add hsum_bad1 hsum_bad2)
        _ ≤ (1 / 4 : ℝ) * (c_I_pow * H ^ (-(D_star * (E + 1))) * criticalA r ^ 2) := hexc_mul
        _ ≤ (1 / 4 : ℝ) * I := mul_le_mul_of_nonneg_left hI_pow_lb (by norm_num)
    linarith [hI_split, hbad_sum]

private lemma finiteGraph_cov_pair_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {F : FiniteGraph V} (rc : RandomCurrentModel F) (a a' b b' : V) :
    0 ≤ F.cov (fun σ => spin (σ a) * spin (σ a')) (fun σ => spin (σ b) * spin (σ b')) := by
  rw [rc.switching_cov a a' b b']
  exact add_nonneg
    (Finset.sum_nonneg fun D _ =>
      mul_nonneg (rc.compWeight_nonneg _ _ D) (pairDeleted_bounds F D _ _).1)
    (Finset.sum_nonneg fun D _ =>
      mul_nonneg (rc.compWeight_nonneg _ _ D) (pairDeleted_bounds F D _ _).1)

end IsingOrderedGap.AppAFull
