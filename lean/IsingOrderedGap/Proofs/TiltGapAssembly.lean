-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Defs.Core
public import IsingOrderedGap.Defs.Inputs
public import IsingOrderedGap.Proofs.LowTempInvDist
public import IsingOrderedGap.Proofs.RealAnalysisTools
public import IsingOrderedGap.Proofs.Sec3_Assembly
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Theorem B.8 (`tilt:gap`) Assembly from Propositions B.6 and B.7

Complete proof of version 3 Appendix B.3, Theorem B.8 (`tilt:gap`):
Given:
1. `Stage1PublishedInputs Δ E δ` (which includes `LowTemp` positive-measure Laplace representation
   and `T_β(y) ≤ C r A_r / |y|`, and `DCGR` finiteness of `ξ'(β) = 1 / pureCorrLengthInv β`),
2. **Theorem A.8 (`order:main`)**: `c A_N ≤ m(β)² ≤ C A_N`,
3. **Proposition B.6 (`cap:gap`)**: sparse negative-tilt property `(B.3)` implies exponential decay
   `T_β(0, x) ≤ C C' exp (-c c₅ |x| / (H r))`,
4. **Proposition B.7 (`tilt:main`)**: for patch families with `(B.4)` and `(B.5)` at `H ≥ H₁`,
   `log ⟨e^{-u X}⟩^+_β ≤ -u n (2 m(β - δ' t) - m(β)) + κ u₀ n`,
we prove **Theorem B.8 (`tilt:gap`)** via the 3-step bootstrap of version 3:
- Step 1: `T_β(y) ≤ C (r A_r / |y|) exp (-c |y| / ξ')` from `LowTemp` Lemma 3.1 +
  `Sec3Assembly.laplace_decay_of_positive_measure`.
- Step 2: Sparse family with `H = C₈ L` (`L = 1 + log(2 + ξ'/r)`) satisfies `(B.4)` (`a = 1`) and `(B.5)`.
- Step 3: At good `β` (`m(β) ≤ (3/2) m(β - δ' t)`), `2 m(β - δ' t) - m(β) ≥ (1/3) m(β) ≥ c A^{1/2}`,
  so Prop B.7 + Prop B.6 yield `T_β(0, x) ≤ C exp (-c |x| / (r L))`, hence `ξ'/r ≤ C' (1 + log(2 + ξ'/r))`.
  By `RealAnalysisTools.bootstrap_log_le`, `ξ'/r ≤ K`, and Laplace decay at `k₀ = r` gives
  `0 ≤ T_β(0, x) ≤ C A_{N(β)} exp (-c |x| / N(β))` for all `|x| ≥ r = ⌊c₁ N(β)⌋₊`!
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingOrderedGap.TiltGapAssembly

/-- Sparse negative-tilt property `(B.3)` of Appendix B.2 at coupling `β`, cell scale `r`,
and parameters `(H, C₀, c₂, u, c₅, C')`. -/
def HasSparseTiltDecay (β : ℝ) (r : ℕ) (H C₀ c₂ u c₅ C' : ℝ) : Prop :=
  ∀ (n : ℕ) (z : Fin n → Site) (π : Fin n → Site → ℝ),
    IsSparseFamily r H C₀ z →
    (∀ i : Fin n, (∀ x : Site, 0 ≤ π i x) ∧
      (∀ x : Site, x ∉ closedCube (z i) (4 * r) → π i x = 0) ∧
      (∑ x ∈ closedCube (z i) (4 * r), π i x = 1) ∧
      (∑ x ∈ closedCube (z i) (4 * r), ∑ y ∈ closedCube (z i) (4 * r),
        π i x * π i y * plusPair β x y ≤ (2 / c₂) * criticalA r)) →
    plusExpect β (fun σ =>
      Real.exp (-(u * ∑ i : Fin n, ∑ x ∈ closedCube (z i) (4 * r), π i x * spin (σ x)))) ≤
      C' * Real.exp (-(c₅ * (n : ℝ)))

/-- Patch-family growth condition `(B.4)` and covariance sum condition `(B.5)` of Appendix B.3. -/
def IsAdmissiblePatchFamily (β : ℝ) (r : ℕ) (a C₃ C₄ H : ℝ) {n : ℕ}
    (z : Fin n → Site) (π : Fin n → Site → ℝ) : Prop :=
  (∀ i : Fin n, (∀ x : Site, 0 ≤ π i x) ∧
    (∀ x : Site, x ∉ closedCube (z i) (4 * r) → π i x = 0) ∧
    (∑ x ∈ closedCube (z i) (4 * r), π i x = 1) ∧
    (∑ x ∈ closedCube (z i) (4 * r), ∑ y ∈ closedCube (z i) (4 * r),
      π i x * π i y * plusPair β x y ≤ C₃ * criticalA r)) ∧
  (∀ (R : ℕ) (y : Site), r ≤ R →
    ((Finset.univ.filter fun i : Fin n => z i ∈ closedCube y R).card : ℝ) ≤
      C₄ * ((R : ℝ) / (r : ℝ)) ^ a) ∧
  (∀ i j : Fin n, i ≠ j → H * (r : ℝ) ≤ (supDist (z i) (z j) : ℝ)) ∧
  (∀ x : Site,
    ∑ j ∈ Finset.univ.filter (fun j : Fin n => H * (r : ℝ) / 4 ≤ (supDist x (z j) : ℝ)),
      ∑ y ∈ closedCube (z j) (4 * r), π j y * truncPair β x y ≤ criticalA r)

/-! ### Private lattice, dyadic-shell, and scale-comparison helpers -/

private lemma le_exp_of_log_le {y b : ℝ} (h : Real.log y ≤ b) : y ≤ Real.exp b := by
  rcases le_or_gt y 0 with hy | hy
  · exact hy.trans (Real.exp_pos b).le
  · exact (Real.log_le_iff_le_exp hy).mp h

private lemma natAbs_le_supNorm (x : Site) (i : Fin 3) : (x i).natAbs ≤ supNorm x :=
  Finset.le_sup (f := fun i : Fin 3 => (x i).natAbs) (Finset.mem_univ i)

private lemma supNorm_le_iff (x : Site) (m : ℕ) :
    supNorm x ≤ m ↔ ∀ i : Fin 3, (x i).natAbs ≤ m := by
  refine ⟨fun h i => (natAbs_le_supNorm x i).trans h, fun h => ?_⟩
  exact Finset.sup_le fun i _ => h i

private lemma mem_closedCube_iff (z y : Site) (R : ℕ) :
    y ∈ closedCube z R ↔ supNorm (y - z) ≤ R := by
  rw [supNorm_le_iff]
  unfold closedCube
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  rw [Finset.mem_Icc, Pi.sub_apply]
  omega

private lemma supNorm_triangle (x y z : Site) :
    supNorm (x - z) ≤ supNorm (y - x) + supNorm (y - z) := by
  rw [supNorm_le_iff]
  intro i
  have h1 := natAbs_le_supNorm (y - x) i
  have h2 := natAbs_le_supNorm (y - z) i
  rw [Pi.sub_apply] at h1 h2 ⊢
  omega

private lemma supNorm_sub_comm (x y : Site) : supNorm (x - y) = supNorm (y - x) := by
  apply le_antisymm <;> rw [supNorm_le_iff] <;> intro i
  · have h1 := natAbs_le_supNorm (y - x) i
    rw [Pi.sub_apply] at h1 ⊢; omega
  · have h1 := natAbs_le_supNorm (x - y) i
    rw [Pi.sub_apply] at h1 ⊢; omega

private lemma supNorm_axisPoint (k : ℕ) : supNorm (axisPoint k) = k := by
  apply le_antisymm
  · rw [supNorm_le_iff]
    intro i
    by_cases hi : i = 0
    · subst hi; simp [axisPoint]
    · simp [axisPoint, Pi.single_eq_of_ne hi]
  · have h0 := natAbs_le_supNorm (axisPoint k) 0
    simpa [axisPoint] using h0

private lemma exists_dyadic_bracket {x : ℝ} (hx : 1 ≤ x) :
    ∃ K : ℕ, (2 : ℝ) ^ K ≤ x ∧ x < (2 : ℝ) ^ (K + 1) := by
  have hnat_pow : ∀ n : ℕ, (n : ℝ) ≤ (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      rw [pow_succ']
      push_cast
      linarith
  have haux : ∀ N : ℕ, x < (2 : ℝ) ^ N →
      ∃ K : ℕ, (2 : ℝ) ^ K ≤ x ∧ x < (2 : ℝ) ^ (K + 1) := by
    intro N
    induction N with
    | zero =>
      intro h0; norm_num at h0; linarith
    | succ N ih =>
      intro hN1
      by_cases hN : x < (2 : ℝ) ^ N
      · exact ih hN
      · exact ⟨N, le_of_not_gt hN, hN1⟩
  obtain ⟨N, hN⟩ := exists_nat_gt x
  exact haux N (lt_of_lt_of_le hN (hnat_pow N))

private lemma sum_half_pow_le_two (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k ≤ 2 := by
  have hid : ∀ n : ℕ, (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k) + 2 * (1 / 2 : ℝ) ^ n = 2 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      linarith
  have hnn : 0 ≤ 2 * (1 / 2 : ℝ) ^ K := by positivity
  linarith [hid K]

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  rw [Real.log_inv] at h
  linarith

private lemma nat_add_one_le_two_pow (k : ℕ) : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ m ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    rw [pow_succ']
    push_cast
    linarith

/-- **Step 1 of Theorem B.8:** Combining `LowTemp` inverse-distance decay at `k₀ = ⌊|y - x| / 2⌋`
with `Sec3Assembly.laplace_decay_of_positive_measure` gives mixed power-exponential decay
for all `|y - x| ≥ 2 r`. -/
private lemma mixed_truncPair_decay {β : ℝ} {r N : ℕ} {ℓ C_inv : ℝ}
    (hr1 : 1 ≤ r) (hrN : r ≤ N) (hℓ : 0 < ℓ) (hC_inv : 0 < C_inv)
    (hAr : 0 < criticalA r)
    (htrans : ∀ u v z : Site,
      plusPair β (u + z) (v + z) = plusPair β u v ∧
      truncPair β (u + z) (v + z) = truncPair β u v)
    (hlap : (∃ μ₀ : Measure ℝ, IsFiniteMeasure μ₀ ∧
      μ₀ (Icc 0 (Real.exp (-ℓ)))ᶜ = 0 ∧
      ∀ k : ℕ, 1 ≤ k → truncPair β 0 (axisPoint k) = ∫ v, v ^ k ∂μ₀) ∧
      (∀ w : Site, truncPair β 0 w ≤ truncPair β 0 (axisPoint (supNorm w))))
    (hinv : ∀ (r' : ℕ) (y : Site),
      1 ≤ r' → r' ≤ N → r' ≤ supNorm y →
      truncPair β 0 y ≤ C_inv * (r' : ℝ) * criticalA r' / (supNorm y : ℝ))
    {x y : Site} (hdist : 2 * r ≤ supNorm (y - x)) :
    truncPair β x y ≤
      3 * C_inv * ((r : ℝ) / (supNorm (y - x) : ℝ)) * criticalA r *
        Real.exp (-((supNorm (y - x) : ℝ) / 2 * ℓ)) := by
  have htr_xy : truncPair β x y = truncPair β 0 (y - x) := by
    have h1 := (htrans x y (-x)).2
    simpa [add_neg_cancel, sub_eq_add_neg] using h1.symm
  rw [htr_xy]
  set k := supNorm (y - x)
  have hk2 : 2 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  let k₀ : ℕ := k / 2
  have hr_k₀ : r ≤ k₀ := by omega
  have hk₀1 : 1 ≤ k₀ := hr1.trans hr_k₀
  have hk₀_le : k₀ ≤ k := Nat.div_le_self k 2
  have hk_le_3k₀ : k ≤ 3 * k₀ := by omega
  have hk_le_2sub : k ≤ 2 * (k - k₀) := by omega
  obtain ⟨⟨μ₀, hμ_fin, hμ_supp, hμ_eq⟩, haxis_ub⟩ := hlap
  have : IsFiniteMeasure μ₀ := hμ_fin
  have hstep_lap : truncPair β 0 (axisPoint k) ≤
      truncPair β 0 (axisPoint k₀) * Real.exp (-((k - k₀ : ℕ) : ℝ) * ℓ) := by
    rw [hμ_eq k hk1, hμ_eq k₀ hk₀1]
    exact Sec3Assembly.laplace_decay_of_positive_measure hμ_supp hk₀1 hk₀_le
  have hstep_inv : truncPair β 0 (axisPoint k₀) ≤
      C_inv * (r : ℝ) * criticalA r / (k₀ : ℝ) := by
    have hsup : supNorm (axisPoint k₀) = k₀ := supNorm_axisPoint k₀
    have h1 := hinv r (axisPoint k₀) hr1 hrN (by rw [hsup]; exact hr_k₀)
    rwa [hsup] at h1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have h3k₀_real : (k : ℝ) ≤ 3 * (k₀ : ℝ) := by exact_mod_cast hk_le_3k₀
  have hpref : C_inv * (r : ℝ) * criticalA r / (k₀ : ℝ) ≤
      3 * C_inv * ((r : ℝ) / (k : ℝ)) * criticalA r := by
    have hinv_k : 1 / (k₀ : ℝ) ≤ 3 / (k : ℝ) := by
      rw [div_le_div_iff₀ hk₀_pos hk_pos]
      linarith
    calc C_inv * (r : ℝ) * criticalA r / (k₀ : ℝ)
        = (C_inv * (r : ℝ) * criticalA r) * (1 / (k₀ : ℝ)) := by ring
      _ ≤ (C_inv * (r : ℝ) * criticalA r) * (3 / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv_k (by positivity)
      _ = 3 * C_inv * ((r : ℝ) / (k : ℝ)) * criticalA r := by ring
  have hexp_cmp : Real.exp (-((k - k₀ : ℕ) : ℝ) * ℓ) ≤
      Real.exp (-((k : ℝ) / 2 * ℓ)) := by
    apply Real.exp_le_exp.mpr
    have hsub_real : (k : ℝ) / 2 ≤ ((k - k₀ : ℕ) : ℝ) := by
      have hcast : (k : ℝ) ≤ 2 * ((k - k₀ : ℕ) : ℝ) := by exact_mod_cast hk_le_2sub
      linarith
    nlinarith
  calc truncPair β 0 (y - x)
      ≤ truncPair β 0 (axisPoint k) := haxis_ub (y - x)
    _ ≤ truncPair β 0 (axisPoint k₀) * Real.exp (-((k - k₀ : ℕ) : ℝ) * ℓ) := hstep_lap
    _ ≤ (3 * C_inv * ((r : ℝ) / (k : ℝ)) * criticalA r) * Real.exp (-((k : ℝ) / 2 * ℓ)) :=
        mul_le_mul (hstep_inv.trans hpref) hexp_cmp (Real.exp_pos _).le (by positivity)

/-- **Step 2 of Theorem B.8:** For `H = C₈ * L` (`L = 1 + log(2 + 1 / (ℓ r))`, `C₈ ≥ max 40 (192 C₀ C_inv)`),
every `H`-sparse patch family satisfies the covariance sum condition `(B.5)`. -/
private lemma sparse_cov_sum_le {β : ℝ} {r n : ℕ} {ℓ C₀ C_inv C₈ : ℝ}
    (hr1 : 1 ≤ r) (hℓ : 0 < ℓ) (hC₀ : 0 < C₀) (hC_inv : 0 < C_inv)
    (hAr : 0 < criticalA r)
    (hC₈_40 : 40 ≤ C₈) (hC₈_big : 192 * C₀ * C_inv ≤ C₈)
    (z : Fin n → Site) (π : Fin n → Site → ℝ)
    (hsparse : IsSparseFamily r (C₈ * (1 + Real.log (2 + 1 / (ℓ * (r : ℝ))))) C₀ z)
    (hπ0 : ∀ (i : Fin n) (y : Site), 0 ≤ π i y)
    (hπ1 : ∀ i : Fin n, ∑ y ∈ closedCube (z i) (4 * r), π i y = 1)
    (hT : ∀ u v : Site, 2 * r ≤ supNorm (v - u) →
      truncPair β u v ≤
        3 * C_inv * ((r : ℝ) / (supNorm (v - u) : ℝ)) * criticalA r *
          Real.exp (-((supNorm (v - u) : ℝ) / 2 * ℓ)))
    (x : Site) :
    let H := C₈ * (1 + Real.log (2 + 1 / (ℓ * (r : ℝ))))
    ∑ j ∈ Finset.univ.filter (fun j : Fin n => H * (r : ℝ) / 4 ≤ (supDist x (z j) : ℝ)),
      ∑ y ∈ closedCube (z j) (4 * r), π j y * truncPair β x y ≤ criticalA r := by
  classical
  set L : ℝ := 1 + Real.log (2 + 1 / (ℓ * (r : ℝ)))
  set H : ℝ := C₈ * L
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2arg_gt1 : 1 < 2 + 1 / (ℓ * (r : ℝ)) := by
    have : 0 < 1 / (ℓ * (r : ℝ)) := by positivity
    linarith
  have hlogL_pos : 0 < Real.log (2 + 1 / (ℓ * (r : ℝ))) := Real.log_pos h2arg_gt1
  have hL_ge1 : 1 ≤ L := by dsimp [L]; linarith
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have hC₈_pos : 0 < C₈ := lt_of_lt_of_le (by norm_num) hC₈_40
  have hH_ge40 : 40 ≤ H := by
    dsimp [H]
    calc (40 : ℝ) = 40 * 1 := (mul_one 40).symm
      _ ≤ C₈ * L := mul_le_mul hC₈_40 hL_ge1 zero_le_one hC₈_pos.le
  have hH_pos : 0 < H := lt_of_lt_of_le (by norm_num) hH_ge40
  set R₀ : ℝ := H * (r : ℝ) / 4
  have hR₀_ge10r : 10 * (r : ℝ) ≤ R₀ := by dsimp [R₀]; nlinarith
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le (by positivity) hR₀_ge10r
  set α : ℝ := H * (r : ℝ) * ℓ / 16
  have hα_pos : 0 < α := by dsimp [α]; positivity
  set F : Finset (Fin n) :=
    Finset.univ.filter (fun j : Fin n => R₀ ≤ (supDist x (z j) : ℝ))
  -- Assign each `j : Fin n` its dyadic shell index `m` around `x` relative to `R₀`.
  let shellOf : Fin n → ℕ := fun j =>
    if h : 1 ≤ (supDist x (z j) : ℝ) / R₀ then (exists_dyadic_bracket h).choose else 0
  have hshell_spec : ∀ j ∈ F,
      (2 : ℝ) ^ (shellOf j) * R₀ ≤ (supDist x (z j) : ℝ) ∧
      (supDist x (z j) : ℝ) < (2 : ℝ) ^ (shellOf j + 1) * R₀ := by
    intro j hj
    have hge : R₀ ≤ (supDist x (z j) : ℝ) := (Finset.mem_filter.mp hj).2
    have h1 : 1 ≤ (supDist x (z j) : ℝ) / R₀ := (one_le_div hR₀_pos).mpr hge
    have hspec := (exists_dyadic_bracket h1).choose_spec
    have heq : shellOf j = (exists_dyadic_bracket h1).choose := by
      dsimp only [shellOf]
      split_ifs
      rfl
    rw [heq]
    exact ⟨(le_div_iff₀ hR₀_pos).mp hspec.1, (div_lt_iff₀ hR₀_pos).mp hspec.2⟩
  -- Bound the inner patch sum for each `j ∈ F` in terms of `m = shellOf j`.
  have hinner : ∀ j ∈ F,
      ∑ y ∈ closedCube (z j) (4 * r), π j y * truncPair β x y ≤
        criticalA r * (24 * C_inv / ((2 : ℝ) ^ (shellOf j) * H)) *
          Real.exp (-((2 : ℝ) ^ (shellOf j) * α)) := by
    intro j hj
    set m := shellOf j
    obtain ⟨hdist_lo, _⟩ := hshell_spec j hj
    have h1m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have hdist_10r_real : 10 * (r : ℝ) ≤ (supDist x (z j) : ℝ) := by
      calc 10 * (r : ℝ) ≤ R₀ := hR₀_ge10r
        _ = 1 * R₀ := (one_mul R₀).symm
        _ ≤ (2 : ℝ) ^ m * R₀ := mul_le_mul_of_nonneg_right h1m hR₀_pos.le
        _ ≤ (supDist x (z j) : ℝ) := hdist_lo
    have hdist_10r : 10 * r ≤ supDist x (z j) := by exact_mod_cast hdist_10r_real
    have hdist_pos : (0 : ℝ) < (supDist x (z j) : ℝ) :=
      lt_of_lt_of_le (by positivity) hdist_10r_real
    have hpt : ∀ y ∈ closedCube (z j) (4 * r),
        π j y * truncPair β x y ≤
          π j y * (criticalA r * (24 * C_inv / ((2 : ℝ) ^ m * H)) *
            Real.exp (-((2 : ℝ) ^ m * α))) := by
      intro y hy
      refine mul_le_mul_of_nonneg_left ?_ (hπ0 j y)
      have hy_cube : supNorm (y - z j) ≤ 4 * r := (mem_closedCube_iff _ _ _).mp hy
      have htri : supDist x (z j) ≤ supNorm (y - x) + supNorm (y - z j) :=
        supNorm_triangle x y (z j)
      have h2r_yx : 2 * r ≤ supNorm (y - x) := by omega
      have hhalf_yx : supDist x (z j) ≤ 2 * supNorm (y - x) := by omega
      have hyx_pos : (0 : ℝ) < (supNorm (y - x) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hyx_ge : (supDist x (z j) : ℝ) / 2 ≤ (supNorm (y - x) : ℝ) := by
        have hcast : (supDist x (z j) : ℝ) ≤ 2 * (supNorm (y - x) : ℝ) := by
          exact_mod_cast hhalf_yx
        linarith
      have hrat1 : (r : ℝ) / (supNorm (y - x) : ℝ) ≤ 8 / ((2 : ℝ) ^ m * H) := by
        have h1 : ((2 : ℝ) ^ m * H / 8) * (r : ℝ) ≤ (supNorm (y - x) : ℝ) := by
          have : ((2 : ℝ) ^ m * H / 8) * (r : ℝ) = ((2 : ℝ) ^ m * R₀) / 2 := by
            dsimp [R₀]; ring
          rw [this]
          linarith
        rw [div_le_div_iff₀ hyx_pos (by positivity)]
        nlinarith
      have hexp1 : Real.exp (-((supNorm (y - x) : ℝ) / 2 * ℓ)) ≤
          Real.exp (-((2 : ℝ) ^ m * α)) := by
        apply Real.exp_le_exp.mpr
        have h1 : (2 : ℝ) ^ m * α ≤ (supNorm (y - x) : ℝ) / 2 * ℓ := by
          have heq : (2 : ℝ) ^ m * α = (((2 : ℝ) ^ m * R₀) / 4) * ℓ := by
            dsimp [α, R₀]; ring
          rw [heq]
          have : ((2 : ℝ) ^ m * R₀) / 4 ≤ (supNorm (y - x) : ℝ) / 2 := by linarith
          exact mul_le_mul_of_nonneg_right this hℓ.le
        linarith
      calc truncPair β x y
          ≤ 3 * C_inv * ((r : ℝ) / (supNorm (y - x) : ℝ)) * criticalA r *
              Real.exp (-((supNorm (y - x) : ℝ) / 2 * ℓ)) := hT x y h2r_yx
        _ ≤ 3 * C_inv * (8 / ((2 : ℝ) ^ m * H)) * criticalA r *
              Real.exp (-((2 : ℝ) ^ m * α)) := by
            refine mul_le_mul ?_ hexp1 (Real.exp_pos _).le (by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hrat1 (by positivity)) hAr.le
        _ = criticalA r * (24 * C_inv / ((2 : ℝ) ^ m * H)) *
              Real.exp (-((2 : ℝ) ^ m * α)) := by ring
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_mul, hπ1 j, one_mul]
  -- Group `j ∈ F` by dyadic shell `m ∈ M_set := F.image shellOf`.
  set M_set : Finset ℕ := F.image shellOf
  have hgroup : ∑ j ∈ F, ∑ y ∈ closedCube (z j) (4 * r), π j y * truncPair β x y ≤
      ∑ m ∈ M_set,
        criticalA r * (48 * C₀ * C_inv / H) * Real.exp (-((2 : ℝ) ^ m * α)) := by
    refine (Finset.sum_le_sum hinner).trans ?_
    rw [Finset.sum_comp
      (fun m : ℕ => criticalA r * (24 * C_inv / ((2 : ℝ) ^ m * H)) *
        Real.exp (-((2 : ℝ) ^ m * α))) shellOf]
    refine Finset.sum_le_sum fun m _ => ?_
    -- Count how many `j ∈ F` have `shellOf j = m`.
    let R_m : ℕ := ⌊(2 : ℝ) ^ (m + 1) * R₀⌋₊
    have h1_le_Rm : 1 ≤ R_m := by
      apply Nat.le_floor
      have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
        rw [pow_succ']; have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num); linarith
      have : (1 : ℝ) ≤ 10 * (r : ℝ) := by nlinarith [show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr1]
      push_cast; nlinarith
    have hcard_sub : (F.filter (fun j => shellOf j = m)).card ≤
        (Finset.univ.filter fun i : Fin n => z i ∈ closedCube x R_m).card := by
      refine Finset.card_le_card fun j hj => ?_
      obtain ⟨hjF, hjm⟩ := Finset.mem_filter.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      rw [mem_closedCube_iff, supNorm_sub_comm]
      have hlt := (hshell_spec j hjF).2
      rw [hjm] at hlt
      exact Nat.le_floor hlt.le
    have hcard_ub : ((F.filter (fun j => shellOf j = m)).card : ℝ) ≤
        2 * C₀ * (2 : ℝ) ^ m := by
      have hsp := hsparse.2 R_m x h1_le_Rm
      have hRm_le : (R_m : ℝ) ≤ (2 : ℝ) ^ (m + 1) * R₀ := Nat.floor_le (by positivity)
      have hdiv_le : (R_m : ℝ) / (H * (r : ℝ)) ≤ (2 : ℝ) ^ m / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have : ((2 : ℝ) ^ m / 2) * (H * (r : ℝ)) = (2 : ℝ) ^ (m + 1) * R₀ := by
          dsimp [R₀]; rw [pow_succ']; ring
        linarith
      have h1m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      calc ((F.filter (fun j => shellOf j = m)).card : ℝ)
          ≤ ((Finset.univ.filter fun i : Fin n => z i ∈ closedCube x R_m).card : ℝ) :=
            Nat.cast_le.mpr hcard_sub
        _ ≤ C₀ * (1 + (R_m : ℝ) / (H * (r : ℝ))) := hsp
        _ ≤ C₀ * (1 + (2 : ℝ) ^ m / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hC₀.le
        _ ≤ 2 * C₀ * (2 : ℝ) ^ m := by nlinarith
    rw [nsmul_eq_mul]
    calc ((F.filter (fun j => shellOf j = m)).card : ℝ) *
          (criticalA r * (24 * C_inv / ((2 : ℝ) ^ m * H)) * Real.exp (-((2 : ℝ) ^ m * α)))
        ≤ (2 * C₀ * (2 : ℝ) ^ m) *
          (criticalA r * (24 * C_inv / ((2 : ℝ) ^ m * H)) * Real.exp (-((2 : ℝ) ^ m * α))) :=
          mul_le_mul_of_nonneg_right hcard_ub (by positivity)
      _ = criticalA r * (48 * C₀ * C_inv / H) * Real.exp (-((2 : ℝ) ^ m * α)) := by
          have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
          field_simp [h2m_ne, hH_pos.ne']
          ring
  -- Bound `∑ m ∈ M_set, Real.exp (-((2 : ℝ) ^ m * α)) ≤ 4 * L` by splitting into head and tail.
  have hM_sum : ∑ m ∈ M_set, Real.exp (-((2 : ℝ) ^ m * α)) ≤ 4 * L := by
    let M_head := M_set.filter (fun m => (2 : ℝ) ^ m * α < 1)
    let M_tail := M_set.filter (fun m => ¬ ((2 : ℝ) ^ m * α < 1))
    have hsplit : ∑ m ∈ M_set, Real.exp (-((2 : ℝ) ^ m * α)) =
        (∑ m ∈ M_head, Real.exp (-((2 : ℝ) ^ m * α))) +
        (∑ m ∈ M_tail, Real.exp (-((2 : ℝ) ^ m * α))) :=
      (Finset.sum_filter_add_sum_filter_not M_set (fun m => (2 : ℝ) ^ m * α < 1) _).symm
    -- Head: at most `2 * L` indices `m`, each term `≤ 1`.
    have hhead_le : ∑ m ∈ M_head, Real.exp (-((2 : ℝ) ^ m * α)) ≤ 2 * L := by
      let B_top : ℕ := ⌊2 * Real.log (2 + 1 / (ℓ * (r : ℝ)))⌋₊
      have hsub_range : M_head ⊆ Finset.range (B_top + 1) := by
        intro m hm
        have hm_lt : (2 : ℝ) ^ m * α < 1 := (Finset.mem_filter.mp hm).2
        have h2m_lt_inv : (2 : ℝ) ^ m < 1 / α := (lt_div_iff₀ hα_pos).mpr hm_lt
        have hα_ge : ℓ * (r : ℝ) ≤ α := by
          dsimp [α]
          nlinarith [mul_pos hℓ hr_pos]
        have hinv_le : 1 / α ≤ 1 / (ℓ * (r : ℝ)) :=
          div_le_div_of_nonneg_left zero_le_one (mul_pos hℓ hr_pos) hα_ge
        have h2m_lt_arg : (2 : ℝ) ^ m < 2 + 1 / (ℓ * (r : ℝ)) := by linarith
        have hlog_lt : Real.log ((2 : ℝ) ^ m) < Real.log (2 + 1 / (ℓ * (r : ℝ))) :=
          Real.log_lt_log (by positivity) h2m_lt_arg
        rw [Real.log_pow] at hlog_lt
        have hm_lt_2log : (m : ℝ) < 2 * Real.log (2 + 1 / (ℓ * (r : ℝ))) := by
          have := mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg m)
          linarith
        have hm_le_B : m ≤ B_top := Nat.le_floor hm_lt_2log.le
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le_B)
      have hterm_le1 : ∀ m ∈ M_head, Real.exp (-((2 : ℝ) ^ m * α)) ≤ 1 := fun m _ =>
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have hB_le : (B_top : ℝ) ≤ 2 * Real.log (2 + 1 / (ℓ * (r : ℝ))) :=
        Nat.floor_le (by positivity)
      calc ∑ m ∈ M_head, Real.exp (-((2 : ℝ) ^ m * α))
          ≤ ∑ _m ∈ M_head, (1 : ℝ) := Finset.sum_le_sum hterm_le1
        _ = (M_head.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ((Finset.range (B_top + 1)).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hsub_range)
        _ = (B_top : ℝ) + 1 := by rw [Finset.card_range]; push_cast; ring
        _ ≤ 2 * L := by dsimp [L]; linarith
    -- Tail: geometric decay `(1 / 2) ^ (m - m₀)` summing to `≤ 2 ≤ 2 * L`.
    have htail_le : ∑ m ∈ M_tail, Real.exp (-((2 : ℝ) ^ m * α)) ≤ 2 * L := by
      by_cases hne : M_tail.Nonempty
      · let m₀ : ℕ := M_tail.min' hne
        let m₁ : ℕ := M_tail.max' hne
        have hm₀_mem : m₀ ∈ M_tail := Finset.min'_mem M_tail hne
        have hm₀_ge1 : 1 ≤ (2 : ℝ) ^ m₀ * α := not_lt.mp (Finset.mem_filter.mp hm₀_mem).2
        have hexp_neg1 : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
          rw [Real.exp_neg]
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by
            have := Real.add_one_le_exp (1 : ℝ); linarith
          calc (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
            _ = (1 / 2 : ℝ) := by norm_num
        have htail_term : ∀ m ∈ M_tail,
            Real.exp (-((2 : ℝ) ^ m * α)) ≤ (1 / 2 : ℝ) ^ (m - m₀) := by
          intro m hm
          have hm_ge : m₀ ≤ m := Finset.min'_le M_tail m hm
          have hm_eq : m = (m - m₀) + m₀ := (Nat.sub_add_cancel hm_ge).symm
          have h2pow : (m - m₀ : ℕ) + 1 ≤ (2 : ℝ) ^ m * α := by
            calc ((m - m₀ : ℕ) : ℝ) + 1
                ≤ (2 : ℝ) ^ (m - m₀) := nat_add_one_le_two_pow (m - m₀)
              _ = (2 : ℝ) ^ (m - m₀) * 1 := (mul_one _).symm
              _ ≤ (2 : ℝ) ^ (m - m₀) * ((2 : ℝ) ^ m₀ * α) :=
                  mul_le_mul_of_nonneg_left hm₀_ge1 (by positivity)
              _ = (2 : ℝ) ^ m * α := by
                  conv_rhs => rw [hm_eq, pow_add]
                  ring
          have hk_le : ((m - m₀ : ℕ) : ℝ) ≤ (2 : ℝ) ^ m * α := by linarith
          calc Real.exp (-((2 : ℝ) ^ m * α))
              ≤ Real.exp (-((m - m₀ : ℕ) : ℝ)) := Real.exp_le_exp.mpr (by linarith)
            _ = (Real.exp (-1)) ^ (m - m₀) := by
                rw [← Real.exp_nat_mul]
                ring_nf
            _ ≤ (1 / 2 : ℝ) ^ (m - m₀) :=
                pow_le_pow_left₀ (Real.exp_pos _).le hexp_neg1 (m - m₀)
        have hinj : Set.InjOn (fun m : ℕ => m - m₀) (M_tail : Set ℕ) := by
          intro a ha b hb hab
          dsimp only at hab
          have ha0 : m₀ ≤ a := Finset.min'_le M_tail a (Finset.mem_coe.mp ha)
          have hb0 : m₀ ≤ b := Finset.min'_le M_tail b (Finset.mem_coe.mp hb)
          omega
        have himg_sub : M_tail.image (fun m : ℕ => m - m₀) ⊆ Finset.range (m₁ - m₀ + 1) := by
          intro k hk
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
          have hm1 : m ≤ m₁ := Finset.le_max' M_tail m hm
          exact Finset.mem_range.mpr (by omega)
        calc ∑ m ∈ M_tail, Real.exp (-((2 : ℝ) ^ m * α))
            ≤ ∑ m ∈ M_tail, (1 / 2 : ℝ) ^ (m - m₀) := Finset.sum_le_sum htail_term
          _ = ∑ k ∈ M_tail.image (fun m : ℕ => m - m₀), (1 / 2 : ℝ) ^ k :=
              (Finset.sum_image hinj).symm
          _ ≤ ∑ k ∈ Finset.range (m₁ - m₀ + 1), (1 / 2 : ℝ) ^ k :=
              Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => by positivity)
          _ ≤ 2 := sum_half_pow_le_two _
          _ ≤ 2 * L := by linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        positivity
    linarith
  calc ∑ j ∈ F, ∑ y ∈ closedCube (z j) (4 * r), π j y * truncPair β x y
      ≤ ∑ m ∈ M_set,
          criticalA r * (48 * C₀ * C_inv / H) * Real.exp (-((2 : ℝ) ^ m * α)) := hgroup
    _ = criticalA r * (48 * C₀ * C_inv / H) *
          ∑ m ∈ M_set, Real.exp (-((2 : ℝ) ^ m * α)) := (Finset.mul_sum _ _ _).symm
    _ ≤ criticalA r * (48 * C₀ * C_inv / H) * (4 * L) :=
        mul_le_mul_of_nonneg_left hM_sum (by positivity)
    _ = criticalA r * (192 * C₀ * C_inv / C₈) := by
        dsimp [H]
        field_simp [hC₈_pos.ne', hL_pos.ne']
        ring
    _ ≤ criticalA r * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one hC₈_pos).mpr hC₈_big) hAr.le
    _ = criticalA r := mul_one _

/-- Scale comparison between `firstExcessScale β δ` and `⌊c₁ * firstExcessScale β δ⌋₊`
for `0 < c₁ ≤ 1`. -/
private lemma scale_compare_le_one {Δ E δ c₁ : ℝ}
    (h : Stage1PublishedInputs Δ E δ) (hc₁0 : 0 < c₁) (hc₁1 : c₁ ≤ 1) (r₀ : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      let N := firstExcessScale β δ
      let r := ⌊c₁ * (N : ℝ)⌋₊
      r₀ ≤ r ∧
      1 ≤ r ∧
      r ≤ N ∧
      (c₁ / 2) * (N : ℝ) ≤ (r : ℝ) ∧
      criticalA N ≤ K * criticalA r ∧
      criticalA r ≤ K * criticalA N := by
  have hΔ1 := h.critical.delta_gt
  have hΔ2 := h.critical.delta_lt
  obtain ⟨c_A, C_A, hc_A, hC_A, -, hR⟩ := h.critical.critical_pair_bounds
    ((1 + 2 * Δ) / 2) ((2 * Δ + 3 / 2) / 2)
    (by linarith) (by linarith) (by linarith) (by linarith)
  let p : ℝ := (2 * Δ + 3 / 2) / 2
  have hp0 : 0 ≤ p := by dsimp [p]; linarith
  let L : ℝ := 2 / c₁
  have hL0 : 0 < L := div_pos two_pos hc₁0
  let K : ℝ := 1 / c_A + C_A * L ^ p
  have hK_pos : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK_pos, ?_⟩
  let N_min : ℝ := max 1 ((max (r₀ : ℝ) 2) / c₁)
  filter_upwards [h.upstream.firstExcess_atTop.eventually_ge_atTop N_min] with β hβ
  set N := firstExcessScale β δ
  set r := ⌊c₁ * (N : ℝ)⌋₊
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := (le_max_left _ _).trans hβ
  have hN_min2 : (max (r₀ : ℝ) 2) / c₁ ≤ (N : ℝ) := (le_max_right _ _).trans hβ
  have hcN_max : max (r₀ : ℝ) 2 ≤ c₁ * (N : ℝ) := by
    have := (div_le_iff₀ hc₁0).mp hN_min2
    linarith
  have hr_ge_r₀ : r₀ ≤ r := Nat.le_floor ((le_max_left _ _).trans hcN_max)
  have hcN_ge2 : (2 : ℝ) ≤ c₁ * (N : ℝ) := (le_max_right _ _).trans hcN_max
  have hr1 : 1 ≤ r := Nat.le_floor (by norm_num; linarith)
  have hr_le_cN : (r : ℝ) ≤ c₁ * (N : ℝ) := Nat.floor_le (by positivity)
  have hr_le_N_real : (r : ℝ) ≤ (N : ℝ) :=
    hr_le_cN.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) N])
  have hr_le_N : r ≤ N := by exact_mod_cast hr_le_N_real
  have hr_lt : c₁ * (N : ℝ) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  have hr_half : (c₁ / 2) * (N : ℝ) ≤ (r : ℝ) := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrat_le : (N : ℝ) / (r : ℝ) ≤ L := by
    dsimp [L]
    rw [div_le_div_iff₀ hr_pos hc₁0]
    linarith
  have hge1 : (1 : ℝ) ≤ (N : ℝ) / (r : ℝ) := (one_le_div hr_pos).mpr hr_le_N_real
  have hpow_lo : (1 : ℝ) ≤ ((N : ℝ) / (r : ℝ)) ^ ((1 + 2 * Δ) / 2) :=
    Real.one_le_rpow hge1 (by linarith)
  have hpow_hi : ((N : ℝ) / (r : ℝ)) ^ p ≤ L ^ p :=
    Real.rpow_le_rpow (by positivity) hrat_le hp0
  have hAN_pos : 0 < criticalA N := h.critical.criticalA_pos N
  have hAr_pos : 0 < criticalA r := h.critical.criticalA_pos r
  have hc_le : c_A ≤ criticalA r / criticalA N :=
    (le_mul_of_one_le_right hc_A.le hpow_lo).trans (hR r N hr1 hr_le_N).1
  have hC_ge : criticalA r / criticalA N ≤ C_A * L ^ p :=
    (hR r N hr1 hr_le_N).2.trans (mul_le_mul_of_nonneg_left hpow_hi hC_A.le)
  have hAN_ub : criticalA N ≤ K * criticalA r := by
    have h1 : c_A * criticalA N ≤ criticalA r := (le_div_iff₀ hAN_pos).mp hc_le
    have h2 : criticalA N ≤ (1 / c_A) * criticalA r := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hc_A]; linarith
    have hK1 : 1 / c_A ≤ K := le_add_of_nonneg_right (by positivity)
    exact h2.trans (mul_le_mul_of_nonneg_right hK1 hAr_pos.le)
  have hAr_ub : criticalA r ≤ K * criticalA N := by
    have h1 : criticalA r ≤ (C_A * L ^ p) * criticalA N := (div_le_iff₀ hAN_pos).mp hC_ge
    have hK2 : C_A * L ^ p ≤ K := le_add_of_nonneg_left (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_right hK2 hAN_pos.le)
  exact ⟨hr_ge_r₀, hr1, hr_le_N, hr_half, hAN_ub, hAr_ub⟩

/-- Exponential upper bound along the coordinate axis implies lower bound on `pureCorrLengthInv`. -/
private lemma rate_le_pureCorrLengthInv {β C_gap γ_rate ℓ : ℝ}
    (hC_gap : 0 < C_gap)
    (hlim : Tendsto (fun k : ℕ => -Real.log (truncPair β 0 (axisPoint k)) / (k : ℝ))
      atTop (𝓝 ℓ))
    (hℓ : 0 < ℓ)
    (htrunc_nn : ∀ k : ℕ, 0 ≤ truncPair β 0 (axisPoint k))
    (htrunc_ub : ∀ k : ℕ, truncPair β 0 (axisPoint k) ≤ C_gap * Real.exp (-(γ_rate * (k : ℝ)))) :
    γ_rate ≤ ℓ := by
  have hev_pos : ∀ᶠ k : ℕ in atTop,
      ℓ / 2 < -Real.log (truncPair β 0 (axisPoint k)) / (k : ℝ) :=
    hlim.eventually (Ioi_mem_nhds (half_lt_self hℓ))
  have hev_bound : ∀ᶠ k : ℕ in atTop,
      γ_rate - Real.log C_gap * ((k : ℝ))⁻¹ ≤
        -Real.log (truncPair β 0 (axisPoint k)) / (k : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hev_pos] with k hk1 hgt
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hT_pos : 0 < truncPair β 0 (axisPoint k) := by
      rcases eq_or_lt_of_le (htrunc_nn k) with heq | hlt
      · exfalso
        rw [← heq, Real.log_zero, neg_zero, zero_div] at hgt
        linarith
      · exact hlt
    have hlog_le : Real.log (truncPair β 0 (axisPoint k)) ≤
        Real.log C_gap - γ_rate * (k : ℝ) := by
      have h1 := Real.log_le_log hT_pos (htrunc_ub k)
      rw [Real.log_mul hC_gap.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
      linarith
    have hneg_ge : γ_rate * (k : ℝ) - Real.log C_gap ≤
        -Real.log (truncPair β 0 (axisPoint k)) := by linarith
    calc γ_rate - Real.log C_gap * ((k : ℝ))⁻¹
        = (γ_rate * (k : ℝ) - Real.log C_gap) / (k : ℝ) := by
            field_simp [hk_pos.ne']
      _ ≤ -Real.log (truncPair β 0 (axisPoint k)) / (k : ℝ) :=
          div_le_div_of_nonneg_right hneg_ge hk_pos.le
  have hlim_lhs : Tendsto (fun k : ℕ => γ_rate - Real.log C_gap * ((k : ℝ))⁻¹)
      atTop (𝓝 γ_rate) := by
    have hinv : Tendsto (fun k : ℕ => ((k : ℝ))⁻¹) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
    have hsub := (tendsto_const_nhds (x := γ_rate)).sub
      ((tendsto_const_nhds (x := Real.log C_gap)).mul hinv)
    simpa using hsub
  exact le_of_tendsto_of_tendsto hlim_lhs hlim hev_bound

/-- **Theorem B.8 (`tilt:gap`, public v3)** proved completely from **Theorem A.8 (`order:main`)**,
**Proposition B.6 (`cap:gap`)**, and **Proposition B.7 (`tilt:main`)** using
`RealAnalysisTools.bootstrap_log_le` and `Sec3Assembly.laplace_decay_of_positive_measure`. -/
theorem tilt_gap_of_prop_B6_B7 {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hOrder : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        c * criticalA (firstExcessScale β δ) ≤ spontMag β ^ 2 ∧
        spontMag β ^ 2 ≤ C * criticalA (firstExcessScale β δ))
    -- Proposition B.6 (`cap:gap`):
    (hPropB6 : ∃ c₁ C₀ c₂ C_gap c_gap : ℝ, ∃ r₀ : ℕ,
      0 < c₁ ∧ 0 < C₀ ∧ 0 < c₂ ∧ 0 < C_gap ∧ 0 < c_gap ∧ 1 ≤ r₀ ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        ∀ (r : ℕ), r₀ ≤ r → (r : ℝ) ≤ c₁ * (firstExcessScale β δ : ℝ) →
        ∀ (H u c₅ C' : ℝ), 1 ≤ H → 0 ≤ u → 0 < c₅ → c₅ ≤ 1 → 1 ≤ C' →
          HasSparseTiltDecay β r H C₀ c₂ u c₅ C' →
          ∀ x : Site,
            0 ≤ truncPair β 0 x ∧
            truncPair β 0 x ≤ C_gap * C' * Real.exp (-(c_gap * c₅ / H * ((supNorm x : ℝ) / (r : ℝ)))))
    -- Proposition B.7 (`tilt:main`):
    (hPropB7 : ∀ (c₁_in : ℝ), 0 < c₁_in →
      ∀ (δ' a C₃ C₄ κ : ℝ), 0 < δ' → δ' ≤ 1 / 2 → 1 ≤ a → a < 2 → 1 ≤ C₃ → 1 ≤ C₄ → 0 < κ →
        ∃ H₁ ubar : ℝ, 1 ≤ H₁ ∧ 0 < ubar ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            let r := ⌊c₁_in * (firstExcessScale β δ : ℝ)⌋₊
            let t := β - criticalCoupling
            ∀ (H u₀ : ℝ), H₁ ≤ H → 0 < u₀ → u₀ ≤ ubar →
              let u := u₀ * (criticalA r) ^ (-(1 / 2 : ℝ))
              ∀ (n : ℕ) (z : Fin n → Site) (π : Fin n → Site → ℝ),
                IsAdmissiblePatchFamily β r a C₃ C₄ H z π →
                Real.log (plusExpect β (fun σ =>
                  Real.exp (-(u * ∑ i : Fin n, ∑ x ∈ closedCube (z i) (4 * r), π i x * spin (σ x))))) ≤
                  -(u * (n : ℝ) * (2 * spontMag (β - δ' * t) - spontMag β)) + κ * u₀ * (n : ℝ)) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧
      ∀ (δ' : ℝ), 0 < δ' → δ' ≤ 1 / 2 →
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            IsGoodTemp δ' β →
            ∀ x : Site, ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊ ≤ supNorm x →
              0 ≤ truncPair β 0 x ∧
              truncPair β 0 x ≤
                C * criticalA (firstExcessScale β δ) *
                  Real.exp (-(c * (supNorm x : ℝ) / (firstExcessScale β δ : ℝ))) := by
  obtain ⟨c₁_B6, C₀, c₂, C_gap, c_gap, r₀, hc₁_B6, hC₀, hc₂, hC_gap, hc_gap, _hr₀, hB6_ev⟩ :=
    hPropB6
  -- Choose capacity scale factor `c₁ ∈ (0, 1]` before `δ'`.
  let c₁ : ℝ := min c₁_B6 1
  have hc₁0 : 0 < c₁ := lt_min hc₁_B6 zero_lt_one
  have hc₁1 : c₁ ≤ 1 := min_le_right _ _
  have hc₁_le_B6 : c₁ ≤ c₁_B6 := min_le_left _ _
  refine ⟨c₁, hc₁0, hc₁1, ?_⟩
  intro δ' hδ'0 hδ'1
  obtain ⟨c_ord, _C_ord, hc_ord, _, hord_ev⟩ := hOrder
  obtain ⟨C_inv, hC_inv, hinv_ev⟩ := h.lowtemp_decay_inv_dist
  obtain ⟨K_A, hK_A, hscale_ev⟩ := scale_compare_le_one h hc₁0 hc₁1 r₀
  -- Fixed constants for Prop B.7 and the log-bootstrap.
  let c_m : ℝ := √(c_ord / K_A)
  have hc_m : 0 < c_m := Real.sqrt_pos.mpr (div_pos hc_ord hK_A)
  let C₃ : ℝ := max 1 (2 / c₂)
  let C₄ : ℝ := max 1 (2 * C₀)
  have hC₃ : 1 ≤ C₃ := le_max_left _ _
  have hC₄ : 1 ≤ C₄ := le_max_left _ _
  obtain ⟨H₁, ubar, hH₁, hubar, hB7_ev⟩ :=
    hPropB7 c₁ hc₁0 δ' 1 C₃ C₄ (c_m / 6) hδ'0 hδ'1 le_rfl one_lt_two hC₃ hC₄ (by positivity)
  let u₀ : ℝ := min ubar (6 / c_m)
  have hu₀_pos : 0 < u₀ := lt_min hubar (div_pos (by norm_num) hc_m)
  have hu₀_le_ubar : u₀ ≤ ubar := min_le_left _ _
  let c₅ : ℝ := (c_m / 6) * u₀
  have hc₅_pos : 0 < c₅ := by dsimp [c₅]; positivity
  have hc₅_le1 : c₅ ≤ 1 := by
    dsimp [c₅]
    have h1 : u₀ ≤ 6 / c_m := min_le_right _ _
    calc (c_m / 6) * u₀ ≤ (c_m / 6) * (6 / c_m) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 := by field_simp [hc_m.ne']
  let C₈ : ℝ := max (max H₁ 40) (192 * C₀ * C_inv)
  have hC₈_H₁ : H₁ ≤ C₈ := (le_max_left _ _).trans (le_max_left _ _)
  have hC₈_40 : 40 ≤ C₈ := (le_max_right _ _).trans (le_max_left _ _)
  have hC₈_big : 192 * C₀ * C_inv ≤ C₈ := le_max_right _ _
  have hC₈_pos : 0 < C₈ := lt_of_lt_of_le (by norm_num) hC₈_40
  let C_boot : ℝ := C₈ / (c_gap * c₅)
  have hC_boot : 0 < C_boot := div_pos hC₈_pos (mul_pos hc_gap hc₅_pos)
  obtain ⟨K_boot, hK_boot, hboot⟩ := RealAnalysisTools.bootstrap_log_le hC_boot
  let c_out : ℝ := 1 / K_boot
  let C_out : ℝ := C_inv * K_A * Real.exp (1 / K_boot)
  refine ⟨c_out, C_out, div_pos one_pos hK_boot, by dsimp [C_out]; positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hB6_ev, hB7_ev, hord_ev, hinv_ev, hscale_ev,
    h.upstream.lowtemp_laplace, h.upstream.plus_trans_inv, h.upstream.truncPair_nonneg] with
    β hβ hB6 hB7 hord hinv hsc hlap htrans htrunc_nn hgood
  have hβ_gt : criticalCoupling < β := hβ
  set N := firstExcessScale β δ
  set r := ⌊c₁ * (N : ℝ)⌋₊
  obtain ⟨hr_r₀, hr1, hrN, _hr_half, hAN_le_KAr, hAr_le_KAN⟩ := hsc
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hAr_pos : 0 < criticalA r := h.critical.criticalA_pos r
  have hAN_pos : 0 < criticalA N := h.critical.criticalA_pos N
  have hdcgr := h.upstream.dcgr_corr_length β hβ_gt
  set ℓ := pureCorrLengthInv β
  have hℓ_pos : 0 < ℓ := hdcgr.2
  -- Step 1: Mixed power-exponential decay of `truncPair β`.
  have hT_mixed : ∀ u v : Site, 2 * r ≤ supNorm (v - u) →
      truncPair β u v ≤
        3 * C_inv * ((r : ℝ) / (supNorm (v - u) : ℝ)) * criticalA r *
          Real.exp (-((supNorm (v - u) : ℝ) / 2 * ℓ)) :=
    fun u v huv => mixed_truncPair_decay hr1 hrN hℓ_pos hC_inv hAr_pos htrans hlap hinv huv
  -- Step 2: Set `L = 1 + log(2 + 1 / (ℓ r))` and `H = C₈ * L`, verify `HasSparseTiltDecay`.
  let X_xi : ℝ := 1 / (ℓ * (r : ℝ))
  have hX_pos : 0 < X_xi := by dsimp [X_xi]; positivity
  let L : ℝ := 1 + Real.log (2 + X_xi)
  have hL_ge1 : 1 ≤ L := by
    have : 0 < Real.log (2 + X_xi) := Real.log_pos (by linarith)
    dsimp [L]; linarith
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  let H : ℝ := C₈ * L
  have hH_ge_H₁ : H₁ ≤ H := by
    dsimp [H]
    calc H₁ = H₁ * 1 := (mul_one H₁).symm
      _ ≤ C₈ * L := mul_le_mul hC₈_H₁ hL_ge1 zero_le_one hC₈_pos.le
  have hH_ge1 : 1 ≤ H := hH₁.trans hH_ge_H₁
  let u : ℝ := u₀ * (criticalA r) ^ (-(1 / 2 : ℝ))
  have hu_nn : 0 ≤ u := by dsimp [u]; positivity
  -- Lower bound `m(β) ≥ c_m * A_r^{1/2}` and good-temperature magnetization gap.
  have hm_ge_cm : c_m ≤ (criticalA r) ^ (-(1 / 2 : ℝ)) * spontMag β := by
    have hm_nn : 0 ≤ spontMag β := h.upstream.mag_nonneg β hβ_gt
    have hsq : c_m ^ 2 * criticalA r ≤ spontMag β ^ 2 := by
      dsimp [c_m]
      rw [Real.sq_sqrt (by positivity)]
      have h1 : (c_ord / K_A) * criticalA r ≤ c_ord * criticalA N := by
        calc (c_ord / K_A) * criticalA r
            ≤ (c_ord / K_A) * (K_A * criticalA N) :=
              mul_le_mul_of_nonneg_left hAr_le_KAN (by positivity)
          _ = c_ord * criticalA N := by field_simp [hK_A.ne']
      exact h1.trans hord.1
    have h1 : c_m * √(criticalA r) ≤ spontMag β := by
      rw [← Real.sqrt_sq hm_nn, ← Real.sqrt_sq (by positivity : 0 ≤ c_m * √(criticalA r))]
      apply Real.sqrt_le_sqrt
      rw [mul_pow, Real.sq_sqrt hAr_pos.le]
      exact hsq
    have hrpow_inv : (criticalA r) ^ (-(1 / 2 : ℝ)) = (√(criticalA r))⁻¹ := by
      rw [Real.rpow_neg hAr_pos.le, Real.sqrt_eq_rpow]
    rw [hrpow_inv]
    have hsqrt_pos : 0 < √(criticalA r) := Real.sqrt_pos.mpr hAr_pos
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hsqrt_pos.le)
    have hcancel : (√(criticalA r))⁻¹ * (c_m * √(criticalA r)) = c_m := by
      field_simp [hsqrt_pos.ne']
    rwa [hcancel] at h2
  have hsparse_decay : HasSparseTiltDecay β r H C₀ c₂ u c₅ 1 := by
    intro n z π hsparse hpatch
    have hadm : IsAdmissiblePatchFamily β r 1 C₃ C₄ H z π := by
      refine ⟨?_, ?_, hsparse.1, ?_⟩
      · intro i
        obtain ⟨h1, h2, h3, h4⟩ := hpatch i
        refine ⟨h1, h2, h3, h4.trans ?_⟩
        exact mul_le_mul_of_nonneg_right (le_max_right 1 (2 / c₂)) hAr_pos.le
      · intro R y hrR
        have h1R : 1 ≤ R := hr1.trans hrR
        have hsp := hsparse.2 R y h1R
        have hRr_ge1 : (1 : ℝ) ≤ (R : ℝ) / (r : ℝ) :=
          (one_le_div hr_pos).mpr (Nat.cast_le.mpr hrR)
        have hHR_le : (R : ℝ) / (H * (r : ℝ)) ≤ (R : ℝ) / (r : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg R) hr_pos
            (le_mul_of_one_le_left hr_pos.le hH_ge1)
        have hsum_le : 1 + (R : ℝ) / (H * (r : ℝ)) ≤ 2 * ((R : ℝ) / (r : ℝ)) := by
          linarith only [hRr_ge1, hHR_le]
        calc ((Finset.univ.filter fun i : Fin n => z i ∈ closedCube y R).card : ℝ)
            ≤ C₀ * (1 + (R : ℝ) / (H * (r : ℝ))) := hsp
          _ ≤ (2 * C₀) * ((R : ℝ) / (r : ℝ)) := by
              calc C₀ * (1 + (R : ℝ) / (H * (r : ℝ)))
                  ≤ C₀ * (2 * ((R : ℝ) / (r : ℝ))) :=
                    mul_le_mul_of_nonneg_left hsum_le hC₀.le
                _ = (2 * C₀) * ((R : ℝ) / (r : ℝ)) := by ring
          _ ≤ C₄ * ((R : ℝ) / (r : ℝ)) :=
              mul_le_mul_of_nonneg_right (le_max_right 1 (2 * C₀)) (by positivity)
          _ = C₄ * ((R : ℝ) / (r : ℝ)) ^ (1 : ℝ) := by rw [Real.rpow_one]
      · intro x_pt
        exact sparse_cov_sum_le hr1 hℓ_pos hC₀ hC_inv hAr_pos hC₈_40 hC₈_big z π hsparse
          (fun i => (hpatch i).1) (fun i => (hpatch i).2.2.1) hT_mixed x_pt
    have hlog_tilt := hB7 H u₀ hH_ge_H₁ hu₀_pos hu₀_le_ubar n z π hadm
    have hgood_gap : (1 / 3 : ℝ) * spontMag β ≤
        2 * spontMag (β - δ' * (β - criticalCoupling)) - spontMag β := by
      unfold IsGoodTemp at hgood
      linarith
    have hlin_ub : -(u * (n : ℝ) * (2 * spontMag (β - δ' * (β - criticalCoupling)) - spontMag β)) +
        (c_m / 6) * u₀ * (n : ℝ) ≤ -(c₅ * (n : ℝ)) := by
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hu_m : u₀ * c_m ≤ u * spontMag β := by
        dsimp [u]
        calc u₀ * c_m
            ≤ u₀ * ((criticalA r) ^ (-(1 / 2 : ℝ)) * spontMag β) :=
              mul_le_mul_of_nonneg_left hm_ge_cm hu₀_pos.le
          _ = u₀ * (criticalA r) ^ (-(1 / 2 : ℝ)) * spontMag β := by ring
      have h1 : (u₀ * c_m / 3) * (n : ℝ) ≤
          u * (n : ℝ) * (2 * spontMag (β - δ' * (β - criticalCoupling)) - spontMag β) := by
        have hstep1 : u * ((1 / 3 : ℝ) * spontMag β) ≤
            u * (2 * spontMag (β - δ' * (β - criticalCoupling)) - spontMag β) :=
          mul_le_mul_of_nonneg_left hgood_gap hu_nn
        have hstep2 : u₀ * c_m / 3 ≤
            u * (2 * spontMag (β - δ' * (β - criticalCoupling)) - spontMag β) := by
          linarith
        have hstep3 := mul_le_mul_of_nonneg_right hstep2 hn_nn
        linarith
      dsimp [c₅]
      linarith
    have hexp_tilt := le_exp_of_log_le (hlog_tilt.trans hlin_ub)
    simpa only [one_mul] using hexp_tilt
  -- Step 3: Prop B.6 gives exponential decay rate `c_gap * c₅ / (H r)`, bootstrapping `1 / (ℓ r) ≤ K_boot`.
  have hr_le_B6 : (r : ℝ) ≤ c₁_B6 * (N : ℝ) :=
    (Nat.floor_le (by positivity)).trans
      (mul_le_mul_of_nonneg_right hc₁_le_B6 (Nat.cast_nonneg N))
  have hgap_all := hB6 r hr_r₀ hr_le_B6 H u c₅ 1 hH_ge1 hu_nn hc₅_pos hc₅_le1 le_rfl hsparse_decay
  let γ_rate : ℝ := c_gap * c₅ / (H * (r : ℝ))
  have hrate_le : γ_rate ≤ ℓ := by
    refine rate_le_pureCorrLengthInv hC_gap hdcgr.1 hℓ_pos
      (fun k => (hgap_all (axisPoint k)).1) (fun k => ?_)
    have hk := (hgap_all (axisPoint k)).2
    rw [supNorm_axisPoint, mul_one] at hk
    have harg : c_gap * c₅ / H * ((k : ℝ) / (r : ℝ)) = γ_rate * (k : ℝ) := by
      dsimp [γ_rate]
      have hH_ne : H ≠ 0 := (lt_of_lt_of_le zero_lt_one hH_ge1).ne'
      field_simp [hH_ne, hr_pos.ne']
    rwa [harg] at hk
  have hX_boot_ineq : X_xi ≤ C_boot * (1 + Real.log (2 + X_xi)) := by
    have hH_pos : 0 < H * (r : ℝ) := mul_pos (lt_of_lt_of_le zero_lt_one hH_ge1) hr_pos
    have h1 : c_gap * c₅ ≤ ℓ * (H * (r : ℝ)) := (div_le_iff₀ hH_pos).mp hrate_le
    have h2 : c_gap * c₅ * X_xi ≤ C₈ * L := by
      dsimp [X_xi, H] at h1 ⊢
      have hcancel : ℓ * (C₈ * L * (r : ℝ)) * (1 / (ℓ * (r : ℝ))) = C₈ * L := by
        field_simp [hℓ_pos.ne', hr_pos.ne']
      have h3 := mul_le_mul_of_nonneg_right h1 hX_pos.le
      rwa [hcancel] at h3
    dsimp [C_boot, L] at h2 ⊢
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hc_gap hc₅_pos)]
    linarith
  have hX_le_K : X_xi ≤ K_boot := hboot X_xi hX_pos hX_boot_ineq
  have hℓ_lb : 1 / (K_boot * (r : ℝ)) ≤ ℓ := by
    dsimp [X_xi] at hX_le_K
    rw [div_le_iff₀ (mul_pos hK_boot hr_pos)]
    have h1 := (div_le_iff₀ (mul_pos hℓ_pos hr_pos)).mp hX_le_K
    linarith
  -- Final Laplace bound at `k₀ = r` for all `x` with `r ≤ supNorm x`.
  intro x hx_ge_r
  refine ⟨htrunc_nn 0 x, ?_⟩
  set k := supNorm x
  have hk1 : 1 ≤ k := hr1.trans hx_ge_r
  obtain ⟨⟨μ₀, hμ_fin, hμ_supp, hμ_eq⟩, haxis_ub⟩ := hlap
  have : IsFiniteMeasure μ₀ := hμ_fin
  have hlap_r : truncPair β 0 (axisPoint k) ≤
      truncPair β 0 (axisPoint r) * Real.exp (-((k - r : ℕ) : ℝ) * ℓ) := by
    rw [hμ_eq k hk1, hμ_eq r hr1]
    exact Sec3Assembly.laplace_decay_of_positive_measure hμ_supp hr1 hx_ge_r
  have hTr_ub : truncPair β 0 (axisPoint r) ≤ C_inv * K_A * criticalA N := by
    have hsup_r : supNorm (axisPoint r) = r := supNorm_axisPoint r
    have h1 := hinv r (axisPoint r) hr1 hrN (by rw [hsup_r])
    rw [hsup_r] at h1
    have hcancel : C_inv * (r : ℝ) * criticalA r / (r : ℝ) = C_inv * criticalA r := by
      field_simp [hr_pos.ne']
    rw [hcancel] at h1
    calc truncPair β 0 (axisPoint r)
        ≤ C_inv * criticalA r := h1
      _ ≤ C_inv * (K_A * criticalA N) := mul_le_mul_of_nonneg_left hAr_le_KAN hC_inv.le
      _ = C_inv * K_A * criticalA N := by ring
  have hexp_final : Real.exp (-((k - r : ℕ) : ℝ) * ℓ) ≤
      Real.exp (1 / K_boot) * Real.exp (-(c_out * (k : ℝ) / (N : ℝ))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsub_cast : ((k - r : ℕ) : ℝ) = (k : ℝ) - (r : ℝ) := Nat.cast_sub hx_ge_r
    have hsub_nn : 0 ≤ (k : ℝ) - (r : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hx_ge_r)
    have h1 : ((k : ℝ) - (r : ℝ)) / (K_boot * (r : ℝ)) ≤ ((k - r : ℕ) : ℝ) * ℓ := by
      rw [hsub_cast]
      calc ((k : ℝ) - (r : ℝ)) / (K_boot * (r : ℝ))
          = ((k : ℝ) - (r : ℝ)) * (1 / (K_boot * (r : ℝ))) := by ring
        _ ≤ ((k : ℝ) - (r : ℝ)) * ℓ := mul_le_mul_of_nonneg_left hℓ_lb hsub_nn
    have h2 : (k : ℝ) / (K_boot * (N : ℝ)) ≤ (k : ℝ) / (K_boot * (r : ℝ)) := by
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg k) (mul_pos hK_boot hr_pos)
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hrN) hK_boot.le
    have h3 : ((k : ℝ) - (r : ℝ)) / (K_boot * (r : ℝ)) =
        (k : ℝ) / (K_boot * (r : ℝ)) - 1 / K_boot := by
      field_simp [hK_boot.ne', hr_pos.ne']
    have h4 : c_out * (k : ℝ) / (N : ℝ) = (k : ℝ) / (K_boot * (N : ℝ)) := by
      dsimp [c_out]; ring
    linarith
  calc truncPair β 0 x
      ≤ truncPair β 0 (axisPoint k) := haxis_ub x
    _ ≤ truncPair β 0 (axisPoint r) * Real.exp (-((k - r : ℕ) : ℝ) * ℓ) := hlap_r
    _ ≤ (C_inv * K_A * criticalA N) *
          (Real.exp (1 / K_boot) * Real.exp (-(c_out * (k : ℝ) / (N : ℝ)))) :=
        mul_le_mul hTr_ub hexp_final (Real.exp_pos _).le (by positivity)
    _ = C_out * criticalA N * Real.exp (-(c_out * (k : ℝ) / (N : ℝ))) := by
        dsimp [C_out]; ring

end IsingOrderedGap.TiltGapAssembly
