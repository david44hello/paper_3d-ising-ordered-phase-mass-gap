-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Defs.Core
public import IsingOrderedGap.Defs.Inputs
public import IsingOrderedGap.Proofs.TiltGapAssembly
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Appendix B.3 Core Deductions: Lemma B.10, Proposition B.7 (from B.10), and Theorem B.9 (`tilt:many`)

Proves the pure analytical/combinatorial deductions of version 3 Appendix B.3:
1. `lem_B_10_of_B_11_B_12`: proves **Lemma B.10 (`tilt:response-lemma`)** from **Lemma B.11 (`tilt:shell`)**
   and **Lemma B.12 (`tilt:rays`)** by choosing first `ϑ`, then `H₀`, then `ubar`.
2. `prop_B_7_of_lem_B_10`: proves **Proposition B.7 (`tilt:main`)** from **Lemma B.10** and the
   positive-tilt upper bound `φ_β(u) ≤ u n m(β) + C₃ u₀² n` (from GHS + `(B.5)`).
3. `thm_B_9_many_patches`: proves **Theorem B.9 (`tilt:many`)** from **Proposition B.7 (`tilt:main`)**
   and **Theorem B.8 (`tilt:gap`)** via greedy graph coloring into `q ≤ ⌊C₄ H^a⌋₊ + 1` separated
   subfamilies, Hölder's inequality for `⟨e^{-u X}⟩^+_β`, and Markov's inequality!
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingOrderedGap.AppBTiltCore

/-! ### Private helpers: coloring, lattice distances -/

/-- Greedy coloring with the symmetry hypothesis that `greedy_coloring_fin` lacks. -/
private theorem greedy_symm {n D : ℕ} (conflict : Fin n → Fin n → Prop)
    (hsymm : ∀ i j : Fin n, conflict i j → conflict j i)
    (hdeg : ∀ (i : Fin n) (s : Finset (Fin n)),
      (∀ j ∈ s, j ≠ i ∧ conflict i j) → s.card ≤ D) :
    ∃ col : Fin n → Fin (D + 1), ∀ i j : Fin n, i ≠ j → conflict i j → col i ≠ col j := by
  classical
  have key : ∀ S : Finset (Fin n), ∃ col : Fin n → Fin (D + 1),
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → conflict i j → col i ≠ col j := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert a S ha ih =>
      obtain ⟨col, hcol⟩ := ih
      have hN : (S.filter (fun j => j ≠ a ∧ conflict a j)).card ≤ D :=
        hdeg a _ (fun j hj => (Finset.mem_filter.mp hj).2)
      have hlt : ((S.filter (fun j => j ≠ a ∧ conflict a j)).image col).card
          < (Finset.univ : Finset (Fin (D + 1))).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact Nat.lt_succ_of_le (Finset.card_image_le.trans hN)
      obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hc' : ∀ j ∈ S, j ≠ a → conflict a j → col j ≠ c := by
        intro j hj hja hconf hEq
        exact hc (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hja, hconf⟩, hEq⟩)
      refine ⟨Function.update col a c, ?_⟩
      intro i hi j hj hij hconf
      by_cases hia : i = a
      · have hja : j ≠ a := fun h => hij (hia.trans h.symm)
        have hjS : j ∈ S := (Finset.mem_insert.mp hj).resolve_left hja
        have hconf' : conflict a j := by rw [← hia]; exact hconf
        rw [hia, Function.update_self, Function.update_of_ne hja]
        exact (hc' j hjS hja hconf').symm
      · have hiS : i ∈ S := (Finset.mem_insert.mp hi).resolve_left hia
        by_cases hja : j = a
        · have hconf' : conflict a i := by rw [← hja]; exact hsymm _ _ hconf
          rw [hja, Function.update_self, Function.update_of_ne hia]
          exact hc' i hiS hia hconf'
        · have hjS : j ∈ S := (Finset.mem_insert.mp hj).resolve_left hja
          rw [Function.update_of_ne hia, Function.update_of_ne hja]
          exact hcol i hiS j hjS hij hconf
  obtain ⟨col, hcol⟩ := key Finset.univ
  exact ⟨col, fun i j hij hc => hcol i (Finset.mem_univ i) j (Finset.mem_univ j) hij hc⟩

private theorem natAbs_le_supNorm (x : Site) (i : Fin 3) : (x i).natAbs ≤ supNorm x := by
  unfold supNorm
  exact Finset.le_sup (f := fun i : Fin 3 => (x i).natAbs) (Finset.mem_univ i)

private theorem supNorm_le_iff (x : Site) (m : ℕ) :
    supNorm x ≤ m ↔ ∀ i : Fin 3, (x i).natAbs ≤ m := by
  constructor
  · intro h i
    exact (natAbs_le_supNorm x i).trans h
  · intro h
    unfold supNorm
    exact Finset.sup_le (fun i _ => h i)

private theorem mem_closedCube_iff (z y : Site) (R : ℕ) :
    y ∈ closedCube z R ↔ supNorm (y - z) ≤ R := by
  rw [supNorm_le_iff]
  unfold closedCube
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  rw [Finset.mem_Icc, Pi.sub_apply]
  omega

private theorem supNorm_triangle (x y z : Site) :
    supNorm (x - z) ≤ supNorm (y - x) + supNorm (y - z) := by
  rw [supNorm_le_iff]
  intro i
  have h1 := natAbs_le_supNorm (y - x) i
  have h2 := natAbs_le_supNorm (y - z) i
  rw [Pi.sub_apply] at h1 h2 ⊢
  omega

private theorem supNorm_sub_comm (x y : Site) : supNorm (x - y) = supNorm (y - x) := by
  apply le_antisymm
  · rw [supNorm_le_iff]
    intro i
    have h1 := natAbs_le_supNorm (y - x) i
    rw [Pi.sub_apply] at h1 ⊢
    omega
  · rw [supNorm_le_iff]
    intro i
    have h1 := natAbs_le_supNorm (x - y) i
    rw [Pi.sub_apply] at h1 ⊢
    omega

/-! ### Private helpers: the covariance sum `(B.5)` -/

private theorem exists_shell_tail (K : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ k₀ : ℕ, ∀ t : Finset ℕ, (∀ k ∈ t, k₀ ≤ k) →
      ∑ k ∈ t, K * ((k : ℝ) + 1) ^ 2 * Real.exp (-b * ((k : ℝ) + 1)) ≤ 1 := by
  have h0 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * Real.exp (-b * (n : ℝ))) :=
    Real.summable_pow_mul_exp_neg_nat_mul 2 hb
  have h1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-b * ((n + 1 : ℕ) : ℝ))) :=
    (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ 2 * Real.exp (-b * (n : ℝ))) 1).mpr h0
  have h2 : Summable (fun n : ℕ =>
      K * (((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-b * ((n + 1 : ℕ) : ℝ)))) := h1.mul_left K
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp h2 1 one_pos
  refine ⟨s.sup id + 1, fun t ht => ?_⟩
  have hd : Disjoint t s := by
    rw [Finset.disjoint_left]
    intro k hkt hks
    have h3 : s.sup id + 1 ≤ k := ht k hkt
    have h4 : k ≤ s.sup id := Finset.le_sup (f := id) hks
    omega
  have h5 := hs t hd
  rw [Real.norm_eq_abs] at h5
  have h6 := (le_abs_self _).trans h5.le
  refine le_trans (le_of_eq ?_) h6
  refine Finset.sum_congr rfl fun k _ => ?_
  show K * ((k : ℝ) + 1) ^ 2 * Real.exp (-b * ((k : ℝ) + 1)) =
    K * (((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-b * ((k + 1 : ℕ) : ℝ)))
  rw [Nat.cast_add, Nat.cast_one]
  ring

/-- The covariance sum bound `(B.5)` from the growth bound `(B.4)` and exponential decay. -/
private theorem cov_sum_le {β : ℝ} {r n k₀ : ℕ} {a C₄ K b H Ar : ℝ}
    (hr : 1 ≤ r) (ha2 : a ≤ 2) (hC₄ : 0 ≤ C₄) (hK : 0 ≤ K) (hb : 0 < b)
    (hAr : 0 ≤ Ar)
    (htail : ∀ t : Finset ℕ, (∀ k ∈ t, k₀ ≤ k) →
      ∑ k ∈ t, (C₄ * K) * ((k : ℝ) + 1) ^ 2 * Real.exp (-b * ((k : ℝ) + 1)) ≤ 1)
    (hH : 4 * ((k₀ : ℝ) + 8) ≤ H)
    (hT : ∀ x y : Site, r ≤ supNorm (y - x) →
      truncPair β x y ≤ K * Ar * Real.exp (-b * (2 * (supNorm (y - x) : ℝ) / (r : ℝ) + 1)))
    (z : Fin n → Site) (π : Fin n → Site → ℝ)
    (hπ0 : ∀ (i : Fin n) (x : Site), 0 ≤ π i x)
    (hπ1 : ∀ i : Fin n, ∑ x ∈ closedCube (z i) (4 * r), π i x = 1)
    (hgrow : ∀ (R : ℕ) (y : Site), r ≤ R →
      ((Finset.univ.filter fun i : Fin n => z i ∈ closedCube y R).card : ℝ) ≤
        C₄ * ((R : ℝ) / (r : ℝ)) ^ a)
    (x : Site) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n => H * (r : ℝ) / 4 ≤ (supDist x (z j) : ℝ)),
      ∑ y ∈ closedCube (z j) (4 * r), π j y * truncPair β x y ≤ Ar := by
  have hrpos : 0 < r := hr
  have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hrpos
  have hexp : ∀ A B : ℝ, B ≤ A → Real.exp (-b * (A + 1)) ≤ Real.exp (-b * (B + 1)) := by
    intro A B hAB
    have h1 := mul_le_mul_of_nonneg_left hAB hb.le
    exact Real.exp_le_exp.mpr (by linarith)
  -- far patches
  have hfar : ∀ j : Fin n, H * (r : ℝ) / 4 ≤ (supDist x (z j) : ℝ) →
      (k₀ + 8) * r ≤ supDist x (z j) := by
    intro j hj
    have h1 := mul_le_mul_of_nonneg_right hH hrR.le
    have h2 : ((k₀ : ℝ) + 8) * (r : ℝ) ≤ (supDist x (z j) : ℝ) := by linarith
    exact_mod_cast h2
  have hinner : ∀ j ∈ Finset.univ.filter
      (fun j : Fin n => H * (r : ℝ) / 4 ≤ (supDist x (z j) : ℝ)),
      ∑ y ∈ closedCube (z j) (4 * r), π j y * truncPair β x y ≤
        K * Ar * Real.exp (-b * (((supDist x (z j) / r : ℕ) : ℝ) + 1)) := by
    intro j hj
    have hd := hfar j (Finset.mem_filter.mp hj).2
    have hd8 : 8 * r ≤ supDist x (z j) :=
      (Nat.mul_le_mul_right r (Nat.le_add_left 8 k₀)).trans hd
    have hpt : ∀ y ∈ closedCube (z j) (4 * r), π j y * truncPair β x y ≤
        π j y * (K * Ar * Real.exp (-b * (((supDist x (z j) / r : ℕ) : ℝ) + 1))) := by
      intro y hy
      refine mul_le_mul_of_nonneg_left ?_ (hπ0 j y)
      have hy' : supNorm (y - z j) ≤ 4 * r := (mem_closedCube_iff _ _ _).mp hy
      have htri : supDist x (z j) ≤ supNorm (y - x) + supNorm (y - z j) :=
        supNorm_triangle x y (z j)
      have hrs : r ≤ supNorm (y - x) := by omega
      have h2s : supDist x (z j) ≤ 2 * supNorm (y - x) := by omega
      have hkk : ((supDist x (z j) / r : ℕ) : ℝ) ≤ 2 * (supNorm (y - x) : ℝ) / (r : ℝ) := by
        rw [le_div_iff₀ hrR]
        have h3 : supDist x (z j) / r * r ≤ 2 * supNorm (y - x) :=
          (Nat.div_mul_le_self _ _).trans h2s
        exact_mod_cast h3
      refine (hT x y hrs).trans ?_
      exact mul_le_mul_of_nonneg_left (hexp _ _ hkk) (mul_nonneg hK hAr)
    refine (Finset.sum_le_sum hpt).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, hπ1 j, one_mul]
  refine (Finset.sum_le_sum hinner).trans ?_
  -- group by integer shells
  refine (le_of_eq (Finset.sum_comp (fun k : ℕ => K * Ar * Real.exp (-b * ((k : ℝ) + 1)))
    (fun j : Fin n => supDist x (z j) / r))).trans ?_
  have hshell : ∀ k ∈ (Finset.univ.filter
      (fun j : Fin n => H * (r : ℝ) / 4 ≤ (supDist x (z j) : ℝ))).image
        (fun j : Fin n => supDist x (z j) / r),
      ((Finset.univ.filter
        (fun j : Fin n => H * (r : ℝ) / 4 ≤ (supDist x (z j) : ℝ))).filter
          (fun j : Fin n => supDist x (z j) / r = k)).card •
          (K * Ar * Real.exp (-b * ((k : ℝ) + 1))) ≤
        Ar * ((C₄ * K) * ((k : ℝ) + 1) ^ 2 * Real.exp (-b * ((k : ℝ) + 1))) := by
    intro k _
    have hsub : ((Finset.univ.filter
        (fun j : Fin n => H * (r : ℝ) / 4 ≤ (supDist x (z j) : ℝ))).filter
          (fun j : Fin n => supDist x (z j) / r = k)).card ≤
        (Finset.univ.filter fun i : Fin n => z i ∈ closedCube x ((k + 1) * r)).card := by
      refine Finset.card_le_card ?_
      intro j hj
      have hjk : supDist x (z j) / r = k := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      rw [mem_closedCube_iff, supNorm_sub_comm]
      have h1 : r * (supDist x (z j) / r) + supDist x (z j) % r = supDist x (z j) :=
        Nat.div_add_mod _ _
      have h2 : supDist x (z j) % r < r := Nat.mod_lt _ hrpos
      have h3 : (k + 1) * r = r * (supDist x (z j) / r) + r := by rw [hjk]; ring
      have h4 : supDist x (z j) ≤ (k + 1) * r := by
        rw [h3]
        omega
      exact h4
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      have := Nat.cast_nonneg (α := ℝ) k
      linarith
    have hcard : (((Finset.univ.filter
        (fun j : Fin n => H * (r : ℝ) / 4 ≤ (supDist x (z j) : ℝ))).filter
          (fun j : Fin n => supDist x (z j) / r = k)).card : ℝ) ≤
        C₄ * ((k : ℝ) + 1) ^ 2 := by
      have h1 := hgrow ((k + 1) * r) x (Nat.le_mul_of_pos_left r (Nat.succ_pos k))
      have h2 : (((k + 1) * r : ℕ) : ℝ) / (r : ℝ) = (k : ℝ) + 1 := by
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        exact mul_div_cancel_right₀ _ hrR.ne'
      rw [h2] at h1
      have h3 : ((k : ℝ) + 1) ^ a ≤ ((k : ℝ) + 1) ^ 2 := by
        have h4 := Real.rpow_le_rpow_of_exponent_le hk1 ha2
        rwa [Real.rpow_two] at h4
      exact (Nat.cast_le.mpr hsub).trans (h1.trans (mul_le_mul_of_nonneg_left h3 hC₄))
    rw [nsmul_eq_mul]
    have hF : 0 ≤ K * Ar * Real.exp (-b * ((k : ℝ) + 1)) :=
      mul_nonneg (mul_nonneg hK hAr) (Real.exp_pos _).le
    refine (mul_le_mul_of_nonneg_right hcard hF).trans (le_of_eq ?_)
    ring
  refine (Finset.sum_le_sum hshell).trans ?_
  rw [← Finset.mul_sum]
  have hge : ∀ k ∈ (Finset.univ.filter
      (fun j : Fin n => H * (r : ℝ) / 4 ≤ (supDist x (z j) : ℝ))).image
        (fun j : Fin n => supDist x (z j) / r), k₀ ≤ k := by
    intro k hk
    obtain ⟨j, hj, hjk⟩ := Finset.mem_image.mp hk
    have hd := hfar j (Finset.mem_filter.mp hj).2
    have h1 : k₀ + 8 ≤ supDist x (z j) / r := (Nat.le_div_iff_mul_le hrpos).mpr hd
    have h2 : supDist x (z j) / r = k := hjk
    rw [h2] at h1
    omega
  have ht := htail _ hge
  have h1 := mul_le_mul_of_nonneg_left ht hAr
  rwa [mul_one] at h1

/-! ### Private helpers: probability -/

private theorem integrable_exp_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L : Ω → ℝ} (hL : Measurable L) {B : ℝ} (hB : ∀ ω, L ω ≤ B) :
    Integrable (fun ω => Real.exp (L ω)) μ := by
  refine ⟨(Real.measurable_exp.comp hL).aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := Real.exp B) (Eventually.of_forall fun ω => ?_)⟩
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (hB ω)

/-- Replacement for the multi-factor Hölder inequality, by Jensen after normalization. -/
private theorem exp_avg_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {q : ℕ} (hq : 0 < q) (Y : Fin q → Ω → ℝ) (b : Fin q → ℝ)
    (hint : ∀ l, Integrable (fun ω => Real.exp (Y l ω)) μ)
    (hbd : ∀ l, ∫ ω, Real.exp (Y l ω) ∂μ ≤ Real.exp (b l)) :
    ∫ ω, Real.exp ((1 / (q : ℝ)) * ∑ l, Y l ω) ∂μ ≤
      Real.exp ((1 / (q : ℝ)) * ∑ l, b l) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hw : ∑ _l : Fin q, (1 / (q : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel hq0.ne'
  have hpt : ∀ ω, Real.exp ((1 / (q : ℝ)) * ∑ l, Y l ω) ≤
      Real.exp ((1 / (q : ℝ)) * ∑ l, b l) *
        ((1 / (q : ℝ)) * ∑ l, Real.exp (Y l ω) * Real.exp (-(b l))) := by
    intro ω
    have hJ := convexOn_exp.map_sum_le (t := (Finset.univ : Finset (Fin q)))
      (w := fun _ => 1 / (q : ℝ)) (p := fun l => Y l ω - b l)
      (fun _ _ => (one_div_pos.mpr hq0).le) hw (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at hJ
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib] at hJ
    have h1 : Real.exp ((1 / (q : ℝ)) * ∑ l, Y l ω) =
        Real.exp ((1 / (q : ℝ)) * ∑ l, b l) *
          Real.exp ((1 / (q : ℝ)) * (∑ l, Y l ω - ∑ l, b l)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h2 : ∑ l, Real.exp (Y l ω) * Real.exp (-(b l)) = ∑ l, Real.exp (Y l ω - b l) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Real.exp_add, sub_eq_add_neg]
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hJ (Real.exp_pos _).le
  have hint1 : ∀ l ∈ (Finset.univ : Finset (Fin q)),
      Integrable (fun ω => Real.exp (Y l ω) * Real.exp (-(b l))) μ :=
    fun l _ => (hint l).mul_const _
  have hint2 : Integrable (fun ω => Real.exp ((1 / (q : ℝ)) * ∑ l, b l) *
      ((1 / (q : ℝ)) * ∑ l, Real.exp (Y l ω) * Real.exp (-(b l)))) μ :=
    ((integrable_finsetSum _ hint1).const_mul _).const_mul _
  have hmono : ∫ ω, Real.exp ((1 / (q : ℝ)) * ∑ l, Y l ω) ∂μ ≤
      ∫ ω, Real.exp ((1 / (q : ℝ)) * ∑ l, b l) *
        ((1 / (q : ℝ)) * ∑ l, Real.exp (Y l ω) * Real.exp (-(b l))) ∂μ :=
    integral_mono_of_nonneg (Eventually.of_forall fun ω => (Real.exp_pos _).le) hint2
      (Eventually.of_forall hpt)
  refine hmono.trans ?_
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ hint1]
  have hle : ∑ l, ∫ ω, Real.exp (Y l ω) * Real.exp (-(b l)) ∂μ ≤ ∑ _l : Fin q, (1 : ℝ) := by
    refine Finset.sum_le_sum fun l _ => ?_
    rw [integral_mul_const]
    refine (mul_le_mul_of_nonneg_right (hbd l) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hle2 : (1 / (q : ℝ)) * ∑ l, ∫ ω, Real.exp (Y l ω) * Real.exp (-(b l)) ∂μ ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hle (one_div_pos.mpr hq0).le).trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    simp only [mul_one]
    exact hw
  refine (mul_le_mul_of_nonneg_left hle2 (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [mul_one]

private theorem markov_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {u θ M : ℝ} (hu : 0 ≤ u)
    (hint : Integrable (fun ω => Real.exp (-(u * X ω))) μ)
    (hE : ∫ ω, Real.exp (-(u * X ω)) ∂μ ≤ Real.exp M) :
    μ.real {ω | X ω ≤ θ} ≤ Real.exp (u * θ + M) := by
  have hnn : 0 ≤ᵐ[μ] (fun ω => Real.exp (-(u * X ω))) :=
    Eventually.of_forall fun ω => (Real.exp_pos _).le
  have h1 := mul_meas_ge_le_integral_of_nonneg hnn hint (Real.exp (-(u * θ)))
  have hsub : {ω | X ω ≤ θ} ⊆ {ω | Real.exp (-(u * θ)) ≤ Real.exp (-(u * X ω))} := by
    intro ω hω
    have hω' : X ω ≤ θ := hω
    have h2 := mul_le_mul_of_nonneg_left hω' hu
    exact Real.exp_le_exp.mpr (neg_le_neg h2)
  have h3 : μ.real {ω | X ω ≤ θ} ≤
      μ.real {ω | Real.exp (-(u * θ)) ≤ Real.exp (-(u * X ω))} :=
    measureReal_mono hsub (measure_ne_top μ _)
  have h4 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h3
    (Real.exp_pos (-(u * θ))).le).trans (h1.trans hE)) (Real.exp_pos (u * θ)).le
  rwa [← mul_assoc, ← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h4
/-! ### Private helpers: patch sums and color classes -/

/-- Weighted spin sum over the patches with index in `S`. -/
private noncomputable def patchSum (r : ℕ) {n : ℕ} (z : Fin n → Site) (π : Fin n → Site → ℝ)
    (S : Finset (Fin n)) (σ : Site → Bool) : ℝ :=
  ∑ i ∈ S, ∑ x ∈ closedCube (z i) (4 * r), π i x * spin (σ x)

private theorem abs_spin_le (b : Bool) : |spin b| ≤ 1 := by
  cases b <;> simp [spin]

private theorem measurable_patchSum (r : ℕ) {n : ℕ} (z : Fin n → Site) (π : Fin n → Site → ℝ)
    (S : Finset (Fin n)) : Measurable (patchSum r z π S) := by
  show Measurable (fun σ : Site → Bool =>
    ∑ i ∈ S, ∑ x ∈ closedCube (z i) (4 * r), π i x * spin (σ x))
  refine Finset.measurable_sum S fun i _ => Finset.measurable_sum _ fun x _ => ?_
  have h1 : Measurable (fun σ : Site → Bool => spin (σ x)) :=
    (measurable_of_countable spin).comp (measurable_pi_apply x)
  exact h1.const_mul _

private theorem abs_patchSum_le (r : ℕ) {n : ℕ} (z : Fin n → Site) (π : Fin n → Site → ℝ)
    (S : Finset (Fin n)) (σ : Site → Bool) :
    |patchSum r z π S σ| ≤ ∑ i ∈ S, ∑ x ∈ closedCube (z i) (4 * r), |π i x| := by
  unfold patchSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_spin_le _)

private theorem integrable_exp_patchSum (μ : Measure (Site → Bool)) [IsProbabilityMeasure μ]
    (r : ℕ) {n : ℕ} (z : Fin n → Site) (π : Fin n → Site → ℝ) (S : Finset (Fin n)) (U : ℝ) :
    Integrable (fun σ => Real.exp (-(U * patchSum r z π S σ))) μ := by
  refine integrable_exp_of_le ((measurable_patchSum r z π S).const_mul U).neg
    (B := |U| * ∑ i ∈ S, ∑ x ∈ closedCube (z i) (4 * r), |π i x|) fun σ => ?_
  refine (neg_le_abs _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_patchSum_le r z π S σ) (abs_nonneg U)

private theorem exists_reindex {n : ℕ} (S : Finset (Fin n)) :
    ∃ e : Fin S.card → Fin n, Function.Injective e ∧ (∀ k, e k ∈ S) ∧
      ∀ g : Fin n → ℝ, ∑ k, g (e k) = ∑ i ∈ S, g i := by
  refine ⟨fun k => (S.equivFin.symm k : Fin n), ?_, fun k => (S.equivFin.symm k).2, fun g => ?_⟩
  · intro k k' h
    exact S.equivFin.symm.injective (Subtype.ext h)
  · have h1 : ∑ k, g (S.equivFin.symm k : Fin n) = ∑ i : S, g (i : Fin n) :=
      Equiv.sum_comp S.equivFin.symm (fun i : S => g (i : Fin n))
    exact h1.trans (Finset.sum_coe_sort S g)

/-- Proposition B.7 applied to one color class `S`. -/
private theorem class_bound {β a C₃ C₄ H U M₀ K b : ℝ} {r k₀ n : ℕ}
    (hr : 1 ≤ r) (ha2 : a ≤ 2) (hC₄ : 0 ≤ C₄) (hK : 0 ≤ K) (hb : 0 < b)
    (hAr : 0 ≤ criticalA r)
    (htail : ∀ t : Finset ℕ, (∀ k ∈ t, k₀ ≤ k) →
      ∑ k ∈ t, (C₄ * K) * ((k : ℝ) + 1) ^ 2 * Real.exp (-b * ((k : ℝ) + 1)) ≤ 1)
    (hH : 4 * ((k₀ : ℝ) + 8) ≤ H)
    (hT : ∀ x y : Site, r ≤ supNorm (y - x) →
      truncPair β x y ≤
        K * criticalA r * Real.exp (-b * (2 * (supNorm (y - x) : ℝ) / (r : ℝ) + 1)))
    (hP : ∀ (m : ℕ) (z : Fin m → Site) (π : Fin m → Site → ℝ),
      TiltGapAssembly.IsAdmissiblePatchFamily β r a C₃ C₄ H z π →
      Real.log (plusExpect β (fun σ =>
        Real.exp (-(U * ∑ i : Fin m, ∑ x ∈ closedCube (z i) (4 * r), π i x * spin (σ x))))) ≤
        (m : ℝ) * M₀)
    (z : Fin n → Site) (π : Fin n → Site → ℝ)
    (hpatch : ∀ i : Fin n, (∀ x : Site, 0 ≤ π i x) ∧
      (∀ x : Site, x ∉ closedCube (z i) (4 * r) → π i x = 0) ∧
      (∑ x ∈ closedCube (z i) (4 * r), π i x = 1) ∧
      (∑ x ∈ closedCube (z i) (4 * r), ∑ y ∈ closedCube (z i) (4 * r),
        π i x * π i y * plusPair β x y ≤ C₃ * criticalA r))
    (hgrow : ∀ (R : ℕ) (y : Site), r ≤ R →
      ((Finset.univ.filter fun i : Fin n => z i ∈ closedCube y R).card : ℝ) ≤
        C₄ * ((R : ℝ) / (r : ℝ)) ^ a)
    (S : Finset (Fin n))
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → H * (r : ℝ) ≤ (supDist (z i) (z j) : ℝ)) :
    ∫ σ, Real.exp (-(U * patchSum r z π S σ)) ∂(plusState β : Measure (Site → Bool)) ≤
      Real.exp ((S.card : ℝ) * M₀) := by
  obtain ⟨e, hinj, hmem, hsum⟩ := exists_reindex S
  have hgrow' : ∀ (R : ℕ) (y : Site), r ≤ R →
      ((Finset.univ.filter fun k : Fin S.card => z (e k) ∈ closedCube y R).card : ℝ) ≤
        C₄ * ((R : ℝ) / (r : ℝ)) ^ a := by
    intro R y hR
    refine le_trans (Nat.cast_le.mpr ?_) (hgrow R y hR)
    refine Finset.card_le_card_of_injOn e ?_ hinj.injOn
    intro k hk
    have hk' := (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩)
  have hadm : TiltGapAssembly.IsAdmissiblePatchFamily β r a C₃ C₄ H
      (fun k => z (e k)) (fun k => π (e k)) := by
    refine ⟨fun k => hpatch (e k), hgrow', ?_, ?_⟩
    · intro i j hij
      exact hsep _ (hmem i) _ (hmem j) (hinj.ne hij)
    · intro x
      exact cov_sum_le hr ha2 hC₄ hK hb hAr htail hH hT (fun k => z (e k)) (fun k => π (e k))
        (fun k => (hpatch (e k)).1) (fun k => (hpatch (e k)).2.2.1) hgrow' x
  have h1 := hP S.card (fun k => z (e k)) (fun k => π (e k)) hadm
  have hfun : (fun σ : Site → Bool => Real.exp (-(U * ∑ k : Fin S.card,
      ∑ x ∈ closedCube (z (e k)) (4 * r), π (e k) x * spin (σ x)))) =
      fun σ => Real.exp (-(U * patchSum r z π S σ)) := by
    funext σ
    exact congrArg (fun t : ℝ => Real.exp (-(U * t)))
      (hsum (fun i => ∑ x ∈ closedCube (z i) (4 * r), π i x * spin (σ x)))
  have h3 : Real.log (plusExpect β (fun σ => Real.exp (-(U * patchSum r z π S σ)))) ≤
      (S.card : ℝ) * M₀ := by
    rw [← hfun]
    exact h1
  have hpos : 0 < ∫ σ, Real.exp (-(U * patchSum r z π S σ))
      ∂(plusState β : Measure (Site → Bool)) :=
    integral_exp_pos (integrable_exp_patchSum _ r z π S U)
  exact (Real.log_le_iff_le_exp hpos).mp h3

/-- Conclusion of Theorem B.9 at one fixed coupling. -/
private theorem core_fixed {β a C₃ C₄ H ubar cm mlo K b : ℝ} {r k₀ D n : ℕ}
    (hr : 1 ≤ r) (ha1 : 1 ≤ a) (ha2 : a < 2) (hC₄ : 1 ≤ C₄) (hK : 0 ≤ K) (hb : 0 < b)
    (hAr : 0 < criticalA r)
    (htail : ∀ t : Finset ℕ, (∀ k ∈ t, k₀ ≤ k) →
      ∑ k ∈ t, (C₄ * K) * ((k : ℝ) + 1) ^ 2 * Real.exp (-b * ((k : ℝ) + 1)) ≤ 1)
    (hH : 4 * ((k₀ : ℝ) + 8) ≤ H) (hH1 : 1 ≤ H)
    (hD : D = ⌊C₄ * H ^ a⌋₊)
    (hT : ∀ x y : Site, r ≤ supNorm (y - x) →
      truncPair β x y ≤
        K * criticalA r * Real.exp (-b * (2 * (supNorm (y - x) : ℝ) / (r : ℝ) + 1)))
    (hubar : 0 < ubar)
    (hmag : cm ≤ (criticalA r) ^ (-(1 / 2 : ℝ)) * spontMag β)
    (hlo : spontMag β ≤ (11 / 10 : ℝ) * mlo)
    (hP : ∀ (m : ℕ) (z : Fin m → Site) (π : Fin m → Site → ℝ),
      TiltGapAssembly.IsAdmissiblePatchFamily β r a C₃ C₄ H z π →
      Real.log (plusExpect β (fun σ =>
        Real.exp (-(ubar * (criticalA r) ^ (-(1 / 2 : ℝ)) *
          ∑ i : Fin m, ∑ x ∈ closedCube (z i) (4 * r), π i x * spin (σ x))))) ≤
        -(ubar * (criticalA r) ^ (-(1 / 2 : ℝ)) * (m : ℝ) * (2 * mlo - spontMag β)) +
          cm / 11 * ubar * (m : ℝ))
    (z : Fin n → Site) (π : Fin n → Site → ℝ)
    (hpatch : ∀ i : Fin n, (∀ x : Site, 0 ≤ π i x) ∧
      (∀ x : Site, x ∉ closedCube (z i) (4 * r) → π i x = 0) ∧
      (∑ x ∈ closedCube (z i) (4 * r), π i x = 1) ∧
      (∑ x ∈ closedCube (z i) (4 * r), ∑ y ∈ closedCube (z i) (4 * r),
        π i x * π i y * plusPair β x y ≤ C₃ * criticalA r))
    (hgrow : ∀ (R : ℕ) (y : Site), r ≤ R →
      ((Finset.univ.filter fun i : Fin n => z i ∈ closedCube y R).card : ℝ) ≤
        C₄ * ((R : ℝ) / (r : ℝ)) ^ a)
    (hcm : 0 < cm) :
    plusExpect β (fun σ => Real.exp (-(ubar / ((D + 1 : ℕ) : ℝ) *
        (criticalA r) ^ (-(1 / 2 : ℝ)) *
          ∑ i : Fin n, ∑ x ∈ closedCube (z i) (4 * r), π i x * spin (σ x)))) ≤
      Real.exp (-(5 / 22 * (cm * (ubar / ((D + 1 : ℕ) : ℝ))) * (n : ℝ))) ∧
    (plusState β : Measure (Site → Bool)).real {σ : Site → Bool |
        ∑ i : Fin n, ∑ x ∈ closedCube (z i) (4 * r), π i x * spin (σ x) ≤
          (1 / 2 : ℝ) * (n : ℝ) * spontMag β} ≤
      Real.exp (-(5 / 22 * (cm * (ubar / ((D + 1 : ℕ) : ℝ))) * (n : ℝ))) := by
  have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hH0 : (0 : ℝ) ≤ H := le_trans zero_le_one hH1
  have hC₄0 : (0 : ℝ) ≤ C₄ := le_trans zero_le_one hC₄
  have ha0 : (0 : ℝ) ≤ a := le_trans zero_le_one ha1
  have hHr : (0 : ℝ) ≤ H * (r : ℝ) := mul_nonneg hH0 hrR.le
  have hq0 : (0 : ℝ) < ((D + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos D)
  -- coloring
  obtain ⟨col, hcol⟩ : ∃ col : Fin n → Fin (D + 1), ∀ i j : Fin n, i ≠ j →
      ((supDist (z i) (z j) : ℝ) < H * (r : ℝ)) → col i ≠ col j := by
    refine greedy_symm (fun i j : Fin n => (supDist (z i) (z j) : ℝ) < H * (r : ℝ)) ?_ ?_
    · intro i j hij
      have h1 : supDist (z j) (z i) = supDist (z i) (z j) := supNorm_sub_comm (z j) (z i)
      show (supDist (z j) (z i) : ℝ) < H * (r : ℝ)
      rw [h1]
      exact hij
    · intro i s hs
      rw [hD]
      refine Nat.le_floor ?_
      have hrle : r ≤ ⌊H * (r : ℝ)⌋₊ := by
        refine Nat.le_floor ?_
        have h1 := mul_le_mul_of_nonneg_right hH1 hrR.le
        linarith
      have hsub : s.card ≤ (Finset.univ.filter fun j : Fin n =>
          z j ∈ closedCube (z i) ⌊H * (r : ℝ)⌋₊).card := by
        refine Finset.card_le_card fun j hj => ?_
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
        rw [mem_closedCube_iff, supNorm_sub_comm]
        have h1 : (supDist (z i) (z j) : ℝ) < H * (r : ℝ) := (hs j hj).2
        exact Nat.le_floor h1.le
      have h2 := hgrow ⌊H * (r : ℝ)⌋₊ (z i) hrle
      have h3 : ((⌊H * (r : ℝ)⌋₊ : ℕ) : ℝ) / (r : ℝ) ≤ H :=
        (div_le_iff₀ hrR).mpr (Nat.floor_le hHr)
      have h4 : (((⌊H * (r : ℝ)⌋₊ : ℕ) : ℝ) / (r : ℝ)) ^ a ≤ H ^ a :=
        Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) hrR.le) h3 ha0
      exact (Nat.cast_le.mpr hsub).trans (h2.trans (mul_le_mul_of_nonneg_left h4 hC₄0))
  -- abbreviations
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (criticalA r) ^ (-(1 / 2 : ℝ)) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact Real.rpow_pos_of_pos hAr _
  rw [← hs] at hmag hP ⊢
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ((D + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hq1 : 0 < q := by rw [hq]; exact hq0
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ,
      M₀ = -(ubar * s * (2 * mlo - spontMag β)) + cm / 11 * ubar := ⟨_, rfl⟩
  have hcls : ∀ l : Fin (D + 1),
      ∫ σ, Real.exp (-(ubar * s * patchSum r z π
        (Finset.univ.filter fun i : Fin n => col i = l) σ))
          ∂(plusState β : Measure (Site → Bool)) ≤
        Real.exp (((Finset.univ.filter fun i : Fin n => col i = l).card : ℝ) * M₀) := by
    intro l
    refine class_bound (C₃ := C₃) hr ha2.le hC₄0 hK hb hAr.le htail hH hT ?_ z π hpatch hgrow _ ?_
    · intro m z' π' hadm
      refine (hP m z' π' hadm).trans (le_of_eq ?_)
      rw [hM₀]; ring
    · intro i hi j hj hij
      refine not_lt.mp fun hlt => ?_
      have h1 := hcol i j hij hlt
      exact h1 (((Finset.mem_filter.mp hi).2).trans ((Finset.mem_filter.mp hj).2).symm)
  have havg : ∫ σ, Real.exp ((1 / ((D + 1 : ℕ) : ℝ)) * ∑ l : Fin (D + 1),
      -(ubar * s * patchSum r z π (Finset.univ.filter fun i : Fin n => col i = l) σ))
        ∂(plusState β : Measure (Site → Bool)) ≤
      Real.exp ((1 / ((D + 1 : ℕ) : ℝ)) * ∑ l : Fin (D + 1),
        ((Finset.univ.filter fun i : Fin n => col i = l).card : ℝ) * M₀) :=
    exp_avg_le (q := D + 1) (μ := (plusState β : Measure (Site → Bool))) (Nat.succ_pos D)
    (fun l σ => -(ubar * s * patchSum r z π (Finset.univ.filter fun i : Fin n => col i = l) σ))
    (fun l => ((Finset.univ.filter fun i : Fin n => col i = l).card : ℝ) * M₀)
    (fun l => integrable_exp_patchSum _ r z π _ (ubar * s)) hcls
  have hcard : ∑ l : Fin (D + 1), ((Finset.univ.filter fun i : Fin n => col i = l).card : ℝ) =
      (n : ℝ) := by
    have h1 : ∑ l : Fin (D + 1), ∑ _i ∈ Finset.univ.filter (fun i : Fin n => col i = l), (1 : ℝ) =
        ∑ _i : Fin n, (1 : ℝ) := Finset.sum_fiberwise _ _ _
    have h2 : ∑ _i : Fin n, (1 : ℝ) = (n : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [← h2, ← h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsumY : ∀ σ : Site → Bool, (1 / q) * ∑ l : Fin (D + 1),
      -(ubar * s * patchSum r z π (Finset.univ.filter fun i : Fin n => col i = l) σ) =
      -(ubar / q * s * patchSum r z π Finset.univ σ) := by
    intro σ
    have h1 : ∑ l : Fin (D + 1),
        patchSum r z π (Finset.univ.filter fun i : Fin n => col i = l) σ =
        patchSum r z π Finset.univ σ := by
      unfold patchSum
      exact Finset.sum_fiberwise _ _ _
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, h1]
    ring
  have hE : ∫ σ, Real.exp (-(ubar / q * s * patchSum r z π Finset.univ σ))
      ∂(plusState β : Measure (Site → Bool)) ≤ Real.exp ((n : ℝ) * M₀ / q) := by
    have h1 : (1 / q) * ∑ l : Fin (D + 1),
        ((Finset.univ.filter fun i : Fin n => col i = l).card : ℝ) * M₀ = (n : ℝ) * M₀ / q := by
      rw [← Finset.sum_mul, hcard]; ring
    rw [← hq, h1] at havg
    simp only [hsumY] at havg
    exact havg
  -- numerics
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = ubar / q := ⟨_, rfl⟩
  have hv0 : 0 < v := by rw [hv]; exact div_pos hubar hq1
  have hvm : v * cm ≤ v * (s * spontMag β) := mul_le_mul_of_nonneg_left hmag hv0.le
  have hvl : v * s * spontMag β ≤ v * s * ((11 / 10 : ℝ) * mlo) :=
    mul_le_mul_of_nonneg_left hlo (mul_pos hv0 hs0).le
  have hMeq : (n : ℝ) * M₀ / q =
      (-(v * s * (2 * mlo - spontMag β)) + cm / 11 * v) * (n : ℝ) := by
    rw [hM₀, hv]; ring
  have hvcm : 0 < v * cm := mul_pos hv0 hcm
  have hnum1 : (-(v * s * (2 * mlo - spontMag β)) + cm / 11 * v) * (n : ℝ) ≤
      -(5 / 22 * (cm * v) * (n : ℝ)) := by
    have h1 : -(v * s * (2 * mlo - spontMag β)) + cm / 11 * v ≤ -(5 / 22 * (cm * v)) := by
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hn
    linarith
  have hnum2 : v * s * ((1 / 2 : ℝ) * (n : ℝ) * spontMag β) +
      (-(v * s * (2 * mlo - spontMag β)) + cm / 11 * v) * (n : ℝ) ≤
      -(5 / 22 * (cm * v) * (n : ℝ)) := by
    have h1 : v * s * spontMag β / 2 + (-(v * s * (2 * mlo - spontMag β)) + cm / 11 * v) ≤
        -(5 / 22 * (cm * v)) := by
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hn
    linarith
  rw [← hq, ← hv]
  rw [← hv, hMeq] at hE
  refine ⟨hE.trans (Real.exp_le_exp.mpr hnum1), ?_⟩
  have hMk := markov_lower (θ := (1 / 2 : ℝ) * (n : ℝ) * spontMag β) (mul_pos hv0 hs0).le
    (integrable_exp_patchSum (plusState β : Measure (Site → Bool)) r z π Finset.univ (v * s)) hE
  exact hMk.trans (Real.exp_le_exp.mpr hnum2)
/-! ### Private helpers: comparison of scales -/

private theorem scale_compare {Δ E δ c₁ : ℝ} (h : Stage1PublishedInputs Δ E δ) (hc₁ : 0 < c₁) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      (1 : ℝ) ≤ (firstExcessScale β δ : ℝ) ∧
      1 ≤ ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊ ∧
      c₁ / 2 * (firstExcessScale β δ : ℝ) ≤ (⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊ : ℝ) ∧
      criticalA (firstExcessScale β δ) ≤
        K * criticalA ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊ ∧
      criticalA ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊ ≤
        K * criticalA (firstExcessScale β δ) := by
  have hΔ1 := h.critical.delta_gt
  have hΔ2 := h.critical.delta_lt
  obtain ⟨c, C, hc, hC, -, hR⟩ := h.critical.critical_pair_bounds
    ((1 + 2 * Δ) / 2) ((2 * Δ + 3 / 2) / 2) (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (2 * Δ + 3 / 2) / 2 := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by rw [hp]; linarith
  rw [← hp] at hR
  obtain ⟨L, hL1, hL2⟩ : ∃ L : ℝ, 2 / c₁ ≤ L ∧ c₁ ≤ L :=
    ⟨max (2 / c₁) c₁, le_max_left _ _, le_max_right _ _⟩
  have hL0 : 0 < L := lt_of_lt_of_le hc₁ hL2
  have hLp : 0 < L ^ p := Real.rpow_pos_of_pos hL0 p
  have hApos := h.critical.criticalA_pos
  have hcmp : ∀ s s' : ℕ, 1 ≤ s → s ≤ s' → (s' : ℝ) / (s : ℝ) ≤ L →
      criticalA s' ≤ 1 / c * criticalA s ∧ criticalA s ≤ C * L ^ p * criticalA s' := by
    intro s s' hs hss hsL
    have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
    have hge : (1 : ℝ) ≤ (s' : ℝ) / (s : ℝ) := by
      rw [le_div_iff₀ hsR, one_mul]
      exact Nat.cast_le.mpr hss
    obtain ⟨h1, h2⟩ := hR s s' hs hss
    have h3 : (1 : ℝ) ≤ ((s' : ℝ) / (s : ℝ)) ^ ((1 + 2 * Δ) / 2) :=
      Real.one_le_rpow hge (by linarith)
    have h4 : ((s' : ℝ) / (s : ℝ)) ^ p ≤ L ^ p :=
      Real.rpow_le_rpow (le_trans zero_le_one hge) hsL hp0
    have h5 : c * 1 ≤ criticalA s / criticalA s' :=
      (mul_le_mul_of_nonneg_left h3 hc.le).trans h1
    have h6 : criticalA s / criticalA s' ≤ C * L ^ p :=
      h2.trans (mul_le_mul_of_nonneg_left h4 hC.le)
    constructor
    · have h7 : c * 1 * criticalA s' ≤ criticalA s := (le_div_iff₀ (hApos s')).mp h5
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hc]
      linarith
    · exact (div_le_iff₀ (hApos s')).mp h6
  have hK1 : 0 < 1 / c := one_div_pos.mpr hc
  have hK2 : 0 < C * L ^ p := mul_pos hC hLp
  refine ⟨1 / c + C * L ^ p, add_pos hK1 hK2, ?_⟩
  filter_upwards [h.upstream.firstExcess_atTop.eventually_ge_atTop (max 1 (1 / c₁))] with β hβ
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = firstExcessScale β δ := ⟨_, rfl⟩
  rw [← hN] at hβ ⊢
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := (le_max_left _ _).trans hβ
  have hN2 : 1 / c₁ ≤ (N : ℝ) := (le_max_right _ _).trans hβ
  have hN0 : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le one_pos hN1
  have hNn : 1 ≤ N := by exact_mod_cast hN1
  have hcN : 1 ≤ c₁ * (N : ℝ) := by
    have h1 := (div_le_iff₀ hc₁).mp hN2
    linarith
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = ⌊c₁ * (N : ℝ)⌋₊ := ⟨_, rfl⟩
  rw [← hr]
  have hr1 : 1 ≤ r := by
    rw [hr]
    refine Nat.le_floor ?_
    rw [Nat.cast_one]
    exact hcN
  have hrR1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hrR0 : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le one_pos hrR1
  have hrle : (r : ℝ) ≤ c₁ * (N : ℝ) := by
    rw [hr]
    exact Nat.floor_le (le_trans zero_le_one hcN)
  have hrlt : c₁ * (N : ℝ) < (r : ℝ) + 1 := by
    rw [hr]
    exact Nat.lt_floor_add_one _
  have hrhalf : c₁ / 2 * (N : ℝ) ≤ (r : ℝ) := by linarith
  have hup : ∀ s : ℕ, 1 / c * criticalA s ≤ (1 / c + C * L ^ p) * criticalA s := by
    intro s
    have h1 := mul_pos hK2 (hApos s)
    linarith
  have hup' : ∀ s : ℕ, C * L ^ p * criticalA s ≤ (1 / c + C * L ^ p) * criticalA s := by
    intro s
    have h1 := mul_pos hK1 (hApos s)
    linarith
  refine ⟨hN1, hr1, hrhalf, ?_⟩
  rcases le_total r N with hrN | hNr
  · have hrat : (N : ℝ) / (r : ℝ) ≤ L := by
      refine le_trans ?_ hL1
      rw [div_le_div_iff₀ hrR0 hc₁]
      linarith
    obtain ⟨h1, h2⟩ := hcmp r N hr1 hrN hrat
    exact ⟨h1.trans (hup r), h2.trans (hup' N)⟩
  · have hrat : (r : ℝ) / (N : ℝ) ≤ L := by
      refine le_trans ?_ hL2
      rw [div_le_iff₀ hN0]
      exact hrle
    obtain ⟨h1, h2⟩ := hcmp N r hNn hNr hrat
    exact ⟨h2.trans (hup' r), h1.trans (hup N)⟩

private theorem mag_lower {c' A m : ℝ} (hc' : 0 ≤ c') (hA : 0 < A) (hm : 0 ≤ m)
    (h : c' * A ≤ m ^ 2) : √c' ≤ A ^ (-(1 / 2 : ℝ)) * m := by
  have hs : 0 < √A := Real.sqrt_pos.mpr hA
  have h1 : √c' * √A ≤ m := by
    rw [← Real.sqrt_mul hc']
    calc √(c' * A) ≤ √(m ^ 2) := Real.sqrt_le_sqrt h
      _ = m := Real.sqrt_sq hm
  have h2 : A ^ (-(1 / 2 : ℝ)) = (√A)⁻¹ := by
    rw [Real.rpow_neg hA.le, ← Real.sqrt_eq_rpow]
  rw [h2, inv_mul_eq_div, le_div_iff₀ hs]
  exact h1

/-- Exponential decay of the truncated pair function in units of the cell scale `r`. -/
private theorem trunc_decay {β c₁ c C K N : ℝ} {r : ℕ} {AN Ar : ℝ}
    (hc₁ : 0 < c₁) (hc : 0 < c) (hC : 0 < C) (hN : 0 < N) (hr : 1 ≤ r)
    (hrN : c₁ / 2 * N ≤ (r : ℝ)) (hA : AN ≤ K * Ar)
    (htrans : ∀ x y z : Site, truncPair β (x + z) (y + z) = truncPair β x y)
    (hdec : ∀ x : Site, r ≤ supNorm x →
      truncPair β 0 x ≤ C * AN * Real.exp (-(c * (supNorm x : ℝ) / N)))
    (hKA : 0 ≤ K * Ar) (x y : Site) (hxy : r ≤ supNorm (y - x)) :
    truncPair β x y ≤ C * K * Real.exp (c * c₁ / 4) * Ar *
      Real.exp (-(c * c₁ / 4) * (2 * (supNorm (y - x) : ℝ) / (r : ℝ) + 1)) := by
  have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have h0 : truncPair β x y = truncPair β 0 (y - x) := by
    have h1 := htrans 0 (y - x) x
    rwa [zero_add, sub_add_cancel] at h1
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (supNorm (y - x) : ℝ) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; exact Nat.cast_nonneg _
  have h2 := hdec (y - x) hxy
  rw [← hs] at h2 ⊢
  have h3 : c₁ / 2 / (r : ℝ) ≤ 1 / N := by
    rw [div_le_div_iff₀ hrR hN]
    linarith
  have h4 : c * s * (c₁ / 2 / (r : ℝ)) ≤ c * s * (1 / N) :=
    mul_le_mul_of_nonneg_left h3 (mul_nonneg hc.le hs0)
  have h5 : c * c₁ / 4 * (2 * s / (r : ℝ)) = c * s * (c₁ / 2 / (r : ℝ)) := by ring
  have h6 : c * s / N = c * s * (1 / N) := by ring
  have h7 : Real.exp (-(c * s / N)) ≤ Real.exp (-(c * c₁ / 4 * (2 * s / (r : ℝ)))) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    rw [h5, h6]
    exact h4
  have h8 : Real.exp (c * c₁ / 4) * Real.exp (-(c * c₁ / 4) * (2 * s / (r : ℝ) + 1)) =
      Real.exp (-(c * c₁ / 4 * (2 * s / (r : ℝ)))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h0]
  calc truncPair β 0 (y - x) ≤ C * AN * Real.exp (-(c * s / N)) := h2
    _ ≤ C * (K * Ar) * Real.exp (-(c * s / N)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hC.le) (Real.exp_pos _).le
    _ ≤ C * (K * Ar) * Real.exp (-(c * c₁ / 4 * (2 * s / (r : ℝ)))) :=
        mul_le_mul_of_nonneg_left h7 (mul_nonneg hC.le hKA)
    _ = C * K * Real.exp (c * c₁ / 4) * Ar *
          Real.exp (-(c * c₁ / 4) * (2 * s / (r : ℝ) + 1)) := by
        rw [← h8]; ring

/-- The statement of `greedy_coloring_fin` below is false without symmetry of `conflict`:
the directed triangle `conflict i j := j = i + 1` on `Fin 3` has out-degree `1` at every vertex,
but it has no proper coloring with `1 + 1` colors. -/
private theorem greedy_coloring_fin_counterexample :
    ¬ ∀ {n D : ℕ} (conflict : Fin n → Fin n → Prop) [DecidableRel conflict],
      (∀ i : Fin n, (Finset.univ.filter fun j : Fin n => j ≠ i ∧ conflict i j).card ≤ D) →
      ∃ col : Fin n → Fin (D + 1), ∀ i j : Fin n, i ≠ j → conflict i j → col i ≠ col j := by
  intro h
  obtain ⟨col, hcol⟩ := h (n := 3) (D := 1) (fun i j => j = i + 1) (by decide)
  have h3 : ∀ a b c : Fin (1 + 1), a ≠ b → b ≠ c → c ≠ a → False := by decide
  exact h3 (col 0) (col 1) (col 2) (hcol 0 1 (by decide) (by decide))
    (hcol 1 2 (by decide) (by decide)) (hcol 2 0 (by decide) (by decide))

/-- The coloring lemma below with the missing symmetry hypothesis `hsymm`, otherwise verbatim. -/
private theorem greedy_coloring_fin_of_symm {n D : ℕ} (conflict : Fin n → Fin n → Prop)
    [DecidableRel conflict] (hsymm : ∀ i j : Fin n, conflict i j → conflict j i)
    (hdeg : ∀ i : Fin n, (Finset.univ.filter fun j : Fin n => j ≠ i ∧ conflict i j).card ≤ D) :
    ∃ col : Fin n → Fin (D + 1), ∀ i j : Fin n, i ≠ j → conflict i j → col i ≠ col j :=
  greedy_symm conflict hsymm fun i _ hs =>
    (Finset.card_le_card fun j hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hs j hj⟩).trans (hdeg i)

/-- Greedy vertex coloring lemma: on a finite index set `Fin n` with a symmetric conflict
relation where every vertex has at most `D` other conflicting vertices, there exists a proper
coloring `col : Fin n → Fin (D + 1)` such that conflicting vertices receive different colors! -/
theorem greedy_coloring_fin {n D : ℕ} (conflict : Fin n → Fin n → Prop) [DecidableRel conflict]
    (hsymm : ∀ i j : Fin n, conflict i j → conflict j i)
    (hdeg : ∀ i : Fin n, (Finset.univ.filter fun j : Fin n => j ≠ i ∧ conflict i j).card ≤ D) :
    ∃ col : Fin n → Fin (D + 1), ∀ i j : Fin n, i ≠ j → conflict i j → col i ≠ col j :=
  greedy_coloring_fin_of_symm conflict hsymm hdeg

/-- **Lemma B.10 (`tilt:response-lemma`)** proved from **Lemma B.11 (`tilt:shell`)** and
**Lemma B.12 (`tilt:rays`)**: choosing `ϑ` small, then `H₀` large, then `ubar` small gives
`∑_i ∑_x π_i(x) w_x ≤ κ n A^{1/2}` for all `0 < u₀ ≤ ubar`. -/
theorem lem_B_10_of_B_11_B_12 {δ C₃ κ A_sqrt : ℝ} {n : ℕ}
    (hδ : 0 < δ) (hC₃ : 1 ≤ C₃) (hκ : 0 < κ) (hA : 0 < A_sqrt)
    (w_patch : ℝ → ℝ) (w_shell : ℝ → ℝ)
    (hB11 : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ ϑ : ℝ, 0 < ϑ → ϑ < 1 / 100 → ∃ C_ϑ : ℝ, 0 < C_ϑ ∧
      ∀ u₀ : ℝ, 0 < u₀ → u₀ ≤ 1 / C₃ →
        w_patch u₀ ≤ C₁ * C₃ * u₀ * A_sqrt * (n : ℝ) + C₁ * ϑ ^ 8 * A_sqrt * (n : ℝ) + C_ϑ * w_shell u₀)
    (hB12 : ∃ H_min C₂ : ℝ, 1 ≤ H_min ∧ 0 < C₂ ∧ ∀ H₀ : ℝ, H_min ≤ H₀ → ∃ C_H : ℝ, 0 < C_H ∧
      ∀ u₀ : ℝ, 0 < u₀ → u₀ ≤ 1 / C₃ →
        w_shell u₀ ≤ A_sqrt * (n : ℝ) * (C₂ / H₀ + C_H * u₀ / δ)) :
    ∃ ubar : ℝ, 0 < ubar ∧ ubar ≤ 1 / C₃ ∧ ∀ u₀ : ℝ, 0 < u₀ → u₀ ≤ ubar →
      w_patch u₀ ≤ κ * (n : ℝ) * A_sqrt := by
  obtain ⟨C₁, hC₁, hB11⟩ := hB11
  obtain ⟨H_min, C₂, hHmin, hC₂, hB12⟩ := hB12
  have hC₃0 : 0 < C₃ := lt_of_lt_of_le one_pos hC₃
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  obtain ⟨ϑ, hϑ0, hϑ1, hϑ2⟩ : ∃ ϑ : ℝ, 0 < ϑ ∧ ϑ < 1 / 100 ∧ C₁ * ϑ ^ 8 ≤ κ / 3 := by
    have hq : 0 < κ / (3 * C₁) := by positivity
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = min (1 / 200) (κ / (3 * C₁)) := ⟨_, rfl⟩
    have h0 : 0 < x := by rw [hx]; exact lt_min (by norm_num) hq
    have h1 : x ≤ 1 / 200 := by rw [hx]; exact min_le_left _ _
    have h2 : x ≤ κ / (3 * C₁) := by rw [hx]; exact min_le_right _ _
    have h3 : x ^ 8 ≤ x := pow_le_of_le_one h0.le (by linarith) (by norm_num)
    have h4 : x * (3 * C₁) ≤ κ := (le_div_iff₀ (by positivity)).mp h2
    have h5 : C₁ * x ^ 8 ≤ C₁ * x := mul_le_mul_of_nonneg_left h3 hC₁.le
    exact ⟨x, h0, by linarith, by linarith⟩
  obtain ⟨C_ϑ, hCϑ, hB11⟩ := hB11 ϑ hϑ0 hϑ1
  obtain ⟨H₀, hH₀1, hH₀2⟩ : ∃ H₀ : ℝ, H_min ≤ H₀ ∧ 3 * C_ϑ * C₂ / κ ≤ H₀ :=
    ⟨max H_min (3 * C_ϑ * C₂ / κ), le_max_left _ _, le_max_right _ _⟩
  have hH₀ : 0 < H₀ := by linarith
  have hA2 : C_ϑ * (C₂ / H₀) ≤ κ / 3 := by
    have h1 : 3 * C_ϑ * C₂ ≤ H₀ * κ := (div_le_iff₀ hκ).mp hH₀2
    rw [← mul_div_assoc, div_le_iff₀ hH₀]
    linarith
  obtain ⟨C_H, hCH, hB12⟩ := hB12 H₀ hH₀1
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = C₁ * C₃ + C_ϑ * C_H / δ := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  refine ⟨min (1 / C₃) (κ / (3 * K)), lt_min (by positivity) (by positivity),
    min_le_left _ _, ?_⟩
  intro u₀ hu₀ hu₀le
  have hu1 : u₀ ≤ 1 / C₃ := hu₀le.trans (min_le_left _ _)
  have hu2 : u₀ ≤ κ / (3 * K) := hu₀le.trans (min_le_right _ _)
  have hu3 : u₀ * (3 * K) ≤ κ := (le_div_iff₀ (by positivity)).mp hu2
  have h11 := hB11 u₀ hu₀ hu1
  have h12 := mul_le_mul_of_nonneg_left (hB12 u₀ hu₀ hu1) hCϑ.le
  have hP : 0 ≤ A_sqrt * (n : ℝ) := mul_nonneg hA.le hn
  have hsum : C₁ * ϑ ^ 8 + C_ϑ * (C₂ / H₀) + K * u₀ ≤ κ := by linarith
  have hfin := mul_le_mul_of_nonneg_right hsum hP
  have heq : (C₁ * ϑ ^ 8 + C_ϑ * (C₂ / H₀) + K * u₀) * (A_sqrt * (n : ℝ))
      = C₁ * C₃ * u₀ * A_sqrt * (n : ℝ) + C₁ * ϑ ^ 8 * A_sqrt * (n : ℝ)
        + C_ϑ * (A_sqrt * (n : ℝ) * (C₂ / H₀ + C_H * u₀ / δ)) := by
    rw [hK]; ring
  rw [heq] at hfin
  have hfin2 : κ * (A_sqrt * (n : ℝ)) = κ * (n : ℝ) * A_sqrt := by ring
  linarith

/-- **Proposition B.7 (`tilt:main`) algebraic derivation from Lemma B.10** (exact proof of
version 3, "Proof of Proposition B.7 from the lemma"):
from convexity/monotonicity of `b ↦ φ_{β'}(b)`, monotonicity of `D(β') = φ_{β'}(u) - φ_{β'}(-u)`,
`φ_β(u) ≤ u n m(β) + C₃ u₀² n`, and `∑_i ∑_x π_i(x) (U_x - V_x) ≤ (κ/2) n A^{1/2}` with
`U_x ≥ m(β') ≥ m(β - δ t)`, deduce
`φ_β(-u) ≤ -u n (2 m(β - δ t) - m(β)) + κ u₀ n`. -/
theorem prop_B_7_of_lem_B_10_algebra {u u₀ A_sqrt C₃ κ m_β m_β' m_lo : ℝ} {n : ℕ}
    {φ_β_pos φ_β_neg φ_β'_pos φ_β'_neg E_neg_X sum_U sum_w : ℝ}
    (hu : 0 < u) (hu₀ : 0 < u₀) (hA : 0 < A_sqrt) (hC₃ : 1 ≤ C₃)
    (hu_eq : u = u₀ / A_sqrt)
    (hm_mono : m_lo ≤ m_β')
    (hD_mono : φ_β'_pos - φ_β'_neg ≤ φ_β_pos - φ_β_neg)
    (hφ_β_pos : φ_β_pos ≤ u * (n : ℝ) * m_β + C₃ * u₀ ^ 2 * (n : ℝ))
    (hφ_β'_pos : u * (n : ℝ) * m_β' ≤ φ_β'_pos)
    (hφ_β'_neg : φ_β'_neg ≤ -(u * E_neg_X))
    (hE_eq : E_neg_X = sum_U - sum_w)
    (hU_ge : (n : ℝ) * m_β' ≤ sum_U)
    (hw_le : sum_w ≤ (κ / 2) * (n : ℝ) * A_sqrt)
    (hu₀_small : C₃ * u₀ ≤ κ / 2) :
    φ_β_neg ≤ -(u * (n : ℝ) * (2 * m_lo - m_β)) + κ * u₀ * (n : ℝ) := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hun : u * A_sqrt = u₀ := by rw [hu_eq]; exact div_mul_cancel₀ u₀ hA.ne'
  have h1 : u * ((n : ℝ) * m_β') ≤ u * sum_U := mul_le_mul_of_nonneg_left hU_ge hu.le
  have h2 : u * sum_w ≤ u * ((κ / 2) * (n : ℝ) * A_sqrt) :=
    mul_le_mul_of_nonneg_left hw_le hu.le
  have h2' : u * ((κ / 2) * (n : ℝ) * A_sqrt) = κ / 2 * (u₀ * (n : ℝ)) := by
    rw [← hun]; ring
  have h3 : u * (n : ℝ) * m_lo ≤ u * (n : ℝ) * m_β' :=
    mul_le_mul_of_nonneg_left hm_mono (mul_nonneg hu.le hn)
  have h4 : C₃ * u₀ * (u₀ * (n : ℝ)) ≤ κ / 2 * (u₀ * (n : ℝ)) :=
    mul_le_mul_of_nonneg_right hu₀_small (mul_nonneg hu₀.le hn)
  have h5 : u * E_neg_X = u * sum_U - u * sum_w := by rw [hE_eq]; ring
  have h6 : C₃ * u₀ ^ 2 * (n : ℝ) = C₃ * u₀ * (u₀ * (n : ℝ)) := by ring
  have h7 : -(u * (n : ℝ) * (2 * m_lo - m_β)) + κ * u₀ * (n : ℝ)
      = -(2 * (u * (n : ℝ) * m_lo)) + u * (n : ℝ) * m_β + 2 * (κ / 2 * (u₀ * (n : ℝ))) := by
    ring
  have h8 : u * ((n : ℝ) * m_β') = u * (n : ℝ) * m_β' := by ring
  linarith

/-- **Theorem B.9 (`tilt:many`, public v3):**
from **Proposition B.7 (`tilt:main`)**, **Theorem B.8 (`tilt:gap`)**, and **Theorem A.8 (`order:main`)**,
for `0 < δ' ≤ 1/2`, `1 ≤ a < 2`, `C₃, C₄ ≥ 1`, there exist `c, u₀ > 0` such that for all
`β > β_c` close to `β_c` with `m(β) ≤ (11/10) m(β - δ' (β - β_c))` and every patch family
satisfying `(B.4)` (growth dimension `a < 2`),
  `⟨e^{-u X}⟩^+_β ≤ e^{-c n}` AND `P^+_β(X ≤ (1/2) n m(β)) ≤ e^{-c n}`
where `u = u₀ A_r^{-1/2}`. -/
theorem thm_B_9_many_patches {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hOrder : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        c * criticalA (firstExcessScale β δ) ≤ spontMag β ^ 2 ∧
        spontMag β ^ 2 ≤ C * criticalA (firstExcessScale β δ))
    (hThmB8 : ∀ δ' : ℝ, 0 < δ' → δ' ≤ 1 / 2 →
      ∃ c₁ c C : ℝ, 0 < c₁ ∧ 0 < c ∧ 0 < C ∧
        ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
          IsGoodTemp δ' β →
          ∀ x : Site, ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊ ≤ supNorm x →
            0 ≤ truncPair β 0 x ∧
            truncPair β 0 x ≤
              C * criticalA (firstExcessScale β δ) *
                Real.exp (-(c * (supNorm x : ℝ) / (firstExcessScale β δ : ℝ))))
    (hPropB7 : ∀ (c₁_in : ℝ), 0 < c₁_in →
      ∀ (δ' a C₃ C₄ κ : ℝ), 0 < δ' → δ' ≤ 1 / 2 → 1 ≤ a → a < 2 → 1 ≤ C₃ → 1 ≤ C₄ → 0 < κ →
        ∃ H₁ ubar : ℝ, 1 ≤ H₁ ∧ 0 < ubar ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            let r := ⌊c₁_in * (firstExcessScale β δ : ℝ)⌋₊
            let t := β - criticalCoupling
            ∀ (H u₀ : ℝ), H₁ ≤ H → 0 < u₀ → u₀ ≤ ubar →
              let u := u₀ * (criticalA r) ^ (-(1 / 2 : ℝ))
              ∀ (n : ℕ) (z : Fin n → Site) (π : Fin n → Site → ℝ),
                TiltGapAssembly.IsAdmissiblePatchFamily β r a C₃ C₄ H z π →
                Real.log (plusExpect β (fun σ =>
                  Real.exp (-(u * ∑ i : Fin n, ∑ x ∈ closedCube (z i) (4 * r), π i x * spin (σ x))))) ≤
                  -(u * (n : ℝ) * (2 * spontMag (β - δ' * t) - spontMag β)) + κ * u₀ * (n : ℝ))
    (δ' a C₃ C₄ : ℝ) (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 1 / 2)
    (ha1 : 1 ≤ a) (ha2 : a < 2) (hC₃ : 1 ≤ C₃) (hC₄ : 1 ≤ C₄) :
    ∃ c₁ c u₀ : ℝ, 0 < c₁ ∧ 0 < c ∧ 0 < u₀ ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        let r := ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊
        let t := β - criticalCoupling
        let u := u₀ * (criticalA r) ^ (-(1 / 2 : ℝ))
        spontMag β ≤ (11 / 10 : ℝ) * spontMag (β - δ' * t) →
        ∀ (n : ℕ) (z : Fin n → Site) (π : Fin n → Site → ℝ),
          (∀ i : Fin n, (∀ x : Site, 0 ≤ π i x) ∧
            (∀ x : Site, x ∉ closedCube (z i) (4 * r) → π i x = 0) ∧
            (∑ x ∈ closedCube (z i) (4 * r), π i x = 1) ∧
            (∑ x ∈ closedCube (z i) (4 * r), ∑ y ∈ closedCube (z i) (4 * r),
              π i x * π i y * plusPair β x y ≤ C₃ * criticalA r)) →
          (∀ (R : ℕ) (y : Site), r ≤ R →
            ((Finset.univ.filter fun i : Fin n => z i ∈ closedCube y R).card : ℝ) ≤
              C₄ * ((R : ℝ) / (r : ℝ)) ^ a) →
          let X : (Site → Bool) → ℝ := fun σ =>
            ∑ i : Fin n, ∑ x ∈ closedCube (z i) (4 * r), π i x * spin (σ x)
          plusExpect β (fun σ => Real.exp (-(u * X σ))) ≤ Real.exp (-(c * (n : ℝ))) ∧
          (plusState β : Measure (Site → Bool)).real {σ : Site → Bool | X σ ≤ (1 / 2 : ℝ) * (n : ℝ) * spontMag β} ≤
            Real.exp (-(c * (n : ℝ))) := by
  obtain ⟨c₁, cg, Cg, hc₁, hcg, hCg, hB8⟩ := hThmB8 δ' hδ'0 hδ'1
  obtain ⟨K, hK, hscale⟩ := scale_compare h hc₁
  obtain ⟨co, Co, hco, hCo, hord⟩ := hOrder
  have hcK : 0 < co / K := div_pos hco hK
  obtain ⟨cm, hcm⟩ : ∃ cm : ℝ, cm = √(co / K) := ⟨_, rfl⟩
  have hcm0 : 0 < cm := by rw [hcm]; exact Real.sqrt_pos.mpr hcK
  obtain ⟨H₁, ubar, hH₁, hubar, hB7⟩ := hPropB7 c₁ hc₁ δ' a C₃ C₄ (cm / 11) hδ'0 hδ'1 ha1 ha2
    hC₃ hC₄ (div_pos hcm0 (by norm_num))
  have hb : 0 < cg * c₁ / 4 := div_pos (mul_pos hcg hc₁) (by norm_num)
  obtain ⟨Kt, hKt⟩ : ∃ Kt : ℝ, Kt = Cg * K * Real.exp (cg * c₁ / 4) := ⟨_, rfl⟩
  have hKt0 : 0 < Kt := by rw [hKt]; exact mul_pos (mul_pos hCg hK) (Real.exp_pos _)
  obtain ⟨k₀, htail⟩ := exists_shell_tail (C₄ * Kt) hb
  obtain ⟨H, hHH₁, hHk⟩ : ∃ H : ℝ, H₁ ≤ H ∧ 4 * ((k₀ : ℝ) + 8) ≤ H :=
    ⟨max H₁ (4 * ((k₀ : ℝ) + 8)), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = ⌊C₄ * H ^ a⌋₊ := ⟨_, rfl⟩
  have hq0 : (0 : ℝ) < ((D + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos D)
  have hu0 : 0 < ubar / ((D + 1 : ℕ) : ℝ) := div_pos hubar hq0
  refine ⟨c₁, 5 / 22 * (cm * (ubar / ((D + 1 : ℕ) : ℝ))), ubar / ((D + 1 : ℕ) : ℝ), hc₁,
    mul_pos (by norm_num) (mul_pos hcm0 hu0), hu0, ?_⟩
  filter_upwards [hB8, hscale, hord, hB7, h.upstream.plus_trans_inv, self_mem_nhdsWithin]
    with β hB8β hscaleβ hordβ hB7β htrans hβ
  intro r t u hm n z π hpatch hgrow X
  obtain ⟨hN1, hr1, hrhalf, hAN, hAr⟩ := hscaleβ
  have hβ' : criticalCoupling < β := hβ
  have hm0 : 0 ≤ spontMag β := h.upstream.mag_nonneg β hβ'
  have hm' : spontMag β ≤ (11 / 10 : ℝ) * spontMag (β - δ' * (β - criticalCoupling)) := hm
  have hgood : IsGoodTemp δ' β := by
    unfold IsGoodTemp
    linarith
  have hArpos : 0 < criticalA ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊ :=
    h.critical.criticalA_pos _
  have hmag : cm ≤ (criticalA ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊) ^ (-(1 / 2 : ℝ)) *
      spontMag β := by
    rw [hcm]
    refine mag_lower hcK.le hArpos hm0 ?_
    refine le_trans ?_ hordβ.1
    have h1 := mul_le_mul_of_nonneg_left hAr hcK.le
    have h2 : co / K * (K * criticalA (firstExcessScale β δ)) =
        co * criticalA (firstExcessScale β δ) := by
      rw [← mul_assoc, div_mul_cancel₀ co hK.ne']
    rw [h2] at h1
    exact h1
  have hT : ∀ x y : Site, ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊ ≤ supNorm (y - x) →
      truncPair β x y ≤ Kt * criticalA ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊ *
        Real.exp (-(cg * c₁ / 4) * (2 * (supNorm (y - x) : ℝ) /
          (⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊ : ℝ) + 1)) := by
    intro x y hxy
    rw [hKt]
    exact trunc_decay hc₁ hcg hCg (lt_of_lt_of_le one_pos hN1) hr1 hrhalf hAN
      (fun x y z => (htrans x y z).2) (fun x hx => (hB8β hgood x hx).2)
      (mul_pos hK hArpos).le x y hxy
  exact core_fixed (C₃ := C₃) hr1 ha1 ha2 hC₄ hKt0.le hb hArpos htail hHk (hH₁.trans hHH₁) hD hT
    hubar hmag hm' (hB7β H ubar hHH₁ hubar le_rfl) z π hpatch hgrow hcm0

/-- **Theorem B.9 (`tilt:many`, public v3, fixed `c₁` outside `∀ δ' a C₃ C₄`):**
matches the exact quantifier order of `theorem_B_9_many_patches` in `Paper/Statements.lean`. -/
theorem thm_B_9_many_patches_fixed_c1 {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hOrder : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        c * criticalA (firstExcessScale β δ) ≤ spontMag β ^ 2 ∧
        spontMag β ^ 2 ≤ C * criticalA (firstExcessScale β δ))
    {c₁ : ℝ} (hc₁ : 0 < c₁) (hc₁_le : c₁ ≤ 1)
    (hThmB8 : ∀ δ' : ℝ, 0 < δ' → δ' ≤ 1 / 2 →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
          IsGoodTemp δ' β →
          ∀ x : Site, ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊ ≤ supNorm x →
            0 ≤ truncPair β 0 x ∧
            truncPair β 0 x ≤
              C * criticalA (firstExcessScale β δ) *
                Real.exp (-(c * (supNorm x : ℝ) / (firstExcessScale β δ : ℝ))))
    (hPropB7 : ∀ (c₁_in : ℝ), 0 < c₁_in →
      ∀ (δ' a C₃ C₄ κ : ℝ), 0 < δ' → δ' ≤ 1 / 2 → 1 ≤ a → a < 2 → 1 ≤ C₃ → 1 ≤ C₄ → 0 < κ →
        ∃ H₁ ubar : ℝ, 1 ≤ H₁ ∧ 0 < ubar ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            let r := ⌊c₁_in * (firstExcessScale β δ : ℝ)⌋₊
            let t := β - criticalCoupling
            ∀ (H u₀ : ℝ), H₁ ≤ H → 0 < u₀ → u₀ ≤ ubar →
              let u := u₀ * (criticalA r) ^ (-(1 / 2 : ℝ))
              ∀ (n : ℕ) (z : Fin n → Site) (π : Fin n → Site → ℝ),
                TiltGapAssembly.IsAdmissiblePatchFamily β r a C₃ C₄ H z π →
                Real.log (plusExpect β (fun σ =>
                  Real.exp (-(u * ∑ i : Fin n, ∑ x ∈ closedCube (z i) (4 * r), π i x * spin (σ x))))) ≤
                  -(u * (n : ℝ) * (2 * spontMag (β - δ' * t) - spontMag β)) + κ * u₀ * (n : ℝ)) :
    ∃ c₁' : ℝ, 0 < c₁' ∧ c₁' ≤ 1 ∧
      ∀ (δ' a C₃ C₄ : ℝ), 0 < δ' → δ' ≤ 1 / 2 → 1 ≤ a → a < 2 → 1 ≤ C₃ → 1 ≤ C₄ →
        ∃ c u₀ : ℝ, 0 < c ∧ 0 < u₀ ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            spontMag β ≤ (11 / 10 : ℝ) * spontMag (β - δ' * (β - criticalCoupling)) →
            let r := ⌊c₁' * (firstExcessScale β δ : ℝ)⌋₊
            let u := u₀ * (criticalA r) ^ (-(1 / 2 : ℝ))
            ∀ (n : ℕ) (z : Fin n → Site) (π : Fin n → Site → ℝ),
              IsGrowthPatchFamily β r a C₃ C₄ z π →
              (plusState β : Measure (Site → Bool)).real
                {σ : Site → Bool | patchSpinSum r z π σ ≤ (1 / 2 : ℝ) * (n : ℝ) * spontMag β} ≤
                Real.exp (-(c * (n : ℝ))) ∧
              (∫ σ : Site → Bool, Real.exp (-(u * patchSpinSum r z π σ))
                ∂(plusState β : Measure (Site → Bool))) ≤ Real.exp (-(c * (n : ℝ))) := by
  refine ⟨c₁, hc₁, hc₁_le, fun δ' a C₃ C₄ hδ'0 hδ'1 ha1 ha2 hC₃ hC₄ => ?_⟩
  obtain ⟨cg, Cg, hcg, hCg, hB8⟩ := hThmB8 δ' hδ'0 hδ'1
  obtain ⟨K, hK, hscale⟩ := scale_compare h hc₁
  obtain ⟨co, Co, hco, hCo, hord⟩ := hOrder
  have hcK : 0 < co / K := div_pos hco hK
  obtain ⟨cm, hcm⟩ : ∃ cm : ℝ, cm = √(co / K) := ⟨_, rfl⟩
  have hcm0 : 0 < cm := by rw [hcm]; exact Real.sqrt_pos.mpr hcK
  obtain ⟨H₁, ubar, hH₁, hubar, hB7⟩ := hPropB7 c₁ hc₁ δ' a C₃ C₄ (cm / 11) hδ'0 hδ'1 ha1 ha2
    hC₃ hC₄ (div_pos hcm0 (by norm_num))
  have hb : 0 < cg * c₁ / 4 := div_pos (mul_pos hcg hc₁) (by norm_num)
  obtain ⟨Kt, hKt⟩ : ∃ Kt : ℝ, Kt = Cg * K * Real.exp (cg * c₁ / 4) := ⟨_, rfl⟩
  have hKt0 : 0 < Kt := by rw [hKt]; exact mul_pos (mul_pos hCg hK) (Real.exp_pos _)
  obtain ⟨k₀, htail⟩ := exists_shell_tail (C₄ * Kt) hb
  obtain ⟨H, hHH₁, hHk⟩ : ∃ H : ℝ, H₁ ≤ H ∧ 4 * ((k₀ : ℝ) + 8) ≤ H :=
    ⟨max H₁ (4 * ((k₀ : ℝ) + 8)), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = ⌊C₄ * H ^ a⌋₊ := ⟨_, rfl⟩
  have hq0 : (0 : ℝ) < ((D + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos D)
  have hu0 : 0 < ubar / ((D + 1 : ℕ) : ℝ) := div_pos hubar hq0
  refine ⟨5 / 22 * (cm * (ubar / ((D + 1 : ℕ) : ℝ))), ubar / ((D + 1 : ℕ) : ℝ),
    mul_pos (by norm_num) (mul_pos hcm0 hu0), hu0, ?_⟩
  filter_upwards [hB8, hscale, hord, hB7, h.upstream.plus_trans_inv, self_mem_nhdsWithin]
    with β hB8β hscaleβ hordβ hB7β htrans hβ
  intro hm r u n z π hgrow_fam
  obtain ⟨hN1, hr1, hrhalf, hAN, hAr⟩ := hscaleβ
  have hβ' : criticalCoupling < β := hβ
  have hm0 : 0 ≤ spontMag β := h.upstream.mag_nonneg β hβ'
  have hgood : IsGoodTemp δ' β := by
    unfold IsGoodTemp
    linarith
  have hArpos : 0 < criticalA ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊ :=
    h.critical.criticalA_pos _
  have hmag : cm ≤ (criticalA ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊) ^ (-(1 / 2 : ℝ)) *
      spontMag β := by
    rw [hcm]
    refine mag_lower hcK.le hArpos hm0 ?_
    refine le_trans ?_ hordβ.1
    have h1 := mul_le_mul_of_nonneg_left hAr hcK.le
    have h2 : co / K * (K * criticalA (firstExcessScale β δ)) =
        co * criticalA (firstExcessScale β δ) := by
      rw [← mul_assoc, div_mul_cancel₀ co hK.ne']
    rw [h2] at h1
    exact h1
  have hT : ∀ x y : Site, ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊ ≤ supNorm (y - x) →
      truncPair β x y ≤ Kt * criticalA ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊ *
        Real.exp (-(cg * c₁ / 4) * (2 * (supNorm (y - x) : ℝ) /
          (⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊ : ℝ) + 1)) := by
    intro x y hxy
    rw [hKt]
    exact trunc_decay hc₁ hcg hCg (lt_of_lt_of_le one_pos hN1) hr1 hrhalf hAN
      (fun x y z => (htrans x y z).2) (fun x hx => (hB8β hgood x hx).2)
      (mul_pos hK hArpos).le x y hxy
  have hres := core_fixed (C₃ := C₃) hr1 ha1 ha2 hC₄ hKt0.le hb hArpos htail hHk (hH₁.trans hHH₁) hD hT
    hubar hmag hm (hB7β H ubar hHH₁ hubar le_rfl) z π
    (fun i => ⟨hgrow_fam.prob_nonneg i, hgrow_fam.prob_support i,
      hgrow_fam.prob_sum_one i, hgrow_fam.energy_bound i⟩)
    (fun R y hR => hgrow_fam.count_bound R y hR hr1) hcm0
  exact ⟨hres.2, hres.1⟩

end IsingOrderedGap.AppBTiltCore
