-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Defs.Core
public import IsingOrderedGap.Defs.Inputs
public import IsingOrderedGap.Proofs.AppB_HuangCS
public import IsingOrderedGap.Proofs.DyadicFlowSparse
public import IsingOrderedGap.Proofs.AppB_CapacityChain
public import IsingOrderedGap.Proofs.AppB_B10Bulk
public import IsingOrderedGap.Proofs.AppB_B10Units
public import IsingOrderedGap.Proofs.AppB_TiltShellAndRays
public import IsingOrderedGap.Proofs.AppB_TiltCore
public import IsingOrderedGap.Proofs.TiltGapAssembly
public import IsingOrderedGap.Proofs.RandomCurrentMeet
public import IsingOrderedGap.Proofs.LebowitzPfister
public import IsingOrderedGap.Proofs.Ising.Finite
public import IsingOrderedGap.Proofs.Ising.Griffiths
public import IsingOrderedGap.Proofs.Ising.GHS
public import IsingOrderedGap.Proofs.Ising.DingSongSun
public import IsingOrderedGap.Proofs.Ising.Exponential
public import IsingOrderedGap.Proofs.Ising.FieldMoments
public import IsingOrderedGap.Proofs.AppA1_JoiningCore
public import IsingOrderedGap.Proofs.AppA1_Local261GSteps
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Conditional capacity estimates for Proposition B.6

The application in AppB_PropB6_Bridge supplies Lemma B.1 and the local
collapsed-boundary estimates. CapacityInputs is an intermediate interface.
The finite cube is chosen by exhaustion, after β, r and x are fixed.
-/

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppBFull

/-! ### 1. Audit of `AppBPublishedInputs` in `Defs/Inputs.lean` (Kernel-Checked Witnesses) -/

/-- **Kernel-checked audit witness (`Defs/Inputs.lean` `lowtemp_lem_3_5_far_ray`):**
On EVERY zero-field `FiniteGraph V` and for ALL `s g vx : V` and `eqSign : Bool`,
`F.condMeanSign s g eqSign (fun σ => spin (σ vx)) = 0` by global `ℤ/2` spin-flip symmetry `σ ↦ !σ`.
Thus `U` and `Vm` in `LowTemp` Lemma 3.5 must multiply by `spin (σ g)` (fixing the boundary ghost
`σ_g = +1`), as formalized in `AppBPublishedInputs.lowtemp_lem_3_5_far_ray`. -/
theorem condMeanSign_single_spin_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (s g vx : V) (eqSign : Bool) :
    F.condMeanSign s g eqSign (fun σ => spin (σ vx)) = 0 := by
  unfold FiniteGraph.condMeanSign
  set num := ∑ σ : V → Bool,
    if (σ s == σ g) = eqSign then weight F.J 0 σ * spin (σ vx) else 0
  suffices hnum : num = -num by
    have h0 : num = 0 := by linarith
    rw [h0, zero_div]
  have hflip : Function.Involutive (fun (σ : V → Bool) w => !σ w) := fun σ => by
    funext w; simp
  conv_lhs => rw [show num = ∑ σ : V → Bool,
      if (σ s == σ g) = eqSign then weight F.J 0 σ * spin (σ vx) else 0 from rfl]
  rw [← Equiv.sum_comp hflip.toPerm]
  change (∑ σ : V → Bool,
      if ((!σ s) == (!σ g)) = eqSign then weight F.J 0 (fun w => !σ w) * spin (!σ vx) else 0) =
    -(∑ σ : V → Bool,
      if (σ s == σ g) = eqSign then weight F.J 0 σ * spin (σ vx) else 0)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hbeq : ((!σ s) == (!σ g)) = (σ s == σ g) := by
    cases σ s <;> cases σ g <;> rfl
  have hw : weight F.J 0 (fun w => !σ w) = weight F.J 0 σ := by
    have h1 := weight_flip F.J (fun _ : V => (0 : ℝ)) σ
    have h0 : (fun _ : V => -(0 : ℝ)) = (0 : V → ℝ) := by funext _; norm_num
    rwa [h0] at h1
  rw [hbeq, hw, spin_not]
  by_cases hcond : (σ s == σ g) = eqSign
  · simp [hcond]
  · simp [hcond]

/-- Conditional expectation under an arbitrary external field `g_ext : V → ℝ` given spins fixed to
`b : Bool` on `B ⊆ V` (used in `Therm` (2.2) & `Ordered` Prop 2.7 "for all fields outside"). -/
noncomputable def condMeanFieldOnConst {V : Type*} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (g_ext : V → ℝ) (B : Finset V) (b : Bool) (f : (V → Bool) → ℝ) : ℝ :=
  (∑ σ : V → Bool, if ∀ v ∈ B, σ v = b then weight J g_ext σ * f σ else 0) /
    (∑ σ : V → Bool, if ∀ v ∈ B, σ v = b then weight J g_ext σ else 0)

/-! ### 2. Concrete Finite-Cube Random-Current Model (`boxEdgeGraph`, `singleCurrentCompWeight`) -/

/-- Unordered nearest-neighbor lattice bonds inside `cube M_box`, indexed canonically by their
lower endpoint `u ∈ cube M_box` and coordinate direction `dir : Fin 3` such that
`u + e_{dir} ∈ cube M_box`. Defined as `def` with `noncomputable` `Fintype` instance to prevent
kernel `whnf` unfolding of `cube M_box` combinators. -/
def BoxEdge (M_box : ℕ) : Type :=
  { p : cube M_box × Fin 3 // (p.1.1 + (Pi.single p.2 (1 : ℤ) : Site)) ∈ cube M_box }

noncomputable instance instFintypeBoxEdge (M_box : ℕ) : Fintype (BoxEdge M_box) := by
  classical
  unfold BoxEdge
  infer_instance

noncomputable instance instDecidableEqBoxEdge (M_box : ℕ) : DecidableEq (BoxEdge M_box) :=
  Classical.decEq _

/-- Homogeneous nearest-neighbor `EdgeGraph` on `cube M_box` at coupling `max β 0`. -/
noncomputable def boxEdgeGraph (β : ℝ) (M_box : ℕ) :
    RandomCurrentMeet.EdgeGraph (cube M_box) (BoxEdge M_box) where
  u e := e.1.1
  v e := ⟨e.1.1.1 + (Pi.single e.1.2 (1 : ℤ) : Site), e.2⟩
  K _ := max β 0
  K_nonneg _ := le_max_right β 0

/-- Edge-weighted subgraph of `boxEdgeGraph β M_box`. -/
noncomputable def boxSubEdgeGraph (M_box : ℕ) (K_sub : BoxEdge M_box → ℝ)
    (hK_nn : ∀ e, 0 ≤ K_sub e) :
    RandomCurrentMeet.EdgeGraph (cube M_box) (BoxEdge M_box) where
  u e := e.1.1
  v e := ⟨e.1.1.1 + (Pi.single e.1.2 (1 : ℤ) : Site), e.2⟩
  K := K_sub
  K_nonneg := hK_nn

/-- Open-edge adjacency in a single random current `n` on `G`. -/
def singleOpenAdj {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : RandomCurrentMeet.EdgeGraph V E) (n : RandomCurrentMeet.CurrentConfig E)
    (x y : V) : Prop :=
  ∃ e : E, (n e).isOpen = true ∧ ((G.u e = x ∧ G.v e = y) ∨ (G.u e = y ∧ G.v e = x))

open scoped Classical in
/-- Connected component of `v₀ : cube M_box` in a single current `n`, mapped to `Finset Site`. -/
noncomputable def singleCompSite (M_box : ℕ)
    (n : RandomCurrentMeet.CurrentConfig (BoxEdge M_box)) (v₀ : cube M_box) : Finset Site :=
  ((Finset.univ : Finset (cube M_box)).filter
    (fun w => Relation.ReflTransGen (singleOpenAdj (boxEdgeGraph 0 M_box) n) v₀ w)).map
    ⟨Subtype.val, Subtype.val_injective⟩

open scoped Classical in
/-- Concrete single-current component weight `G_{cube M_box}(0, x) * Pr^{0x}(D)` on `cube M_box`
with sources `{0, x}` (or `∅` when `x = 0`). -/
noncomputable def singleCurrentCompWeight (β : ℝ) (M_box : ℕ) {x : Site}
    (h0 : (0 : Site) ∈ cube M_box) (hx : x ∈ cube M_box) (D : Finset Site) : ℝ :=
  let G := boxEdgeGraph β M_box
  let v₀ : cube M_box := ⟨0, h0⟩
  let vx : cube M_box := ⟨x, hx⟩
  let A : Finset (cube M_box) := if v₀ = vx then ∅ else {v₀, vx}
  (∑ n : RandomCurrentMeet.CurrentConfig (BoxEdge M_box),
    if G.hasSources Finset.univ n A ∧ singleCompSite M_box n v₀ = D
    then G.currWeight Finset.univ n else 0) /
  ((2 : ℝ) ^ (-(Fintype.card (cube M_box) : ℤ)) *
    G.partFnOn Finset.univ Finset.univ (fun _ => true))

lemma singleCurrentCompWeight_nonneg (β : ℝ) (M_box : ℕ) {x : Site}
    (h0 : (0 : Site) ∈ cube M_box) (hx : x ∈ cube M_box) (D : Finset Site) :
    0 ≤ singleCurrentCompWeight β M_box h0 hx D := by
  unfold singleCurrentCompWeight
  dsimp only
  refine div_nonneg (Finset.sum_nonneg fun n _ => ?_) ?_
  · by_cases hcond : (boxEdgeGraph β M_box).hasSources Finset.univ n
        (if (⟨0, h0⟩ : cube M_box) = ⟨x, hx⟩ then ∅ else {⟨0, h0⟩, ⟨x, hx⟩}) ∧
        singleCompSite M_box n ⟨0, h0⟩ = D
    · rw [if_pos hcond]
      exact Finset.prod_nonneg fun e _ =>
        RandomCurrentMeet.EdgeState.weight_nonneg ((boxEdgeGraph β M_box).K_nonneg e) (n e)
    · rw [if_neg hcond]
  · exact mul_nonneg (by positivity) ((boxEdgeGraph β M_box).partFnOn_pos _ _ _).le

lemma singleCurrentCompWeight_eq_zero_of_not_subset (β : ℝ) (M_box : ℕ) {x : Site}
    (h0 : (0 : Site) ∈ cube M_box) (hx : x ∈ cube M_box) {D : Finset Site}
    (hnot : ¬ D ⊆ cube M_box) :
    singleCurrentCompWeight β M_box h0 hx D = 0 := by
  unfold singleCurrentCompWeight
  dsimp only
  have hsum : (∑ n : RandomCurrentMeet.CurrentConfig (BoxEdge M_box),
      if (boxEdgeGraph β M_box).hasSources Finset.univ n
          (if (⟨0, h0⟩ : cube M_box) = ⟨x, hx⟩ then ∅ else {⟨0, h0⟩, ⟨x, hx⟩}) ∧
        singleCompSite M_box n ⟨0, h0⟩ = D
      then (boxEdgeGraph β M_box).currWeight Finset.univ n else 0) = 0 := by
    refine Finset.sum_eq_zero fun n _ => ?_
    by_cases hcond : (boxEdgeGraph β M_box).hasSources Finset.univ n
        (if (⟨0, h0⟩ : cube M_box) = ⟨x, hx⟩ then ∅ else {⟨0, h0⟩, ⟨x, hx⟩}) ∧
        singleCompSite M_box n ⟨0, h0⟩ = D
    · exfalso
      apply hnot
      rw [← hcond.2]
      intro y hy
      rcases Finset.mem_map.mp hy with ⟨w, _, rfl⟩
      exact w.2
    · exact if_neg hcond
  rw [hsum, zero_div]

/-- Exact nearest-neighbor decomposition on `ℤ³`: `Adjacent a b` holds iff `b = a + e_d` or
`a = b + e_d` for some `d : Fin 3`. -/
lemma adjacent_iff_exists_dir (a b : Site) :
    Adjacent a b ↔
      ∃ d : Fin 3, b = a + (Pi.single d (1 : ℤ) : Site) ∨ a = b + (Pi.single d (1 : ℤ) : Site) := by
  unfold Adjacent
  rw [Fin.sum_univ_three]
  constructor
  · intro h
    have h0 := abs_nonneg (a 0 - b 0)
    have h1 := abs_nonneg (a 1 - b 1)
    have h2 := abs_nonneg (a 2 - b 2)
    have hcases : (|a 0 - b 0| = 1 ∧ a 1 = b 1 ∧ a 2 = b 2) ∨
        (a 0 = b 0 ∧ |a 1 - b 1| = 1 ∧ a 2 = b 2) ∨
        (a 0 = b 0 ∧ a 1 = b 1 ∧ |a 2 - b 2| = 1) := by
      by_cases c0 : |a 0 - b 0| = 0
      · have e0 : a 0 = b 0 := sub_eq_zero.mp (abs_eq_zero.mp c0)
        by_cases c1 : |a 1 - b 1| = 0
        · have e1 : a 1 = b 1 := sub_eq_zero.mp (abs_eq_zero.mp c1)
          exact Or.inr (Or.inr ⟨e0, e1, by omega⟩)
        · have v1 : |a 1 - b 1| = 1 := by omega
          have c2 : |a 2 - b 2| = 0 := by omega
          exact Or.inr (Or.inl ⟨e0, v1, sub_eq_zero.mp (abs_eq_zero.mp c2)⟩)
      · have v0 : |a 0 - b 0| = 1 := by omega
        have c1 : |a 1 - b 1| = 0 := by omega
        have c2 : |a 2 - b 2| = 0 := by omega
        exact Or.inl ⟨v0, sub_eq_zero.mp (abs_eq_zero.mp c1), sub_eq_zero.mp (abs_eq_zero.mp c2)⟩
    rcases hcases with ⟨v0, e1, e2⟩ | ⟨e0, v1, e2⟩ | ⟨e0, e1, v2⟩
    · refine ⟨0, ?_⟩
      rcases eq_or_eq_neg_of_abs_eq v0 with hpos | hneg
      · right; funext i; fin_cases i <;> simp <;> omega
      · left; funext i; fin_cases i <;> simp <;> omega
    · refine ⟨1, ?_⟩
      rcases eq_or_eq_neg_of_abs_eq v1 with hpos | hneg
      · right; funext i; fin_cases i <;> simp <;> omega
      · left; funext i; fin_cases i <;> simp <;> omega
    · refine ⟨2, ?_⟩
      rcases eq_or_eq_neg_of_abs_eq v2 with hpos | hneg
      · right; funext i; fin_cases i <;> simp <;> omega
      · left; funext i; fin_cases i <;> simp <;> omega
  · rintro ⟨d, hdir | hdir⟩
    · subst hdir; fin_cases d <;> simp
    · subst hdir; fin_cases d <;> simp

lemma adjacent_of_boxEdge (M_box : ℕ) (e : BoxEdge M_box) :
    Adjacent ((boxEdgeGraph 0 M_box).u e).1 ((boxEdgeGraph 0 M_box).v e).1 :=
  (adjacent_iff_exists_dir _ _).mpr ⟨e.1.2, Or.inl rfl⟩

/-- **Handshake source-connectivity theorem for a single random current:**
Whenever `singleCurrentCompWeight β M_box h0 hx D > 0`, the set `D ⊆ cube M_box` contains BOTH `0`
and `x`, and every site in `D` is connected to `0` inside `D` along nearest-neighbor lattice steps. -/
theorem mem_and_connected_of_singleCurrentCompWeight_pos {β : ℝ} {M_box : ℕ} {x : Site}
    {h0 : (0 : Site) ∈ cube M_box} {hx : x ∈ cube M_box} {D : Finset Site}
    (hpos : 0 < singleCurrentCompWeight β M_box h0 hx D) :
    D ⊆ cube M_box ∧ (0 : Site) ∈ D ∧ x ∈ D ∧
      ∀ y ∈ D, Relation.ReflTransGen (fun a b : Site => a ∈ D ∧ b ∈ D ∧ Adjacent a b) 0 y := by
  have hsub : D ⊆ cube M_box := by
    by_contra hnot
    rw [singleCurrentCompWeight_eq_zero_of_not_subset β M_box h0 hx hnot] at hpos
    exact lt_irrefl 0 hpos
  unfold singleCurrentCompWeight at hpos
  dsimp only at hpos
  set G := boxEdgeGraph β M_box
  set v₀ : cube M_box := ⟨0, h0⟩
  set vx : cube M_box := ⟨x, hx⟩
  set A : Finset (cube M_box) := if v₀ = vx then ∅ else {v₀, vx}
  have hden_pos : 0 < (2 : ℝ) ^ (-(Fintype.card (cube M_box) : ℤ)) *
      G.partFnOn Finset.univ Finset.univ (fun _ => true) :=
    mul_pos (by positivity) (G.partFnOn_pos _ _ _)
  have hex_n : ∃ n : RandomCurrentMeet.CurrentConfig (BoxEdge M_box),
      G.hasSources Finset.univ n A ∧ singleCompSite M_box n v₀ = D := by
    by_contra hall
    push Not at hall
    have hzero : (∑ n : RandomCurrentMeet.CurrentConfig (BoxEdge M_box),
        if G.hasSources Finset.univ n A ∧ singleCompSite M_box n v₀ = D
        then G.currWeight Finset.univ n else 0) = 0 := by
      refine Finset.sum_eq_zero fun n _ => if_neg fun hc => hall n hc.1 hc.2
    rw [hzero, zero_div] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨n, hsrc, hD_eq⟩ := hex_n
  set C₀ : Finset (cube M_box) :=
    Finset.univ.filter (fun w => Relation.ReflTransGen (singleOpenAdj (boxEdgeGraph 0 M_box) n) v₀ w)
  have hv₀_C₀ : v₀ ∈ C₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have h0_D : (0 : Site) ∈ D := by
    rw [← hD_eq]
    exact Finset.mem_map.mpr ⟨v₀, hv₀_C₀, rfl⟩
  have hvx_C₀ : vx ∈ C₀ := by
    by_cases heq : v₀ = vx
    · rwa [← heq]
    · by_contra hvx_not
      have hA_val : A = {v₀, vx} := if_neg heq
      let deg (w : cube M_box) : ℕ :=
        (Finset.univ.filter fun e : BoxEdge M_box => (n e).isOdd && decide (G.u e = w)).card +
        (Finset.univ.filter fun e : BoxEdge M_box => (n e).isOdd && decide (G.v e = w)).card
      have hdeg_odd_iff : ∀ w : cube M_box, Odd (deg w) ↔ w ∈ A := hsrc
      have hsum_odd : Odd (∑ w ∈ C₀, deg w) := by
        rw [← Finset.add_sum_erase C₀ deg hv₀_C₀]
        have hv₀_odd : Odd (deg v₀) := (hdeg_odd_iff v₀).mpr (by simp [hA_val])
        have herase_even : Even (∑ w ∈ C₀.erase v₀, deg w) := by
          refine Finset.even_sum _ fun w hw => Nat.not_odd_iff_even.mp ?_
          rw [hdeg_odd_iff, hA_val]
          intro hmem
          rcases Finset.mem_insert.mp hmem with rfl | hsingle
          · exact (Finset.mem_erase.mp hw).1 rfl
          · rw [Finset.mem_singleton.mp hsingle] at hw
            exact hvx_not (Finset.mem_of_mem_erase hw)
        exact hv₀_odd.add_even herase_even
      have hsum_even : Even (∑ w ∈ C₀, deg w) := by
        have hcount : ∀ (f : BoxEdge M_box → cube M_box),
            (∑ w ∈ C₀, (Finset.univ.filter fun e : BoxEdge M_box =>
              (n e).isOdd && decide (f e = w)).card) =
            ∑ e ∈ Finset.univ.filter (fun e : BoxEdge M_box => (n e).isOdd),
              if f e ∈ C₀ then 1 else 0 := by
          intro f
          simp_rw [Finset.card_eq_sum_ones]
          have h1 : ∀ w : cube M_box,
              (∑ _e ∈ Finset.univ.filter (fun e : BoxEdge M_box => (n e).isOdd && decide (f e = w)), (1 : ℕ)) =
              ∑ e ∈ Finset.univ.filter (fun e : BoxEdge M_box => (n e).isOdd),
                if f e = w then 1 else 0 := by
            intro w
            rw [← Finset.sum_filter]
            congr 1
            ext e
            simp [Bool.and_eq_true]
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases hmem : f e ∈ C₀
          · rw [Finset.sum_eq_single (f e)]
            · simp [hmem]
            · intro b _ hb; simp [hb.symm]
            · intro habs; exact absurd hmem habs
          · rw [if_neg hmem]
            refine Finset.sum_eq_zero fun b hb => if_neg ?_
            intro hfb; rw [← hfb] at hb; exact hmem hb
        have htot : (∑ w ∈ C₀, deg w) =
            ∑ e ∈ Finset.univ.filter (fun e : BoxEdge M_box => (n e).isOdd),
              ((if G.u e ∈ C₀ then 1 else 0) + (if G.v e ∈ C₀ then 1 else 0)) := by
          dsimp [deg]
          rw [Finset.sum_add_distrib, hcount G.u, hcount G.v, ← Finset.sum_add_distrib]
        rw [htot]
        refine Finset.even_sum _ fun e he => ?_
        have hodd : (n e).isOdd = true := (Finset.mem_filter.mp he).2
        have hopen : (n e).isOpen = true := by
          cases hne : n e <;> simp [hne, RandomCurrentMeet.EdgeState.isOdd] at hodd
          simp [RandomCurrentMeet.EdgeState.isOpen]
        have hu_eq : (boxEdgeGraph 0 M_box).u e = G.u e := rfl
        have hv_eq : (boxEdgeGraph 0 M_box).v e = G.v e := rfl
        have hadj_uv : singleOpenAdj (boxEdgeGraph 0 M_box) n (G.u e) (G.v e) :=
          ⟨e, hopen, Or.inl ⟨hu_eq, hv_eq⟩⟩
        have hadj_vu : singleOpenAdj (boxEdgeGraph 0 M_box) n (G.v e) (G.u e) :=
          ⟨e, hopen, Or.inr ⟨hu_eq, hv_eq⟩⟩
        have hiff : G.u e ∈ C₀ ↔ G.v e ∈ C₀ := by
          simp only [C₀, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hu => hu.tail hadj_uv, fun hv => hv.tail hadj_vu⟩
        by_cases hu : G.u e ∈ C₀
        · have hv : G.v e ∈ C₀ := hiff.mp hu
          simp [hu, hv]
        · have hv : G.v e ∉ C₀ := fun h => hu (hiff.mpr h)
          simp [hu, hv]
      exact (Nat.not_even_iff_odd.mpr hsum_odd) hsum_even
  have hx_D : x ∈ D := by
    rw [← hD_eq]
    exact Finset.mem_map.mpr ⟨vx, hvx_C₀, rfl⟩
  refine ⟨hsub, h0_D, hx_D, ?_⟩
  intro y hy
  rw [← hD_eq] at hy
  rcases Finset.mem_map.mp hy with ⟨w, hw, rfl⟩
  have hpath := (Finset.mem_filter.mp hw).2
  have hind : ∀ z : cube M_box,
      Relation.ReflTransGen (singleOpenAdj (boxEdgeGraph 0 M_box) n) v₀ z →
      z.1 ∈ D ∧ Relation.ReflTransGen (fun a b : Site => a ∈ D ∧ b ∈ D ∧ Adjacent a b) 0 z.1 := by
    intro z hz
    induction hz with
    | refl => exact ⟨h0_D, Relation.ReflTransGen.refl⟩
    | @tail b c hvb hbc ih =>
      have hc_D : c.1 ∈ D := by
        rw [← hD_eq]
        exact Finset.mem_map.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvb.tail hbc⟩, rfl⟩
      have hadj : Adjacent b.1 c.1 := by
        rcases hbc with ⟨e, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact adjacent_of_boxEdge M_box e
        · have h := adjacent_of_boxEdge M_box e
          unfold Adjacent at h ⊢
          exact Eq.trans (Finset.sum_congr rfl fun i _ => abs_sub_comm _ _) h
      exact ⟨hc_D, ih.2.tail ⟨ih.1, hc_D, hadj⟩⟩
  exact (hind w hpath).2

/-- Exact Hamiltonian identity between `boxEdgeGraph β M_box` and `Core.interaction` at `β ≥ 0`. -/
lemma boxEdgeGraph_hamOn_eq_interaction {β : ℝ} (hβ : 0 ≤ β) (M_box : ℕ)
    (σ : cube M_box → Bool) :
    (boxEdgeGraph β M_box).hamOn Finset.univ σ =
      interaction (fun u v : cube M_box => coupling β u.1 v.1) (fun _ => 0) σ := by
  unfold RandomCurrentMeet.EdgeGraph.hamOn interaction
  simp only [zero_mul, Finset.sum_const_zero, add_zero, boxEdgeGraph, max_eq_left hβ,
    RandomCurrentMeet.EdgeGraph.edgeSpin, coupling]
  have hdisj : ∀ (a b : Site),
      ¬ ((∃ d : Fin 3, b = a + (Pi.single d (1 : ℤ) : Site)) ∧
         (∃ d : Fin 3, a = b + (Pi.single d (1 : ℤ) : Site))) := by
    rintro a b ⟨⟨d₁, hd₁⟩, ⟨d₂, hd₂⟩⟩
    have hsum1 : ∑ i : Fin 3, (b i - a i) = 1 := by
      subst hd₁; fin_cases d₁ <;> simp [Fin.sum_univ_three]
    have hsum2 : ∑ i : Fin 3, (b i - a i) = -1 := by
      subst hd₂; fin_cases d₂ <;> simp [Fin.sum_univ_three]
    omega
  have hiff : ∀ (a b : Site), Adjacent a b ↔
      (∃ d : Fin 3, b = a + (Pi.single d (1 : ℤ) : Site)) ∨
      (∃ d : Fin 3, a = b + (Pi.single d (1 : ℤ) : Site)) := by
    intro a b
    rw [adjacent_iff_exists_dir]
    exact ⟨fun ⟨d, h⟩ => h.elim (fun h1 => Or.inl ⟨d, h1⟩) (fun h2 => Or.inr ⟨d, h2⟩),
      fun h => h.elim (fun ⟨d, h1⟩ => ⟨d, Or.inl h1⟩) (fun ⟨d, h2⟩ => ⟨d, Or.inr h2⟩)⟩
  have huniq : ∀ (a b : Site) (d₁ d₂ : Fin 3),
      b = a + (Pi.single d₁ (1 : ℤ) : Site) →
      b = a + (Pi.single d₂ (1 : ℤ) : Site) → d₁ = d₂ := by
    intro a b d₁ d₂ h1 h2
    by_contra hne
    have hval : (a + (Pi.single d₁ (1 : ℤ) : Site)) d₁ =
        (a + (Pi.single d₂ (1 : ℤ) : Site)) d₁ := by rw [← h1, ← h2]
    simp [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hval
  have hhalf : ∑ a : cube M_box, ∑ b : cube M_box,
      (if ∃ d : Fin 3, b.1 = a.1 + (Pi.single d (1 : ℤ) : Site) then β else 0) *
        (spin (σ a) * spin (σ b)) =
      ∑ e : BoxEdge M_box,
        β * (spin (σ e.1.1) * spin (σ ⟨e.1.1.1 + (Pi.single e.1.2 (1 : ℤ) : Site), e.2⟩)) := by
    have hdir_sum : ∀ (a b : cube M_box),
        (if ∃ d : Fin 3, b.1 = a.1 + (Pi.single d (1 : ℤ) : Site) then β else 0) *
          (spin (σ a) * spin (σ b)) =
        ∑ d : Fin 3,
          if b.1 = a.1 + (Pi.single d (1 : ℤ) : Site)
          then β * (spin (σ a) * spin (σ b)) else 0 := by
      intro a b
      by_cases hex : ∃ d : Fin 3, b.1 = a.1 + (Pi.single d (1 : ℤ) : Site)
      · obtain ⟨d₀, hd₀⟩ := hex
        rw [if_pos ⟨d₀, hd₀⟩, Finset.sum_eq_single d₀]
        · simp [hd₀]
        · intro d _ hd; exact if_neg fun h' => hd (huniq a.1 b.1 d d₀ h' hd₀)
        · intro habs; exact absurd (Finset.mem_univ d₀) habs
      · rw [if_neg hex, zero_mul]
        exact (Finset.sum_eq_zero fun d _ => if_neg fun hd => hex ⟨d, hd⟩).symm
    simp_rw [hdir_sum]
    have hinner : ∀ p : cube M_box × Fin 3,
        (∑ b : cube M_box,
          if b.1 = p.1.1 + (Pi.single p.2 (1 : ℤ) : Site)
          then β * (spin (σ p.1) * spin (σ b)) else 0) =
        if hp : (p.1.1 + (Pi.single p.2 (1 : ℤ) : Site)) ∈ cube M_box
        then β * (spin (σ p.1) * spin (σ ⟨p.1.1 + (Pi.single p.2 (1 : ℤ) : Site), hp⟩))
        else 0 := by
      intro p
      by_cases hp : (p.1.1 + (Pi.single p.2 (1 : ℤ) : Site)) ∈ cube M_box
      · rw [dif_pos hp, Finset.sum_eq_single ⟨p.1.1 + (Pi.single p.2 (1 : ℤ) : Site), hp⟩]
        · simp
        · intro b _ hb; exact if_neg fun hval => hb (Subtype.ext hval)
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · rw [dif_neg hp]
        refine Finset.sum_eq_zero fun b _ => if_neg ?_
        intro hval; apply hp; rw [← hval]; exact b.2
    have hswap : (∑ a : cube M_box, ∑ b : cube M_box, ∑ d : Fin 3,
        if b.1 = a.1 + (Pi.single d (1 : ℤ) : Site)
        then β * (spin (σ a) * spin (σ b)) else 0) =
        ∑ p : cube M_box × Fin 3, ∑ b : cube M_box,
          if b.1 = p.1.1 + (Pi.single p.2 (1 : ℤ) : Site)
          then β * (spin (σ p.1) * spin (σ b)) else 0 := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [hswap]
    simp_rw [hinner]
    let P_edge (p : cube M_box × Fin 3) : Prop :=
      (p.1.1 + (Pi.single p.2 (1 : ℤ) : Site)) ∈ cube M_box
    rw [← Finset.sum_filter_of_ne (p := P_edge)]
    · refine Finset.sum_bij
        (fun p hp => (⟨p, (Finset.mem_filter.mp hp).2⟩ : BoxEdge M_box))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun e _ => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, rfl⟩)
        (fun p hp => dif_pos (Finset.mem_filter.mp hp).2)
    · intro p _ hzero
      by_cases hp : P_edge p
      · exact hp
      · exfalso; exact hzero (dif_neg hp)
  have hsplit : ∑ a : cube M_box, ∑ b : cube M_box,
      (if Adjacent a.1 b.1 then β else 0) * (spin (σ a) * spin (σ b)) =
      (∑ a : cube M_box, ∑ b : cube M_box,
        (if ∃ d : Fin 3, b.1 = a.1 + (Pi.single d (1 : ℤ) : Site) then β else 0) *
          (spin (σ a) * spin (σ b))) +
      (∑ a : cube M_box, ∑ b : cube M_box,
        (if ∃ d : Fin 3, a.1 = b.1 + (Pi.single d (1 : ℤ) : Site) then β else 0) *
          (spin (σ a) * spin (σ b))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h1 := hiff a.1 b.1
    have h2 := hdisj a.1 b.1
    by_cases hp : ∃ d : Fin 3, b.1 = a.1 + (Pi.single d (1 : ℤ) : Site)
    · have hq : ¬ ∃ d : Fin 3, a.1 = b.1 + (Pi.single d (1 : ℤ) : Site) := fun h => h2 ⟨hp, h⟩
      have hadj : Adjacent a.1 b.1 := h1.mpr (Or.inl hp)
      simp [hadj, hp, hq]
    · by_cases hq : ∃ d : Fin 3, a.1 = b.1 + (Pi.single d (1 : ℤ) : Site)
      · have hadj : Adjacent a.1 b.1 := h1.mpr (Or.inr hq)
        simp [hadj, hp, hq]
      · have hnot : ¬ Adjacent a.1 b.1 := fun h => (h1.mp h).elim hp hq
        simp [hnot, hp, hq]
  have hsymm : (∑ a : cube M_box, ∑ b : cube M_box,
      (if ∃ d : Fin 3, a.1 = b.1 + (Pi.single d (1 : ℤ) : Site) then β else 0) *
        (spin (σ a) * spin (σ b))) =
      ∑ a : cube M_box, ∑ b : cube M_box,
        (if ∃ d : Fin 3, b.1 = a.1 + (Pi.single d (1 : ℤ) : Site) then β else 0) *
          (spin (σ a) * spin (σ b)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  rw [hsplit, hsymm, hhalf]
  unfold BoxEdge
  ring

/-- Fundamental spin-expansion identity for `EdgeGraph`: summing `currWeight` over all currents
with sources `A` equals `2^{-|V|} * ∑_σ exp(hamOn univ σ) * ∏_{v ∈ A} spin(σ v)`. -/
theorem sum_currWeight_hasSources_eq {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (G : RandomCurrentMeet.EdgeGraph V E) (A : Finset V) :
    (∑ n : RandomCurrentMeet.CurrentConfig E,
      if G.hasSources Finset.univ n A then G.currWeight Finset.univ n else 0) =
    (2 : ℝ) ^ (-(Fintype.card V : ℤ)) *
      ∑ σ : V → Bool, Real.exp (G.hamOn Finset.univ σ) * ∏ v ∈ A, spin (σ v) := by
  have hexp_prod : ∀ σ : V → Bool,
      Real.exp (G.hamOn Finset.univ σ) =
      ∑ n : RandomCurrentMeet.CurrentConfig E,
        G.currWeight Finset.univ n *
          ∏ e : E, (if (n e).isOdd then G.edgeSpin e σ else 1) := by
    intro σ
    unfold RandomCurrentMeet.EdgeGraph.hamOn RandomCurrentMeet.EdgeGraph.currWeight
    rw [Real.exp_sum]
    have hedge : ∀ e : E, Real.exp (G.K e * G.edgeSpin e σ) =
        ∑ s : RandomCurrentMeet.EdgeState,
          s.weight (G.K e) * (if s.isOdd then G.edgeSpin e σ else 1) := by
      intro e
      have hbeq : G.edgeSpin e σ = spin (σ (G.u e) == σ (G.v e)) :=
        (spin_beq (σ (G.u e)) (σ (G.v e))).symm
      rw [hbeq, ← RandomCurrentMeet.EdgeState.sum_spin_eq_exp]
    simp_rw [hedge]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.prod_mul_distrib]
  simp_rw [hexp_prod, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hpull : (2 : ℝ) ^ (-(Fintype.card V : ℤ)) *
      (∑ σ : V → Bool,
        (G.currWeight Finset.univ n *
          (∏ e : E, if (n e).isOdd = true then G.edgeSpin e σ else 1)) *
          ∏ v ∈ A, spin (σ v)) =
      G.currWeight Finset.univ n *
        ((2 : ℝ) ^ (-(Fintype.card V : ℤ)) *
          ∑ σ : V → Bool,
            (∏ e : E, if (n e).isOdd = true then G.edgeSpin e σ else 1) *
              ∏ v ∈ A, spin (σ v)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => by ring
  rw [hpull]
  let m (x : V) : ℕ :=
    ((Finset.univ.filter fun e : E => (n e).isOdd && decide (G.u e = x)).card +
     (Finset.univ.filter fun e : E => (n e).isOdd && decide (G.v e = x)).card) +
    (if x ∈ A then 1 else 0)
  have hmono_eq : ∀ σ : V → Bool,
      (∏ e : E, if (n e).isOdd = true then G.edgeSpin e σ else 1) * (∏ v ∈ A, spin (σ v)) =
      ∏ x : V, spin (σ x) ^ m x := by
    intro σ
    have hA_prod : (∏ v ∈ A, spin (σ v)) = ∏ x : V, spin (σ x) ^ (if x ∈ A then 1 else 0) := by
      have h1 : (∏ v ∈ A, spin (σ v)) = ∏ x : V, if x ∈ A then spin (σ x) else 1 := by
        rw [← Finset.prod_filter (p := fun x : V => x ∈ A) (f := fun x => spin (σ x))]
        congr 1; ext x; simp
      rw [h1]
      refine Finset.prod_congr rfl fun x _ => ?_
      by_cases hx : x ∈ A <;> simp [hx]
    have hedge_prod : (∏ e : E, if (n e).isOdd = true then G.edgeSpin e σ else 1) =
        ∏ x : V, spin (σ x) ^
          ((Finset.univ.filter fun e : E => (n e).isOdd && decide (G.u e = x)).card +
           (Finset.univ.filter fun e : E => (n e).isOdd && decide (G.v e = x)).card) := by
      have hfactor : ∀ (f : E → V),
          (∏ e : E, if (n e).isOdd = true then spin (σ (f e)) else 1) =
          ∏ x : V, spin (σ x) ^
            (Finset.univ.filter fun e : E => (n e).isOdd && decide (f e = x)).card := by
        intro f
        have h1 : ∀ e : E,
            (if (n e).isOdd = true then spin (σ (f e)) else 1) =
            ∏ x : V, spin (σ x) ^ (if (n e).isOdd && decide (f e = x) then 1 else 0) := by
          intro e
          by_cases ho : (n e).isOdd = true
          · rw [if_pos ho, Finset.prod_eq_single (f e)]
            · simp [ho]
            · intro x _ hx; simp [ho, hx.symm]
            · intro habs; exact absurd (Finset.mem_univ _) habs
          · rw [if_neg ho]
            exact (Finset.prod_eq_one fun x _ => by simp [ho]).symm
        simp_rw [h1]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun x _ => ?_
        rw [Finset.prod_pow_eq_pow_sum]
        congr 1
        rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
      have hsplit_uv : (∏ e : E, if (n e).isOdd = true then G.edgeSpin e σ else 1) =
          (∏ e : E, if (n e).isOdd = true then spin (σ (G.u e)) else 1) *
          (∏ e : E, if (n e).isOdd = true then spin (σ (G.v e)) else 1) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun e _ => ?_
        dsimp [RandomCurrentMeet.EdgeGraph.edgeSpin]
        by_cases ho : (n e).isOdd = true <;> simp [ho]
      rw [hsplit_uv, hfactor G.u, hfactor G.v, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun x _ => (pow_add _ _ _).symm
    rw [hedge_prod, hA_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun x _ => (pow_add _ _ _).symm
  simp_rw [hmono_eq]
  have hchar : (∑ σ : V → Bool, ∏ x : V, spin (σ x) ^ m x) =
      ∏ x : V, ((1 : ℝ) ^ m x + (-1 : ℝ) ^ m x) := by
    have hpi : (∏ x : V, ∑ b : Bool, spin b ^ m x) = ∑ σ : V → Bool, ∏ x : V, spin (σ x) ^ m x := by
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    rw [← hpi]
    refine Finset.prod_congr rfl fun x _ => ?_
    simp [spin]
  rw [hchar]
  by_cases hsrc : G.hasSources Finset.univ n A
  · rw [if_pos hsrc]
    have hall_even : ∀ x : V, Even (m x) := by
      intro x
      dsimp [m]
      by_cases hx : x ∈ A
      · rw [if_pos hx]
        exact ((hsrc x).mpr hx).add_odd odd_one
      · rw [if_neg hx, add_zero]
        exact Nat.not_odd_iff_even.mp fun ho => hx ((hsrc x).mp ho)
    have hprod2 : (∏ x : V, ((1 : ℝ) ^ m x + (-1 : ℝ) ^ m x)) = (2 : ℝ) ^ Fintype.card V := by
      have hterm : ∀ x : V, (1 : ℝ) ^ m x + (-1 : ℝ) ^ m x = 2 := by
        intro x
        rw [one_pow, (hall_even x).neg_one_pow]
        norm_num
      simp_rw [hterm, Finset.prod_const, Finset.card_univ]
    rw [hprod2, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero,
      mul_one]
  · rw [if_neg hsrc]
    unfold RandomCurrentMeet.EdgeGraph.hasSources at hsrc
    push Not at hsrc
    obtain ⟨x₀, hx₀⟩ := hsrc
    have hodd_x₀ : Odd (m x₀) := by
      dsimp [m]
      by_cases hxA : x₀ ∈ A
      · rw [if_pos hxA]
        have hnot_odd : ¬ Odd ((Finset.univ.filter fun e => (n e).isOdd && decide (G.u e = x₀)).card +
            (Finset.univ.filter fun e => (n e).isOdd && decide (G.v e = x₀)).card) := fun ho => by
          tauto
        exact (Nat.not_odd_iff_even.mp hnot_odd).add_odd odd_one
      · rw [if_neg hxA, add_zero]
        by_contra hnot_odd
        tauto
    have hzero : (∏ x : V, ((1 : ℝ) ^ m x + (-1 : ℝ) ^ m x)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ x₀) ?_
      rw [one_pow, hodd_x₀.neg_one_pow]
      norm_num
    rw [hzero, mul_zero, mul_zero]

lemma partFnOn_univ_eq {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (G : RandomCurrentMeet.EdgeGraph V E) (σ₀ : V → Bool) :
    G.partFnOn Finset.univ Finset.univ σ₀ =
      ∑ σ : V → Bool, Real.exp (G.hamOn Finset.univ σ) := by
  unfold RandomCurrentMeet.EdgeGraph.partFnOn
  refine Fintype.sum_equiv
    ((Equiv.subtypeUnivEquiv (Finset.mem_univ : ∀ x : V, x ∈ (Finset.univ : Finset V))).arrowCongr
      (Equiv.refl Bool)) _ _ fun τ => ?_
  congr 2
  funext x
  simp [Equiv.arrowCongr, Equiv.subtypeUnivEquiv]

private lemma sum_univ_congr_fintype {α : Type*} {inst1 inst2 : Fintype α} (f g : α → ℝ)
    (h : ∀ x, f x = g x) :
    @Finset.sum α ℝ _ (@Finset.univ α inst1) f = @Finset.sum α ℝ _ (@Finset.univ α inst2) g := by
  obtain rfl : inst1 = inst2 := Subsingleton.elim inst1 inst2
  exact Finset.sum_congr rfl fun x _ => h x

private lemma ite_true_any {α : Type*} {p : Prop} {inst : Decidable p} (hp : p) (a b : α) :
    @ite α p inst a b = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse h => exact absurd hp h

private lemma ite_false_any {α : Type*} {p : Prop} {inst : Decidable p} (hp : ¬ p) (a b : α) :
    @ite α p inst a b = b := by
  cases inst with
  | isTrue h => exact absurd h hp
  | isFalse _ => rfl

private lemma dite_true_any {α : Sort*} {p : Prop} {inst : Decidable p} (hp : p)
    (t : p → α) (e : ¬ p → α) :
    @dite α p inst t e = t hp := by
  cases inst with
  | isTrue _ => rfl
  | isFalse h => exact absurd hp h

private lemma dite_false_any {α : Sort*} {p : Prop} {inst : Decidable p} (hp : ¬ p)
    (t : p → α) (e : ¬ p → α) :
    @dite α p inst t e = e hp := by
  cases inst with
  | isTrue h => exact absurd h hp
  | isFalse _ => rfl

private lemma boxExpect_zero_eq_div (β : ℝ) (Λ : Finset Site) (F : (Site → Bool) → ℝ) :
    boxExpect β Λ 0 F =
      (∑ σ : Λ → Bool,
        Real.exp (interaction (fun u v : Λ => coupling β u.1 v.1) (fun _ => 0) σ) *
          F (extend Λ σ)) /
      (∑ σ : Λ → Bool,
        Real.exp (interaction (fun u v : Λ => coupling β u.1 v.1) (fun _ => 0) σ)) := by
  unfold boxExpect gibbsMean partitionFn weight
  have hg0 : (fun u : Λ => (0 : Site → ℝ) u.1) = (fun _ => 0) := rfl
  rw [hg0]

private lemma prod_spin_le_one {V : Type*} (A : Finset V) (σ : V → Bool) :
    ∏ v ∈ A, spin (σ v) ≤ 1 := by
  have habs : |∏ v ∈ A, spin (σ v)| = 1 := by
    rw [Finset.abs_prod]
    refine Finset.prod_eq_one fun v _ => ?_
    cases σ v <;> norm_num [spin]
  exact (le_abs_self _).trans habs.le

private theorem abstract_sum_compWeight_le_one {V E α : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [DecidableEq α]
    (G : RandomCurrentMeet.EdgeGraph V E) (A : Finset V)
    (comp : RandomCurrentMeet.CurrentConfig E → α) (P_set : Finset α)
    (hmem : ∀ n, comp n ∈ P_set) :
    (∑ D ∈ P_set,
      (∑ n : RandomCurrentMeet.CurrentConfig E,
        if G.hasSources Finset.univ n A ∧ comp n = D
        then G.currWeight Finset.univ n else 0) /
      ((2 : ℝ) ^ (-(Fintype.card V : ℤ)) *
        G.partFnOn Finset.univ Finset.univ (fun _ => true))) ≤ 1 := by
  rw [← Finset.sum_div]
  have hden_pos : 0 < (2 : ℝ) ^ (-(Fintype.card V : ℤ)) *
      G.partFnOn Finset.univ Finset.univ (fun _ => true) :=
    mul_pos (by positivity) (G.partFnOn_pos _ _ _)
  rw [div_le_one hden_pos, Finset.sum_comm]
  have hcollapse :
      (∑ n : RandomCurrentMeet.CurrentConfig E,
        ∑ D ∈ P_set,
          if G.hasSources Finset.univ n A ∧ comp n = D
          then G.currWeight Finset.univ n else 0) =
      ∑ n : RandomCurrentMeet.CurrentConfig E,
        if G.hasSources Finset.univ n A then G.currWeight Finset.univ n else 0 := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_eq_single (comp n)]
    · by_cases hs : G.hasSources Finset.univ n A <;> simp [hs]
    · intro D _ hD; exact if_neg fun hc => hD hc.2.symm
    · intro habs; exact absurd (hmem n) habs
  rw [hcollapse, sum_currWeight_hasSources_eq G A, partFnOn_univ_eq G (fun _ => true)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => ?_) (by positivity)
  calc Real.exp (G.hamOn Finset.univ σ) * ∏ v ∈ A, spin (σ v)
      ≤ Real.exp (G.hamOn Finset.univ σ) * 1 :=
        mul_le_mul_of_nonneg_left (prod_spin_le_one A σ) (Real.exp_pos _).le
    _ = Real.exp (G.hamOn Finset.univ σ) := mul_one _

/-- Total mass of `singleCurrentCompWeight β M_box h0 hx` over `(cube M_box).powerset` is at most `1`. -/
theorem sum_singleCurrentCompWeight_le_one (β : ℝ) (M_box : ℕ) {x : Site}
    (h0 : (0 : Site) ∈ cube M_box) (hx : x ∈ cube M_box) :
    ∑ D ∈ (cube M_box).powerset, singleCurrentCompWeight β M_box h0 hx D ≤ 1 := by
  have hmem : ∀ n : RandomCurrentMeet.CurrentConfig (BoxEdge M_box),
      singleCompSite M_box n ⟨0, h0⟩ ∈ (cube M_box).powerset := by
    intro n
    rw [Finset.mem_powerset]
    intro y hy
    rcases Finset.mem_map.mp hy with ⟨w, _, rfl⟩
    exact w.2
  generalize (cube M_box).powerset = P_set at hmem ⊢
  exact abstract_sum_compWeight_le_one (boxEdgeGraph β M_box) _
    (fun n => singleCompSite M_box n ⟨0, h0⟩) P_set hmem

/-- **Unconditional probability bound `collapsedConnectProb ≤ 1`:**
On any `EdgeGraph`, `G.collapsedConnectProb U L B ≤ 1` (used in Lemma B.3 when `q = 0`). -/
theorem collapsedConnectProb_le_one {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (G : RandomCurrentMeet.EdgeGraph V E) (U L B : Finset V) :
    G.collapsedConnectProb U L B ≤ 1 := by
  unfold RandomCurrentMeet.EdgeGraph.collapsedConnectProb
  dsimp only
  set Ei := G.interiorEdges U L
  set I := U \ L
  have hden_pos : 0 < (2 : ℝ) ^ (-(2 * I.card : ℤ)) * G.partFnOn Ei I (fun _ => true) ^ 2 :=
    mul_pos (by positivity) (sq_pos_of_pos (G.partFnOn_pos Ei I _))
  rw [div_le_one hden_pos]
  let isLocalEven (n : RandomCurrentMeet.CurrentConfig E) : Prop :=
    (∀ e ∉ Ei, n e = .closed) ∧
    (∀ x ∈ I, ¬ Odd ((Ei.filter fun e => (n e).isOdd && decide (G.u e = x)).card +
                     (Ei.filter fun e => (n e).isOdd && decide (G.v e = x)).card))
  have hsingle : (∑ n : RandomCurrentMeet.CurrentConfig E,
      if isLocalEven n then G.currWeight Ei n else 0) =
      (2 : ℝ) ^ (-(I.card : ℤ)) * G.partFnOn Ei I (fun _ => true) := by
    unfold RandomCurrentMeet.EdgeGraph.partFnOn
    have hexp_Ei : ∀ τ : I → Bool,
        Real.exp (G.hamOn Ei (fun x => if h : x ∈ I then τ ⟨x, h⟩ else true)) =
        ∑ n : RandomCurrentMeet.CurrentConfig E,
          if ∀ e ∉ Ei, n e = .closed then
            G.currWeight Ei n *
              ∏ e ∈ Ei, (if (n e).isOdd then
                G.edgeSpin e (fun x => if h : x ∈ I then τ ⟨x, h⟩ else true) else 1)
          else 0 := by
      intro τ
      let στ : V → Bool := fun x => if h : x ∈ I then τ ⟨x, h⟩ else true
      unfold RandomCurrentMeet.EdgeGraph.hamOn RandomCurrentMeet.EdgeGraph.currWeight
      rw [Real.exp_sum, ← Finset.prod_coe_sort Ei]
      have hedge : ∀ e : ↥Ei, Real.exp (G.K e.1 * G.edgeSpin e.1 στ) =
          ∑ s : RandomCurrentMeet.EdgeState,
            s.weight (G.K e.1) * (if s.isOdd then G.edgeSpin e.1 στ else 1) := by
        intro e
        have hbeq : G.edgeSpin e.1 στ = spin (στ (G.u e.1) == στ (G.v e.1)) :=
          (spin_beq (στ (G.u e.1)) (στ (G.v e.1))).symm
        rw [hbeq, ← RandomCurrentMeet.EdgeState.sum_spin_eq_exp]
      change (∏ e : ↥Ei, Real.exp (G.K e.1 * G.edgeSpin e.1 στ)) = _
      simp_rw [hedge]
      rw [Fintype.prod_sum, ← Finset.sum_filter]
      let extCfg (f : ↥Ei → RandomCurrentMeet.EdgeState) : RandomCurrentMeet.CurrentConfig E :=
        fun e => if he : e ∈ Ei then f ⟨e, he⟩ else .closed
      refine Finset.sum_bij (fun f _ => extCfg f)
        (fun f _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he => dif_neg he⟩)
        (fun f₁ _ f₂ _ heq => funext fun ⟨e, he⟩ => by
          have := congrFun heq e; simp only [extCfg, dif_pos he] at this; exact this)
        (fun n hn => ⟨fun e => n e.1, Finset.mem_univ _, funext fun e => by
          dsimp only [extCfg]
          by_cases he : e ∈ Ei
          · exact dif_pos he
          · rw [dif_neg he, (Finset.mem_filter.mp hn).2 e he]⟩)
        (fun f _ => ?_)
      rw [← Finset.prod_mul_distrib, ← Finset.prod_coe_sort Ei]
      refine Finset.prod_congr rfl fun ⟨e, he⟩ _ => ?_
      simp only [extCfg, dif_pos he]; rfl
    simp_rw [hexp_Ei]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hcl : ∀ e ∉ Ei, n e = .closed
    · simp_rw [if_pos hcl]
      have hpull : (2 : ℝ) ^ (-(I.card : ℤ)) *
          (∑ τ : I → Bool, G.currWeight Ei n *
            ∏ e ∈ Ei, (if (n e).isOdd = true then
              G.edgeSpin e (fun x => if h : x ∈ I then τ ⟨x, h⟩ else true) else 1)) =
          G.currWeight Ei n *
            ((2 : ℝ) ^ (-(I.card : ℤ)) *
              ∑ τ : I → Bool, ∏ e ∈ Ei, (if (n e).isOdd = true then
                G.edgeSpin e (fun x => if h : x ∈ I then τ ⟨x, h⟩ else true) else 1)) := by
        rw [← Finset.mul_sum]; ring
      rw [hpull]
      let degI (x : I) : ℕ :=
        (Ei.filter fun e => (n e).isOdd && decide (G.u e = x.1)).card +
        (Ei.filter fun e => (n e).isOdd && decide (G.v e = x.1)).card
      have hmonoI : ∀ τ : I → Bool,
          (∏ e ∈ Ei, if (n e).isOdd = true then
            G.edgeSpin e (fun x => if h : x ∈ I then τ ⟨x, h⟩ else true) else 1) =
          ∏ x : I, spin (τ x) ^ degI x := by
        intro τ
        have hfac : ∀ (f : E → V),
            (∏ e ∈ Ei, if (n e).isOdd = true then
              spin (if h : f e ∈ I then τ ⟨f e, h⟩ else true) else 1) =
            ∏ x : I, spin (τ x) ^ (Ei.filter fun e => (n e).isOdd && decide (f e = x.1)).card := by
          intro f
          have h1 : ∀ e ∈ Ei,
              (if (n e).isOdd = true then
                spin (if h : f e ∈ I then τ ⟨f e, h⟩ else true) else 1) =
              ∏ x : I, spin (τ x) ^ (if (n e).isOdd && decide (f e = x.1) then 1 else 0) := by
            intro e _
            by_cases ho : (n e).isOdd = true
            · rw [if_pos ho]
              by_cases hfI : f e ∈ I
              · rw [dif_pos hfI, Finset.prod_eq_single ⟨f e, hfI⟩]
                · simp [ho]
                · intro x _ hx
                  have hne : f e ≠ x.1 := fun hval => hx (Subtype.ext hval.symm)
                  simp [ho, hne]
                · intro habs; exact absurd (Finset.mem_univ _) habs
              · rw [dif_neg hfI]
                have hs1 : spin true = 1 := rfl
                rw [hs1]
                refine (Finset.prod_eq_one fun x _ => ?_).symm
                have hne : f e ≠ x.1 := fun hval => hfI (hval ▸ x.2)
                simp [ho, hne]
            · rw [if_neg ho]
              exact (Finset.prod_eq_one fun x _ => by simp [ho]).symm
          rw [Finset.prod_congr rfl h1, Finset.prod_comm]
          refine Finset.prod_congr rfl fun x _ => ?_
          rw [Finset.prod_pow_eq_pow_sum]
          congr 1
          rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
        have hsplit : (∏ e ∈ Ei, if (n e).isOdd = true then
            G.edgeSpin e (fun x => if h : x ∈ I then τ ⟨x, h⟩ else true) else 1) =
            (∏ e ∈ Ei, if (n e).isOdd = true then
              spin (if h : G.u e ∈ I then τ ⟨G.u e, h⟩ else true) else 1) *
            (∏ e ∈ Ei, if (n e).isOdd = true then
              spin (if h : G.v e ∈ I then τ ⟨G.v e, h⟩ else true) else 1) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun e _ => ?_
          dsimp [RandomCurrentMeet.EdgeGraph.edgeSpin]
          by_cases ho : (n e).isOdd = true <;> simp [ho]
        rw [hsplit, hfac G.u, hfac G.v, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun x _ => (pow_add _ _ _).symm
      simp_rw [hmonoI]
      have hcharI : (∑ τ : I → Bool, ∏ x : I, spin (τ x) ^ degI x) =
          ∏ x : I, ((1 : ℝ) ^ degI x + (-1 : ℝ) ^ degI x) := by
        have hpi : (∏ x : I, ∑ b : Bool, spin b ^ degI x) =
            ∑ τ : I → Bool, ∏ x : I, spin (τ x) ^ degI x := by
          rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
        rw [← hpi]
        refine Finset.prod_congr rfl fun x _ => ?_
        simp [spin]
      rw [hcharI]
      by_cases hev : ∀ x ∈ I, ¬ Odd ((Ei.filter fun e => (n e).isOdd && decide (G.u e = x)).card +
          (Ei.filter fun e => (n e).isOdd && decide (G.v e = x)).card)
      · have his : isLocalEven n := ⟨hcl, hev⟩
        rw [if_pos his]
        have hprod2 : (∏ x : I, ((1 : ℝ) ^ degI x + (-1 : ℝ) ^ degI x)) = (2 : ℝ) ^ I.card := by
          have hterm : ∀ x : I, (1 : ℝ) ^ degI x + (-1 : ℝ) ^ degI x = 2 := by
            intro x
            have heven : Even (degI x) := Nat.not_odd_iff_even.mp (hev x.1 x.2)
            rw [one_pow, heven.neg_one_pow]; norm_num
          simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
        rw [hprod2, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          neg_add_cancel, zpow_zero, mul_one]
      · have hnot : ¬ isLocalEven n := fun h => hev h.2
        rw [if_neg hnot]
        push Not at hev
        obtain ⟨x₀, hx₀I, hodd₀⟩ := hev
        have hzero : (∏ x : I, ((1 : ℝ) ^ degI x + (-1 : ℝ) ^ degI x)) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ ⟨x₀, hx₀I⟩) ?_
          change (1 : ℝ) ^ degI ⟨x₀, hx₀I⟩ + (-1 : ℝ) ^ degI ⟨x₀, hx₀I⟩ = 0
          rw [one_pow, hodd₀.neg_one_pow]; norm_num
        rw [hzero, mul_zero, mul_zero]
    · have hnot : ¬ isLocalEven n := fun h => hcl h.1
      simp_rw [if_neg hcl, if_neg hnot, Finset.sum_const_zero, mul_zero]
  have hle_prod :
      (∑ n₁ : RandomCurrentMeet.CurrentConfig E, ∑ n₂ : RandomCurrentMeet.CurrentConfig E,
        if (∀ e ∉ Ei, n₁ e = .closed ∧ n₂ e = .closed) ∧
           (∀ x ∈ I, ¬ Odd ((Ei.filter fun e => (n₁ e).isOdd && decide (G.u e = x)).card +
                            (Ei.filter fun e => (n₁ e).isOdd && decide (G.v e = x)).card)) ∧
           (∀ x ∈ I, ¬ Odd ((Ei.filter fun e => (n₂ e).isOdd && decide (G.u e = x)).card +
                            (Ei.filter fun e => (n₂ e).isOdd && decide (G.v e = x)).card)) ∧
           G.setsConnectedIn Ei n₁ n₂ B L
        then G.currWeight Ei n₁ * G.currWeight Ei n₂ else 0) ≤
      (∑ n₁ : RandomCurrentMeet.CurrentConfig E, if isLocalEven n₁ then G.currWeight Ei n₁ else 0) *
      (∑ n₂ : RandomCurrentMeet.CurrentConfig E, if isLocalEven n₂ then G.currWeight Ei n₂ else 0) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun n₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n₂ _ => ?_
    by_cases hfull : (∀ e ∉ Ei, n₁ e = .closed ∧ n₂ e = .closed) ∧
        (∀ x ∈ I, ¬ Odd ((Ei.filter fun e => (n₁ e).isOdd && decide (G.u e = x)).card +
                         (Ei.filter fun e => (n₁ e).isOdd && decide (G.v e = x)).card)) ∧
        (∀ x ∈ I, ¬ Odd ((Ei.filter fun e => (n₂ e).isOdd && decide (G.u e = x)).card +
                         (Ei.filter fun e => (n₂ e).isOdd && decide (G.v e = x)).card)) ∧
        G.setsConnectedIn Ei n₁ n₂ B L
    · have h1 : isLocalEven n₁ := ⟨fun e he => (hfull.1 e he).1, hfull.2.1⟩
      have h2 : isLocalEven n₂ := ⟨fun e he => (hfull.1 e he).2, hfull.2.2.1⟩
      rw [if_pos hfull, if_pos h1, if_pos h2]
    · rw [if_neg hfull]
      refine mul_nonneg ?_ ?_
      · by_cases h1 : isLocalEven n₁
        · rw [if_pos h1]
          exact Finset.prod_nonneg fun e _ =>
            RandomCurrentMeet.EdgeState.weight_nonneg (G.K_nonneg e) _
        · rw [if_neg h1]
      · by_cases h2 : isLocalEven n₂
        · rw [if_pos h2]
          exact Finset.prod_nonneg fun e _ =>
            RandomCurrentMeet.EdgeState.weight_nonneg (G.K_nonneg e) _
        · rw [if_neg h2]
  refine hle_prod.trans (le_of_eq ?_)
  rw [hsingle]
  have hpow : (2 : ℝ) ^ (-(I.card : ℤ)) * (2 : ℝ) ^ (-(I.card : ℤ)) =
      (2 : ℝ) ^ (-(2 * I.card : ℤ)) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; omega
  calc ((2 : ℝ) ^ (-(I.card : ℤ)) * G.partFnOn Ei I (fun _ => true)) *
        ((2 : ℝ) ^ (-(I.card : ℤ)) * G.partFnOn Ei I (fun _ => true))
      = ((2 : ℝ) ^ (-(I.card : ℤ)) * (2 : ℝ) ^ (-(I.card : ℤ))) *
          G.partFnOn Ei I (fun _ => true) ^ 2 := by ring
    _ = (2 : ℝ) ^ (-(2 * I.card : ℤ)) * G.partFnOn Ei I (fun _ => true) ^ 2 := by rw [hpow]

/-! ### 3. Named Prior-Paper & Sibling Hypotheses -/

/-- **Lemma B.1 (`meet:several`)** matching `RandomCurrentMeet.lemma_B_1_meet_several` verbatim
(proved in sibling module `RandomCurrentMeet.lean`). -/
def LemB1MeetSeveral : Prop :=
  ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : RandomCurrentMeet.EdgeGraph V E) {k : ℕ}
    (U L B : Fin k → Finset V),
    (∀ i j : Fin k, i ≠ j → Disjoint (U i) (U j)) →
    (∀ i : Fin k, L i ⊆ U i) →
    (∀ (i : Fin k) (e : E),
      (G.u e ∈ U i ∧ G.v e ∉ U i → G.u e ∈ L i) ∧
      (G.v e ∈ U i ∧ G.u e ∉ U i → G.v e ∈ L i)) →
    (∀ i : Fin k, B i ⊆ U i \ L i) →
    ∀ (v₀ vx : V),
    (∀ i : Fin k, v₀ ∉ U i \ L i) →
    (∀ i : Fin k, vx ∉ U i \ L i) →
    let A : Finset V := if v₀ = vx then ∅ else {v₀, vx}
    G.twoCurrentEventWeight A
      (fun n₁ n₂ => ∀ i : Fin k, ∃ b ∈ B i, G.connectedIn Finset.univ n₁ n₂ v₀ b) /
    ((2 : ℝ) ^ (-(2 * Fintype.card V : ℤ)) * G.partFnOn Finset.univ Finset.univ (fun _ => true) ^ 2) ≤
    ∏ i : Fin k, G.collapsedConnectProb (U i) (L i) (B i)

/-- `FiniteGraph` corresponding to a bond-weighted subgraph `K_sub` of `boxEdgeGraph β M_box`. -/
noncomputable def boxSubFiniteGraph (M_box : ℕ) (K_sub : BoxEdge M_box → ℝ)
    (hK_nn : ∀ e, 0 ≤ K_sub e) : FiniteGraph (cube M_box) where
  J a b :=
    ∑ e : BoxEdge M_box,
      if ((boxEdgeGraph 0 M_box).u e = a ∧ (boxEdgeGraph 0 M_box).v e = b) ∨
         ((boxEdgeGraph 0 M_box).u e = b ∧ (boxEdgeGraph 0 M_box).v e = a)
      then K_sub e else 0
  symm a b := by
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : ((boxEdgeGraph 0 M_box).u e = a ∧ (boxEdgeGraph 0 M_box).v e = b) ∨
        ((boxEdgeGraph 0 M_box).u e = b ∧ (boxEdgeGraph 0 M_box).v e = a)
    · have h' : ((boxEdgeGraph 0 M_box).u e = b ∧ (boxEdgeGraph 0 M_box).v e = a) ∨
          ((boxEdgeGraph 0 M_box).u e = a ∧ (boxEdgeGraph 0 M_box).v e = b) := h.symm
      simp [h, h']
    · have h' : ¬ (((boxEdgeGraph 0 M_box).u e = b ∧ (boxEdgeGraph 0 M_box).v e = a) ∨
          ((boxEdgeGraph 0 M_box).u e = a ∧ (boxEdgeGraph 0 M_box).v e = b)) := fun hv => h hv.symm
      simp [h, h']
  nonneg a b := Finset.sum_nonneg fun e _ => by
    by_cases h : ((boxEdgeGraph 0 M_box).u e = a ∧ (boxEdgeGraph 0 M_box).v e = b) ∨
        ((boxEdgeGraph 0 M_box).u e = b ∧ (boxEdgeGraph 0 M_box).v e = a)
    · rw [if_pos h]; exact hK_nn e
    · rw [if_neg h]
  diag a := by
    refine Finset.sum_eq_zero fun e _ => if_neg ?_
    rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · have hadj := adjacent_of_boxEdge M_box e
      rw [hu, hv] at hadj; unfold Adjacent at hadj; simp at hadj
    · have hadj := adjacent_of_boxEdge M_box e
      rw [hu, hv] at hadj; unfold Adjacent at hadj; simp at hadj

/-- Collapsed-boundary local `FiniteGraph` `J_i` on `(U \ L) ⊕ Unit` (`Sum.inr ()` = wired boundary
vertex `g_i` representing `L`), matching version 3 Lemma B.3. -/
noncomputable def collapsedLocalFiniteGraph (M_box : ℕ) (K_sub : BoxEdge M_box → ℝ)
    (hK_nn : ∀ e, 0 ≤ K_sub e) (U L : Finset (cube M_box)) :
    FiniteGraph (↥(U \ L) ⊕ Unit) where
  J p q :=
    match p, q with
    | Sum.inl a, Sum.inl b => (boxSubFiniteGraph M_box K_sub hK_nn).J a.1 b.1
    | Sum.inl a, Sum.inr () =>
        ∑ w ∈ L, (boxSubFiniteGraph M_box K_sub hK_nn).J a.1 w
    | Sum.inr (), Sum.inl b =>
        ∑ w ∈ L, (boxSubFiniteGraph M_box K_sub hK_nn).J w b.1
    | Sum.inr (), Sum.inr () => 0
  symm p q := by
    rcases p with a | ⟨⟩ <;> rcases q with b | ⟨⟩
    · exact (boxSubFiniteGraph M_box K_sub hK_nn).symm a.1 b.1
    · exact Finset.sum_congr rfl fun w _ => (boxSubFiniteGraph M_box K_sub hK_nn).symm a.1 w
    · exact Finset.sum_congr rfl fun w _ => (boxSubFiniteGraph M_box K_sub hK_nn).symm w b.1
    · rfl
  nonneg p q := by
    rcases p with a | ⟨⟩ <;> rcases q with b | ⟨⟩
    · exact (boxSubFiniteGraph M_box K_sub hK_nn).nonneg a.1 b.1
    · exact Finset.sum_nonneg fun w _ => (boxSubFiniteGraph M_box K_sub hK_nn).nonneg a.1 w
    · exact Finset.sum_nonneg fun w _ => (boxSubFiniteGraph M_box K_sub hK_nn).nonneg w b.1
    · exact le_rfl
  diag p := by
    rcases p with a | ⟨⟩
    · exact (boxSubFiniteGraph M_box K_sub hK_nn).diag a.1
    · rfl

/-- Subcube vertex subset `{w : cube M_box | w.1 ∈ closedCube y R_sub}`, kept opaque to prevent
`whnf` unfolding of `cube M_box` combinators during `isDefEq`. -/
noncomputable def boxSubCube (M_box : ℕ) (y : Site) (R_sub : ℕ) : Finset (cube M_box) :=
  Finset.univ.filter fun w => w.1 ∈ closedCube y R_sub

lemma mem_boxSubCube_iff {M_box : ℕ} {y : Site} {R_sub : ℕ} {w : cube M_box} :
    w ∈ boxSubCube M_box y R_sub ↔ w.1 ∈ closedCube y R_sub := by
  unfold boxSubCube; simp

attribute [irreducible] boxSubCube

/-- Inner boundary of `boxSubCube M_box y R_sub` inside `cube M_box`, kept opaque to prevent
`whnf` unfolding of `cube M_box` combinators during `isDefEq`. -/
noncomputable def boxSubBdry (M_box : ℕ) (y : Site) (R_sub : ℕ) : Finset (cube M_box) :=
  (boxSubCube M_box y R_sub).filter fun w => ∃ z : Site, Adjacent w.1 z ∧ z ∉ closedCube y R_sub

lemma mem_boxSubBdry_iff {M_box : ℕ} {y : Site} {R_sub : ℕ} {w : cube M_box} :
    w ∈ boxSubBdry M_box y R_sub ↔
      w ∈ boxSubCube M_box y R_sub ∧ ∃ z : Site, Adjacent w.1 z ∧ z ∉ closedCube y R_sub := by
  unfold boxSubBdry; exact Finset.mem_filter

attribute [irreducible] boxSubBdry

/-- Uniform weight on `Q` embedded into the interior of a collapsed-boundary graph `(U \ L) ⊕ Unit`. -/
noncomputable def collapsedEmb {M_box : ℕ} (U L : Finset (cube M_box)) (Q : Finset Site) :
    (↥(U \ L) ⊕ Unit) → ℝ :=
  Sum.elim (fun a => uniformWeight Q a.1.1) (fun _ => 0)

/-- Indicator weight on the wired ghost vertex `Sum.inr ()` of `(U \ L) ⊕ Unit`. -/
def collapsedGhost {M_box : ℕ} (U L : Finset (cube M_box)) :
    (↥(U \ L) ⊕ Unit) → ℝ :=
  Sum.elim (fun _ => 0) (fun _ => 1)

open scoped Classical in
/-- **Collapsed-boundary band-cut and target-connection estimates (version 3 Lemma B.3):**
discharged completely in `Proofs/AppB_B3Collapsed.lean` (`ordered_A3_therm_56_collapsed_of_huang`)
from `Stage1PublishedInputs`, `HuangPositivePrediction`, and `HuangVisitMoments`. -/
def OrderedA3Therm56Collapsed (δ : ℝ) : Prop :=
  ∃ (cstar ν₀ C_0 : ℝ), 0 < cstar ∧ 0 < ν₀ ∧ 1 ≤ C_0 ∧
    (∀ M_loss : ℝ, 1 ≤ M_loss → ∃ C_M : ℝ, 1 ≤ C_M ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        0 ≤ β ∧
        let N := firstExcessScale β δ
        ∀ (M_box : ℕ) (y : Site) (r : ℕ),
          64 ≤ r → (r : ℝ) ≤ cstar * (N : ℝ) →
          closedCube y r ⊆ cube M_box →
          let U : Finset (cube M_box) := boxSubCube M_box y (r / 4)
          let L : Finset (cube M_box) := boxSubBdry M_box y (r / 4)
          let ι_box : Site → Option (cube M_box) :=
            fun z => if hz : z ∈ cube M_box then some ⟨z, hz⟩ else none
          let F_box := boxSubFiniteGraph M_box (fun _ => max β 0) (fun _ => le_max_right _ _)
          ∀ (K_sub : BoxEdge M_box → ℝ) (hK_nn : ∀ e, 0 ≤ K_sub e),
            (∀ e, K_sub e ≤ max β 0) →
            let J_box := boxSubFiniteGraph M_box K_sub hK_nn
            let J_edge := boxSubEdgeGraph M_box K_sub hK_nn
            let J_col := collapsedLocalFiniteGraph M_box K_sub hK_nn U L
            let embCol (Q : Finset Site) : (↥(U \ L) ⊕ Unit) → ℝ := collapsedEmb U L Q
            let embBox (Q : Finset Site) : cube M_box → ℝ := fun w => uniformWeight Q w.1
            (∀ (ϱ₀ m : ℕ), ϱ₀ ≤ m → 1 ≤ m → 16 * m ≤ r / 4 →
              bandLoss F_box J_box ι_box y m ν₀ ≤ M_loss →
              J_edge.collapsedConnectProb U L (boxSubCube M_box y ϱ₀) ≤
                C_M * (criticalA m)⁻¹ *
                  ∑ a : ↥(U \ L), uniformWeight (bandSet y m) a.1.1 *
                    (J_col.pair (Sum.inl a) (Sum.inr ())) ^ 2) ∧
            (∀ (m : ℕ), 1 ≤ m → 16 * m ≤ r / 4 →
              bandLoss F_box J_box ι_box y m ν₀ ≤ M_loss →
              ∀ (α_in α_out : (↥(U \ L) ⊕ Unit) → ℝ),
                (∀ p, 0 ≤ α_in p) → (∀ p, 0 ≤ α_out p) →
                (∀ a : ↥(U \ L), m < supDist a.1.1 y → α_in (Sum.inl a) = 0) →
                α_in (Sum.inr ()) = 0 →
                (∀ a : ↥(U \ L), supDist a.1.1 y < 8 * m → α_out (Sum.inl a) = 0) →
                J_col.pairMeasure α_in α_out ≤
                  C_M * J_col.pairMeasure α_in (embCol (bandSet y m)) *
                    J_col.pairMeasure (embCol (bandSet y m)) α_out / criticalA m) ∧
            (∀ a : ↥(U \ L), 2 * supDist a.1.1 y ≤ r / 4 →
              0 ≤ J_col.pair (Sum.inl a) (Sum.inr ()) ∧
              J_col.pair (Sum.inl a) (Sum.inr ()) ≤ C_0 * √(criticalA r)) ∧
            (∀ (m : ℕ) (Q₁ : Finset Site), 1 ≤ m → 16 * m ≤ r / 4 →
              (∀ z ∈ Q₁, supDist z y ≤ m) →
              0 ≤ J_col.pairMeasure (embCol Q₁) (embCol (bandSet y m)) ∧
              J_col.pairMeasure (embCol Q₁) (embCol (bandSet y m)) ≤ C_0 * criticalA m) ∧
            (∀ (Q₁ Q₂ : Finset Site),
              (∀ z ∈ Q₁, 2 * supDist z y ≤ r / 4) →
              (∀ z ∈ Q₂, 2 * supDist z y ≤ r / 4) →
              0 ≤ J_box.pairMeasure (embBox Q₁) (embBox Q₂) ∧
              0 ≤ J_col.pairMeasure (embCol Q₁) (embCol Q₂) ∧
              J_col.pairMeasure (embCol Q₁) (embCol Q₂) ≤
                J_box.pairMeasure (embBox Q₁) (embBox Q₂) + C_0 * criticalA r))

open scoped Classical in
/-- Additional hypotheses for B.2 through B.6. They include Huang's Bhattacharyya overlap
inequality `(9.2)` and the intermediate cube-visit implication.
(`ordered_A3_therm_56_collapsed` has been discharged in `Proofs/AppB_B3Collapsed.lean`.) -/
structure CapacityInputs (δ : ℝ) : Prop where
  /-- **`Huang` Lemma 14.1 / eq. `(9.2)` (v3 source l. 1111):** finite-box covariance bound in terms
  of the single-current component weight and the Bhattacharyya overlap of `+`/`-` boundary marginals
  on `D`. The component-dependent Cauchy–Schwarz + spin-flip step (`paper.tex:1114–1115`) is
  discharged locally in `AppB_HuangCS.bhattacharyya_le_plusBoxExpect_exp`. -/
  huang_14_1_9_2_bhattacharyya : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
    ∀ (x : Site) (M_box : ℕ) (h0 : (0 : Site) ∈ cube M_box) (hx : x ∈ cube M_box),
      plusBoxCov β (cube M_box) 0 x ≤
        ∑ D ∈ (cube M_box).powerset,
          singleCurrentCompWeight β M_box h0 hx D *
            ∑ s : D → Bool,
              √(boxMarginalPlus β (cube M_box) D s * boxMarginalMinus β (cube M_box) D s)
  /-- Intermediate cube-visit implication for Lemma B.4, public v3.
  It uses the large free box from the capacity setup and the product
  estimate on all terminal subgraphs. -/
  cube_visit_reduction :
    ∀ (cstar ν₀ : ℝ), 0 < cstar → 0 < ν₀ →
      ∀ (B : ℝ), 1 ≤ B →
        ∃ (D₀ M_loss C_clock : ℝ), 0 ≤ D₀ ∧ 1 ≤ M_loss ∧ 1 ≤ C_clock ∧
          ∀ (δ₁ : ℝ), 0 < δ₁ →
            ∃ (K₁ : ℕ) (ε_cap η_min c₁_lt : ℝ),
              1 ≤ K₁ ∧ 0 < ε_cap ∧ 0 < η_min ∧ 0 < c₁_lt ∧
              ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
                0 ≤ β ∧
                let N := firstExcessScale β δ
                ∀ (M_box r K : ℕ) (κ₁ : ℝ),
                  64 ≤ r → (r : ℝ) ≤ c₁_lt * (N : ℝ) →
                  1 ≤ K → 0 < κ₁ → ((K₁ : ℝ) + 500) * κ₁ < 1 / 4 →
                  C_clock ≤ Real.exp (K : ℝ) →
                  let ϱ₀ : ℕ := ⌊(2 : ℝ) ^ (-(18 * (K + 2) : ℤ)) * κ₁ * (r : ℝ)⌋₊
                  1 ≤ ϱ₀ → 2 ≤ η_min * ((2 ^ 36 * ϱ₀ : ℕ) : ℝ) →
                  ∀ {k : ℕ} (y : Fin k → Site) (x : Site)
                    (h0 : (0 : Site) ∈ cube M_box) (hx : x ∈ cube M_box),
                    1 ≤ k →
                    (∀ i j : Fin k, i ≠ j → 18 * r ≤ supDist (y i) (y j)) →
                    (∀ i : Fin k, 3 * r ≤ supDist (y i) 0 ∧ 3 * r ≤ supDist (y i) x) →
                    (∀ i : Fin k, closedCube (y i) r ⊆ cube M_box) →
                    (∀ i : Fin k, AppBB10.AdmissibleAt β (AppBB10.ordFirstExcessScale β (δ / 8)) M_box (y i)) →
                    let F_box := boxSubFiniteGraph M_box (fun _ => max β 0) (fun _ => le_max_right _ _)
                    let ι_box : Site → Option (cube M_box) :=
                      fun z => if hz : z ∈ cube M_box then some ⟨z, hz⟩ else none
                    let v_rad (j : Fin K) : ℕ := 2 ^ (18 * (j.1 + 2)) * ϱ₀
                    let embBox (Q : Finset Site) : cube M_box → ℝ := fun w => uniformWeight Q w.1
                    (∀ (K_sub : BoxEdge M_box → ℝ) (hK_nn : ∀ e, 0 ≤ K_sub e),
                      (∀ e, K_sub e ≤ max β 0) →
                      let J_box := boxSubFiniteGraph M_box K_sub hK_nn
                      let J_edge := boxSubEdgeGraph M_box K_sub hK_nn
                      let goodBands : Finset (Fin k × Fin K) :=
                        Finset.univ.filter fun iv =>
                          bandLoss F_box J_box ι_box (y iv.1) (v_rad iv.2 / 64) ν₀ ≤ M_loss ∧
                          bandLoss F_box J_box ι_box (y iv.1) (64 * v_rad iv.2) ν₀ ≤ M_loss ∧
                          J_box.pairMeasure (embBox (bandSet (y iv.1) (v_rad iv.2 / 64)))
                            (embBox (bandSet (y iv.1) (64 * v_rad iv.2))) /
                            criticalA (v_rad iv.2) < δ₁
                      (1 / 32 : ℝ) * ((k * K : ℕ) : ℝ) ≤ (goodBands.card : ℝ) →
                      let v₀ : cube M_box := ⟨0, h0⟩
                      let vx : cube M_box := ⟨x, hx⟩
                      let A : Finset (cube M_box) := if v₀ = vx then ∅ else {v₀, vx}
                      let B_sub (i : Fin k) : Finset (cube M_box) := boxSubCube M_box (y i) ϱ₀
                      J_edge.twoCurrentEventWeight A
                        (fun n₁ n₂ => ∀ i : Fin k, ∃ b ∈ B_sub i,
                          J_edge.connectedIn Finset.univ n₁ n₂ v₀ b) /
                      ((2 : ℝ) ^ (-(2 * Fintype.card (cube M_box) : ℤ)) *
                        J_edge.partFnOn Finset.univ Finset.univ (fun _ => true) ^ 2) ≤
                        Real.exp (-((D₀ + 2) * ((k * K : ℕ) : ℝ)))) →
                    let isLowCapAt (D : Finset Site) : Prop :=
                      ∀ (i : Fin k),
                        (D ∩ closedCube (y i) ϱ₀).Nonempty ∧
                        ∀ (j : Fin K) (π : Site → ℝ),
                          (∀ z, 0 ≤ π z) →
                          (∀ z, z ∉ D ∩ closedCube (y i) (K₁ * v_rad j) → π z = 0) →
                          (∑ z ∈ D ∩ closedCube (y i) (K₁ * v_rad j), π z = 1) →
                          (criticalA (v_rad j) / ε_cap) ≤
                            F_box.pairMeasure (fun w => π w.1) (fun w => π w.1)
                    (∑ D ∈ (cube M_box).powerset.filter (fun D => isLowCapAt D),
                      singleCurrentCompWeight β M_box h0 hx D) ≤
                      (4 / 3 : ℝ) * Real.exp (-(B * ((k * K : ℕ) : ℝ)))

/-! ### 4. Lattice Geometry Helpers & Appendix B.2 Proofs (`Lem B.3`, `Lem B.4`, `Prop B.2`) -/

private lemma natAbs_le_supNorm' (x : Site) (i : Fin 3) : (x i).natAbs ≤ supNorm x :=
  Finset.le_sup (f := fun j : Fin 3 => (x j).natAbs) (Finset.mem_univ i)

private lemma supNorm_le_iff' (x : Site) (m : ℕ) :
    supNorm x ≤ m ↔ ∀ i : Fin 3, (x i).natAbs ≤ m := by
  refine ⟨fun h i => (natAbs_le_supNorm' x i).trans h, fun h => Finset.sup_le fun i _ => h i⟩

private lemma mem_closedCube_iff_supDist (z w : Site) (R : ℕ) :
    w ∈ closedCube z R ↔ supDist w z ≤ R := by
  unfold supDist
  rw [supNorm_le_iff']
  unfold closedCube
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  rw [Finset.mem_Icc, Pi.sub_apply]
  omega

private lemma supDist_comm (x y : Site) : supDist x y = supDist y x := by
  unfold supDist
  apply le_antisymm
  · rw [supNorm_le_iff']
    intro i; have := natAbs_le_supNorm' (y - x) i; rw [Pi.sub_apply] at this ⊢; omega
  · rw [supNorm_le_iff']
    intro i; have := natAbs_le_supNorm' (x - y) i; rw [Pi.sub_apply] at this ⊢; omega

private lemma supDist_triangle (x y z : Site) :
    supDist x z ≤ supDist x y + supDist y z := by
  unfold supDist
  rw [supNorm_le_iff']
  intro i
  have h1 := natAbs_le_supNorm' (x - y) i
  have h2 := natAbs_le_supNorm' (y - z) i
  rw [Pi.sub_apply] at h1 h2 ⊢
  omega

private lemma supDist_le_one_of_adjacent {x y : Site} (h : Adjacent x y) :
    supDist x y ≤ 1 := by
  rcases (adjacent_iff_exists_dir x y).mp h with ⟨d, rfl | rfl⟩
  · rw [supDist, supNorm_le_iff']
    intro i; fin_cases d <;> fin_cases i <;> simp
  · rw [supDist, supNorm_le_iff']
    intro i; fin_cases d <;> fin_cases i <;> simp

private lemma closedCube_subset_closedCube {y z : Site} {r₁ r₂ : ℕ}
    (h : supDist y z + r₁ ≤ r₂) :
    closedCube y r₁ ⊆ closedCube z r₂ := by
  intro w hw
  rw [mem_closedCube_iff_supDist] at hw ⊢
  exact (supDist_triangle w y z).trans (by omega)

private lemma mem_bandSet_supDist {y z : Site} {m : ℕ} (hz : z ∈ bandSet y m) :
    2 * m ≤ supDist z y ∧ supDist z y ≤ 6 * m := by
  unfold bandSet at hz
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hz
  refine ⟨?_, (mem_closedCube_iff_supDist y z (6 * m)).mp h1⟩
  by_contra hlt
  push Not at hlt
  apply h2
  unfold openCube
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Ioo]
  have hi := natAbs_le_supNorm' (z - y) i
  rw [Pi.sub_apply] at hi
  have hlt' : (z i - y i).natAbs < 2 * m := hi.trans_lt hlt
  omega

/-- Inductive band-cut chain helper for Lemma B.3 Step 3 (`q ≥ 1` ordered radii `v_0 < ... < v_{q-1}`). -/
private theorem band_cut_chain_induction {C_M C_64 C_base0 : ℝ}
    (hCM : 1 ≤ C_M) (hC64 : 1 ≤ C_64) (hCb : 1 ≤ C_base0) :
    ∀ (q : ℕ) (hq : 1 ≤ q)
      (gI gO gStep A_v : Fin q → ℝ),
      (∀ d, 0 ≤ gI d) → (∀ d, 0 ≤ gO d) → (∀ d, 0 ≤ gStep d) → (∀ d, 0 < A_v d) →
      (∀ d : Fin q, gI d ≤ (C_M * C_64) * (gStep d / A_v d) * gO d) →
      (∀ (d : ℕ) (hd : d + 1 < q),
        gO ⟨d, Nat.lt_of_succ_lt hd⟩ ≤ C_M * C_base0 * gI ⟨d + 1, hd⟩) →
      gI ⟨0, Nat.pos_of_ne_zero (by omega)⟩ ≤
        (∏ d : Fin q, ((C_M ^ 2 * C_64 * C_base0) * (gStep d / A_v d))) *
          C_base0 ^ q * gO ⟨q - 1, Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) Nat.one_pos⟩ := by
  intro q
  induction q with
  | zero => intro hq; omega
  | succ m ih =>
    intro _ gI gO gStep A_v hgI hgO hgS hAv hcut1 hcut2
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · change gI 0 ≤ (∏ d : Fin 1, ((C_M ^ 2 * C_64 * C_base0) * (gStep d / A_v d))) *
        C_base0 ^ 1 * gO 0
      rw [Fin.prod_univ_one, pow_one]
      have h0 : gI 0 ≤ (C_M * C_64) * (gStep 0 / A_v 0) * gO 0 := hcut1 0
      have hCM_sq : C_M ≤ C_M ^ 2 := by nlinarith
      have hcoef : C_M * C_64 ≤ (C_M ^ 2 * C_64 * C_base0) * C_base0 := by
        have h1 : C_M * C_64 ≤ C_M ^ 2 * C_64 := mul_le_mul_of_nonneg_right hCM_sq (by linarith)
        have h2 : (1 : ℝ) ≤ C_base0 * C_base0 := by nlinarith
        calc C_M * C_64 = (C_M * C_64) * 1 := (mul_one _).symm
          _ ≤ (C_M ^ 2 * C_64) * (C_base0 * C_base0) :=
              mul_le_mul h1 h2 zero_le_one (by positivity)
          _ = (C_M ^ 2 * C_64 * C_base0) * C_base0 := by ring
      have hnn : 0 ≤ (gStep 0 / A_v 0) * gO 0 :=
        mul_nonneg (div_nonneg (hgS 0) (hAv 0).le) (hgO 0)
      calc gI 0
          ≤ (C_M * C_64) * ((gStep 0 / A_v 0) * gO 0) := by
            linarith [mul_assoc (C_M * C_64) (gStep 0 / A_v 0) (gO 0)]
        _ ≤ ((C_M ^ 2 * C_64 * C_base0) * C_base0) * ((gStep 0 / A_v 0) * gO 0) :=
            mul_le_mul_of_nonneg_right hcoef hnn
        _ = (C_M ^ 2 * C_64 * C_base0) * (gStep 0 / A_v 0) * C_base0 * gO 0 := by ring
    · have hm1 : 1 ≤ m := hm_pos
      have h0_fin : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = 0 := rfl
      let gI' (d : Fin m) : ℝ := gI d.succ
      let gO' (d : Fin m) : ℝ := gO d.succ
      let gS' (d : Fin m) : ℝ := gStep d.succ
      let Av' (d : Fin m) : ℝ := A_v d.succ
      have htail := ih hm1 gI' gO' gS' Av'
        (fun d => hgI d.succ) (fun d => hgO d.succ) (fun d => hgS d.succ) (fun d => hAv d.succ)
        (fun d => hcut1 d.succ)
        (fun d hd => hcut2 (d + 1) (Nat.succ_lt_succ hd))
      have h0_step : gI 0 ≤
          ((C_M ^ 2 * C_64 * C_base0) * (gStep 0 / A_v 0)) * C_base0 * gI' ⟨0, hm_pos⟩ := by
        have hc1 : gI 0 ≤ (C_M * C_64) * (gStep 0 / A_v 0) * gO 0 := hcut1 0
        have hc2 : gO 0 ≤ C_M * C_base0 * gI ⟨1, Nat.succ_lt_succ hm_pos⟩ :=
          hcut2 0 (Nat.succ_lt_succ hm_pos)
        have hpref_nn : 0 ≤ (C_M * C_64) * (gStep 0 / A_v 0) :=
          mul_nonneg (by positivity) (div_nonneg (hgS 0) (hAv 0).le)
        have hstep_a := hc1.trans (mul_le_mul_of_nonneg_left hc2 hpref_nn)
        have hstep_b : (C_M * C_64) * (gStep 0 / A_v 0) *
            (C_M * C_base0 * gI ⟨1, Nat.succ_lt_succ hm_pos⟩) ≤
            ((C_M ^ 2 * C_64 * C_base0) * (gStep 0 / A_v 0)) * C_base0 * gI' ⟨0, hm_pos⟩ := by
          have hg1_nn : 0 ≤ gI ⟨1, Nat.succ_lt_succ hm_pos⟩ := hgI _
          have hdiv_nn : 0 ≤ gStep 0 / A_v 0 := div_nonneg (hgS 0) (hAv 0).le
          have hCb_le : C_base0 ≤ C_base0 * C_base0 := by nlinarith
          have hg1_eq : gI' ⟨0, hm_pos⟩ = gI ⟨1, Nat.succ_lt_succ hm_pos⟩ := rfl
          rw [hg1_eq]
          calc (C_M * C_64) * (gStep 0 / A_v 0) *
                (C_M * C_base0 * gI ⟨1, Nat.succ_lt_succ hm_pos⟩)
              = C_base0 * (C_M ^ 2 * C_64 * (gStep 0 / A_v 0) *
                  gI ⟨1, Nat.succ_lt_succ hm_pos⟩) := by ring
            _ ≤ (C_base0 * C_base0) * (C_M ^ 2 * C_64 * (gStep 0 / A_v 0) *
                  gI ⟨1, Nat.succ_lt_succ hm_pos⟩) :=
                mul_le_mul_of_nonneg_right hCb_le (by positivity)
            _ = _ := by ring
        exact hstep_a.trans hstep_b
      have hpref0_nn : 0 ≤ ((C_M ^ 2 * C_64 * C_base0) * (gStep 0 / A_v 0)) * C_base0 :=
        mul_nonneg (mul_nonneg (by positivity) (div_nonneg (hgS 0) (hAv 0).le)) (by linarith)
      have hcomb := h0_step.trans (mul_le_mul_of_nonneg_left htail hpref0_nn)
      have hprod_succ :
          ∏ d : Fin (m + 1), ((C_M ^ 2 * C_64 * C_base0) * (gStep d / A_v d)) =
            ((C_M ^ 2 * C_64 * C_base0) * (gStep 0 / A_v 0)) *
              ∏ d : Fin m, ((C_M ^ 2 * C_64 * C_base0) * (gS' d / Av' d)) :=
        Fin.prod_univ_succ _
      have hlast_eq : gO' ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩ =
          gO ⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) Nat.one_pos⟩ := by
        dsimp [gO']; congr 1; ext; dsimp; omega
      rw [h0_fin]
      refine hcomb.trans (le_of_eq ?_)
      rw [hlast_eq, hprod_succ, pow_succ]
      ring

/-- **Lemma B.3 (`cap:product`, public v3):**
Proved completely from **Lemma B.1 (`LemB1MeetSeveral`)**, `ordered_A3_therm_56_collapsed`,
`band_cut_chain_induction`, and `AppBCapacityChain.lem_B_3_chain_product`. -/
theorem lem_B_3_cap_product {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hLemB1 : LemB1MeetSeveral)
    (hColl : OrderedA3Therm56Collapsed δ) :
    let pMinus : ℝ := (1 + 2 * Δ) / 2
    ∃ (cstar ν₀ : ℝ), 0 < cstar ∧ 0 < ν₀ ∧
      ∀ (M_loss : ℝ), 1 ≤ M_loss →
        ∃ (C_M_out : ℝ), 1 ≤ C_M_out ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            0 ≤ β ∧
            let N := firstExcessScale β δ
            ∀ (M_box r K : ℕ) (κ₁ : ℝ),
              64 ≤ r → (r : ℝ) ≤ cstar * (N : ℝ) →
              1 ≤ K → 0 < κ₁ → κ₁ ≤ 1 / 4 →
              let ϱ₀ : ℕ := ⌊(2 : ℝ) ^ (-(18 * (K + 2) : ℤ)) * κ₁ * (r : ℝ)⌋₊
              1 ≤ ϱ₀ →
              ∀ {k : ℕ} (y : Fin k → Site) (x : Site)
                (h0 : (0 : Site) ∈ cube M_box) (hx : x ∈ cube M_box),
                (∀ i j : Fin k, i ≠ j → 18 * r ≤ supDist (y i) (y j)) →
                (∀ i : Fin k, 3 * r ≤ supDist (y i) 0 ∧ 3 * r ≤ supDist (y i) x) →
                (∀ i : Fin k, closedCube (y i) r ⊆ cube M_box) →
                let F_box := boxSubFiniteGraph M_box (fun _ => max β 0) (fun _ => le_max_right _ _)
                let ι_box : Site → Option (cube M_box) :=
                  fun z => if hz : z ∈ cube M_box then some ⟨z, hz⟩ else none
                let v_rad (j : Fin K) : ℕ := 2 ^ (18 * (j.1 + 2)) * ϱ₀
                let embBox (Q : Finset Site) : cube M_box → ℝ := fun w => uniformWeight Q w.1
                ∀ (K_sub : BoxEdge M_box → ℝ) (hK_nn : ∀ e, 0 ≤ K_sub e),
                  (∀ e, K_sub e ≤ max β 0) →
                  let J_box := boxSubFiniteGraph M_box K_sub hK_nn
                  let J_edge := boxSubEdgeGraph M_box K_sub hK_nn
                  ∀ (S : Finset (Fin k × Fin K)),
                    (∀ iv ∈ S,
                      bandLoss F_box J_box ι_box (y iv.1) (v_rad iv.2 / 64) ν₀ ≤ M_loss ∧
                      bandLoss F_box J_box ι_box (y iv.1) (64 * v_rad iv.2) ν₀ ≤ M_loss) →
                    let v₀ : cube M_box := ⟨0, h0⟩
                    let vx : cube M_box := ⟨x, hx⟩
                    let A : Finset (cube M_box) := if v₀ = vx then ∅ else {v₀, vx}
                    let B_sub (i : Fin k) : Finset (cube M_box) := boxSubCube M_box (y i) ϱ₀
                    J_edge.twoCurrentEventWeight A
                      (fun n₁ n₂ => ∀ i : Fin k, ∃ b ∈ B_sub i,
                        J_edge.connectedIn Finset.univ n₁ n₂ v₀ b) /
                    ((2 : ℝ) ^ (-(2 * Fintype.card (cube M_box) : ℤ)) *
                      J_edge.partFnOn Finset.univ Finset.univ (fun _ => true) ^ 2) ≤
                      ∏ iv ∈ S,
                        (C_M_out * (J_box.pairMeasure
                          (embBox (bandSet (y iv.1) (v_rad iv.2 / 64)))
                          (embBox (bandSet (y iv.1) (64 * v_rad iv.2))) /
                          criticalA (v_rad iv.2) + κ₁ ^ pMinus)) := by
  intro pMinus
  let pPlus : ℝ := (2 * Δ + 3 / 2) / 2
  have hpM1 : 1 < pMinus := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpM2 : pMinus < 2 * Δ := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpP1 : 2 * Δ < pPlus := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  have hpP2 : pPlus < 3 / 2 := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  obtain ⟨c_A, C_A, hc_A, hC_A, _, hA_ratio⟩ :=
    h.critical.critical_pair_bounds pMinus pPlus hpM1 hpM2 hpP1 hpP2
  obtain ⟨cstar, ν₀, C_0, hcstar, hν₀, hC0_ge1, hcoll⟩ := hColl
  refine ⟨cstar, ν₀, hcstar, hν₀, fun M_loss hM_loss => ?_⟩
  obtain ⟨C_M, hCM_ge1, hcoll_ev⟩ := hcoll M_loss hM_loss
  let C_64 : ℝ := max 1 (C_A * (64 : ℝ) ^ pPlus)
  have hC64_ge1 : 1 ≤ C_64 := le_max_left _ _
  let C_base0 : ℝ := max C_0 (c_A⁻¹)
  have hCb0_ge1 : 1 ≤ C_base0 := le_trans hC0_ge1 (le_max_left _ _)
  let C_M_chain : ℝ := C_M ^ 2 * C_64 * C_base0
  have hCM_chain_pos : 0 < C_M_chain := by positivity
  let K_pref : ℝ := max 1 ((C_M_chain * C_base0) * c_A⁻¹)
  have hK_pref_ge1 : 1 ≤ K_pref := le_max_left _ _
  let C_M_out : ℝ := max 1 (K_pref * (C_M_chain * C_base0 ^ 3))
  refine ⟨C_M_out, le_max_left _ _, ?_⟩
  filter_upwards [hcoll_ev] with β ⟨hβ_nn, hβ_coll⟩
  refine ⟨hβ_nn, ?_⟩
  intro N M_box r K κ₁ hr64 hrN hK1 hκ0 hκ1 ϱ₀ hϱ₀ k y x h0 hx hy_sep hy_0x hy_in
    F_box ι_box v_rad embBox K_sub hK_nn hK_le J_box J_edge S hS_loss v₀ vx A B_sub
  let U (i : Fin k) : Finset (cube M_box) := boxSubCube M_box (y i) (r / 4)
  let L (i : Fin k) : Finset (cube M_box) := boxSubBdry M_box (y i) (r / 4)
  have hU_disj : ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → Disjoint (U i₁) (U i₂) := by
    intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have h1 : supDist w.1 (y i₁) ≤ r / 4 :=
      (mem_closedCube_iff_supDist _ _ _).mp (mem_boxSubCube_iff.mp hw1)
    have h2 : supDist w.1 (y i₂) ≤ r / 4 :=
      (mem_closedCube_iff_supDist _ _ _).mp (mem_boxSubCube_iff.mp hw2)
    have hsep := hy_sep i₁ i₂ hne
    have htri := supDist_triangle (y i₁) w.1 (y i₂)
    rw [supDist_comm (y i₁) w.1] at htri
    omega
  have hL_sub : ∀ i : Fin k, L i ⊆ U i := fun _ _ hw => (mem_boxSubBdry_iff.mp hw).1
  have hL_bdry : ∀ (i : Fin k) (e : BoxEdge M_box),
      (J_edge.u e ∈ U i ∧ J_edge.v e ∉ U i → J_edge.u e ∈ L i) ∧
      (J_edge.v e ∈ U i ∧ J_edge.u e ∉ U i → J_edge.v e ∈ L i) := by
    intro i e
    have hadj_uv : Adjacent (J_edge.u e).1 (J_edge.v e).1 := adjacent_of_boxEdge M_box e
    have hadj_vu : Adjacent (J_edge.v e).1 (J_edge.u e).1 := by
      unfold Adjacent at hadj_uv ⊢
      exact Eq.trans (Finset.sum_congr rfl fun c _ => abs_sub_comm _ _) hadj_uv
    refine ⟨fun ⟨hu, hv⟩ => mem_boxSubBdry_iff.mpr ⟨hu, (J_edge.v e).1, hadj_uv, fun hmem =>
        hv (mem_boxSubCube_iff.mpr hmem)⟩,
      fun ⟨hv, hu⟩ => mem_boxSubBdry_iff.mpr ⟨hv, (J_edge.u e).1, hadj_vu, fun hmem =>
        hu (mem_boxSubCube_iff.mpr hmem)⟩⟩
  have hϱ_ub : (ϱ₀ : ℝ) ≤ (2 : ℝ) ^ (-(18 * (K + 2) : ℤ)) * κ₁ * (r : ℝ) :=
    Nat.floor_le (by positivity)
  have hv_ub : ∀ j : Fin K, ((v_rad j : ℕ) : ℝ) ≤ (2 : ℝ) ^ (-18 : ℤ) * κ₁ * (r : ℝ) := by
    intro j
    dsimp [v_rad]
    push_cast
    have hj_le : (18 * (j.1 + 2) : ℤ) - (18 * (K + 2) : ℤ) ≤ -18 := by
      have := j.2; omega
    have hpow_le : (2 : ℝ) ^ (18 * (j.1 + 2) : ℕ) * (2 : ℝ) ^ (-(18 * (K + 2) : ℤ)) ≤
        (2 : ℝ) ^ (-18 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj_le
    calc (2 : ℝ) ^ (18 * (j.1 + 2)) * (ϱ₀ : ℝ)
        ≤ (2 : ℝ) ^ (18 * (j.1 + 2)) * ((2 : ℝ) ^ (-(18 * (K + 2) : ℤ)) * κ₁ * (r : ℝ)) :=
          mul_le_mul_of_nonneg_left hϱ_ub (by positivity)
      _ = ((2 : ℝ) ^ (18 * (j.1 + 2)) * (2 : ℝ) ^ (-(18 * (K + 2) : ℤ))) * (κ₁ * (r : ℝ)) := by ring
      _ ≤ (2 : ℝ) ^ (-18 : ℤ) * (κ₁ * (r : ℝ)) :=
          mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = (2 : ℝ) ^ (-18 : ℤ) * κ₁ * (r : ℝ) := by ring
  have hϱ_lt_R : ϱ₀ + 2 ≤ r / 4 := by
    have h1 : (2 : ℝ) ^ (-(18 * (K + 2) : ℤ)) ≤ (2 : ℝ) ^ (-36 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have h2 : (ϱ₀ : ℝ) ≤ (2 : ℝ) ^ (-36 : ℤ) * (1 / 4) * (r : ℝ) :=
      hϱ_ub.trans (mul_le_mul_of_nonneg_right (mul_le_mul h1 hκ1 hκ0.le (by positivity))
        (Nat.cast_nonneg r))
    have h3 : (2 : ℝ) ^ (-36 : ℤ) * (1 / 4) * (r : ℝ) ≤ (r : ℝ) / 16 := by
      have hp : (2 : ℝ) ^ (-36 : ℤ) * (1 / 4) ≤ 1 / 16 := by norm_num
      calc (2 : ℝ) ^ (-36 : ℤ) * (1 / 4) * (r : ℝ)
          ≤ (1 / 16 : ℝ) * (r : ℝ) := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg r)
        _ = (r : ℝ) / 16 := by ring
    have h4 : 16 * ϱ₀ ≤ r := by
      have : (16 * ϱ₀ : ℝ) ≤ (r : ℝ) := by push_cast; linarith only [h2, h3]
      exact_mod_cast this
    omega
  have hB_sub : ∀ i : Fin k, B_sub i ⊆ U i \ L i := by
    intro i w hw
    have hw_ϱ : supDist w.1 (y i) ≤ ϱ₀ :=
      (mem_closedCube_iff_supDist _ _ _).mp (mem_boxSubCube_iff.mp hw)
    refine Finset.mem_sdiff.mpr ⟨mem_boxSubCube_iff.mpr
        ((mem_closedCube_iff_supDist _ _ _).mpr (by omega)), ?_⟩
    intro hwL
    obtain ⟨_, z, hadj, hz_out⟩ := mem_boxSubBdry_iff.mp hwL
    apply hz_out
    rw [mem_closedCube_iff_supDist]
    have hzw : supDist z w.1 ≤ 1 := by
      rw [supDist_comm]; exact supDist_le_one_of_adjacent hadj
    exact (supDist_triangle z w.1 (y i)).trans (by omega)
  have hv₀_out : ∀ i : Fin k, v₀ ∉ U i \ L i := by
    intro i hmem
    have h1 : supDist (0 : Site) (y i) ≤ r / 4 :=
      (mem_closedCube_iff_supDist _ _ _).mp (mem_boxSubCube_iff.mp (Finset.mem_sdiff.mp hmem).1)
    rw [supDist_comm] at h1
    have h2 := (hy_0x i).1; omega
  have hvx_out : ∀ i : Fin k, vx ∉ U i \ L i := by
    intro i hmem
    have h1 : supDist x (y i) ≤ r / 4 :=
      (mem_closedCube_iff_supDist _ _ _).mp (mem_boxSubCube_iff.mp (Finset.mem_sdiff.mp hmem).1)
    rw [supDist_comm] at h1
    have h2 := (hy_0x i).2; omega
  refine (hLemB1 J_edge U L B_sub hU_disj hL_sub hL_bdry hB_sub v₀ vx hv₀_out hvx_out).trans ?_
  have hprod_fib :
      (∏ i : Fin k, ∏ j ∈ (Finset.univ.filter fun j : Fin K => (i, j) ∈ S),
        (C_M_out * (J_box.pairMeasure
          (embBox (bandSet (y i) (v_rad j / 64)))
          (embBox (bandSet (y i) (64 * v_rad j))) /
          criticalA (v_rad j) + κ₁ ^ pMinus))) =
      ∏ iv ∈ S,
        (C_M_out * (J_box.pairMeasure
          (embBox (bandSet (y iv.1) (v_rad iv.2 / 64)))
          (embBox (bandSet (y iv.1) (64 * v_rad iv.2))) /
          criticalA (v_rad iv.2) + κ₁ ^ pMinus)) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun i _ => ?_
    refine Finset.prod_bij (fun j _ => (i, j))
      (fun j hj => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, rfl⟩)
      (fun j₁ _ j₂ _ heq => (Prod.mk.inj heq).2)
      (fun iv hiv => ⟨iv.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h := Finset.mem_filter.mp hiv; rw [← h.2]; exact h.1⟩,
        Prod.ext (Finset.mem_filter.mp hiv).2.symm rfl⟩)
      (fun _ _ => rfl)
  rw [← hprod_fib]
  have hP_nn : ∀ i : Fin k, 0 ≤ J_edge.collapsedConnectProb (U i) (L i) (B_sub i) := by
    intro i
    unfold RandomCurrentMeet.EdgeGraph.collapsedConnectProb
    refine div_nonneg (Finset.sum_nonneg fun n₁ _ => Finset.sum_nonneg fun n₂ _ => ?_) ?_
    · by_cases hc : (∀ e ∉ J_edge.interiorEdges (U i) (L i), n₁ e = .closed ∧ n₂ e = .closed) ∧
          (∀ x ∈ U i \ L i, ¬ Odd (((J_edge.interiorEdges (U i) (L i)).filter fun e => (n₁ e).isOdd && decide (J_edge.u e = x)).card +
            ((J_edge.interiorEdges (U i) (L i)).filter fun e => (n₁ e).isOdd && decide (J_edge.v e = x)).card)) ∧
          (∀ x ∈ U i \ L i, ¬ Odd (((J_edge.interiorEdges (U i) (L i)).filter fun e => (n₂ e).isOdd && decide (J_edge.u e = x)).card +
            ((J_edge.interiorEdges (U i) (L i)).filter fun e => (n₂ e).isOdd && decide (J_edge.v e = x)).card)) ∧
          J_edge.setsConnectedIn (J_edge.interiorEdges (U i) (L i)) n₁ n₂ (B_sub i) (L i)
      · rw [if_pos hc]
        exact mul_nonneg
          (Finset.prod_nonneg fun e _ => RandomCurrentMeet.EdgeState.weight_nonneg (J_edge.K_nonneg e) _)
          (Finset.prod_nonneg fun e _ => RandomCurrentMeet.EdgeState.weight_nonneg (J_edge.K_nonneg e) _)
      · rw [if_neg hc]
    · exact mul_nonneg (by positivity) (sq_nonneg _)
  refine Finset.prod_le_prod₀ (fun i _ => hP_nn i) (fun i _ => ?_)
  let Si : Finset (Fin K) := Finset.univ.filter fun j : Fin K => (i, j) ∈ S
  rcases Nat.eq_zero_or_pos Si.card with hq0 | hq_pos
  · have hSi_empty : Si = ∅ := Finset.card_eq_zero.mp hq0
    change J_edge.collapsedConnectProb (U i) (L i) (B_sub i) ≤ ∏ j ∈ Si, _
    rw [hSi_empty, Finset.prod_empty]
    exact collapsedConnectProb_le_one J_edge (U i) (L i) (B_sub i)
  · set q : ℕ := Si.card
    have hq1 : 1 ≤ q := hq_pos
    let ord : Fin q ≃o Si := Si.orderIsoOfFin rfl
    let j_of (d : Fin q) : Fin K := (ord d).1
    have hj_in_S : ∀ d : Fin q, (i, j_of d) ∈ S := fun d =>
      (Finset.mem_filter.mp (ord d).2).2
    obtain ⟨hA3, hT56, hBdry, hStep_ub, hGraph_cmp⟩ :=
      hβ_coll M_box (y i) r hr64 hrN (hy_in i) K_sub hK_nn hK_le
    let J_col := collapsedLocalFiniteGraph M_box K_sub hK_nn (U i) (L i)
    let embCol (Q : Finset Site) : (↥(U i \ L i) ⊕ Unit) → ℝ := collapsedEmb (U i) (L i) Q
    let δ_g : (↥(U i \ L i) ⊕ Unit) → ℝ := collapsedGhost (U i) (L i)
    have hv_div64 : ∀ j : Fin K, 64 * (v_rad j / 64) = v_rad j := by
      intro j
      dsimp [v_rad]
      have h36 : 6 ≤ 18 * (j.1 + 2) := by omega
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h36
      rw [ht, pow_add]
      have h26 : (2 : ℕ) ^ 6 = 64 := by norm_num
      rw [h26, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num : 0 < 64)]
    have hv_ge : ∀ j : Fin K, 2 ^ 36 * ϱ₀ ≤ v_rad j := by
      intro j
      dsimp [v_rad]
      exact Nat.mul_le_mul_right ϱ₀
        (Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 36 ≤ 18 * (j.1 + 2) by omega))
    have hm_ge_ϱ : ∀ j : Fin K, ϱ₀ ≤ v_rad j / 64 ∧ 1 ≤ v_rad j / 64 := by
      intro j; have := hv_ge j; have := hv_div64 j; omega
    have h16_64v : ∀ j : Fin K, 16 * (64 * v_rad j) ≤ r / 4 := by
      intro j
      have h2 : (16 : ℝ) * (64 * (v_rad j : ℝ)) ≤ (r : ℝ) / 1024 := by
        calc (16 : ℝ) * (64 * (v_rad j : ℝ))
            ≤ 16 * (64 * ((2 : ℝ) ^ (-18 : ℤ) * κ₁ * (r : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hv_ub j) (by norm_num)) (by norm_num)
          _ = ((16 * 64 * (2 : ℝ) ^ (-18 : ℤ)) * κ₁) * (r : ℝ) := by ring
          _ ≤ ((1 / 256 : ℝ) * (1 / 4)) * (r : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg r)
              have hp : (16 : ℝ) * 64 * (2 : ℝ) ^ (-18 : ℤ) = 1 / 256 := by norm_num
              rw [hp]
              exact mul_le_mul_of_nonneg_left hκ1 (by norm_num)
          _ = (r : ℝ) / 1024 := by ring
      have h3 : 1024 * (16 * (64 * v_rad j)) ≤ r := by
        have : ((1024 * (16 * (64 * v_rad j)) : ℕ) : ℝ) ≤ (r : ℝ) := by
          push_cast; linarith only [h2]
        exact_mod_cast this
      omega
    have hAr_pos : 0 < criticalA r := h.critical.criticalA_pos r
    have hA_inv_ratio : ∀ u : ℕ, 1 ≤ u → u ≤ r →
        criticalA r / criticalA u ≤ c_A⁻¹ * ((u : ℝ) / (r : ℝ)) ^ pMinus := by
      intro u hu1 hur
      have hu_pos : 0 < criticalA u := h.critical.criticalA_pos u
      have huR_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu1
      have hrR_pos : (0 : ℝ) < (r : ℝ) := by positivity
      have h1 := (hA_ratio u r hu1 hur).1
      rw [div_le_iff₀ hu_pos]
      have h2 : c_A * ((r : ℝ) / (u : ℝ)) ^ pMinus * criticalA r ≤ criticalA u :=
        (le_div_iff₀ hAr_pos).mp h1
      have hprod1 : ((u : ℝ) / (r : ℝ)) ^ pMinus * ((r : ℝ) / (u : ℝ)) ^ pMinus = 1 := by
        rw [← Real.mul_rpow (div_nonneg huR_pos.le hrR_pos.le) (div_nonneg hrR_pos.le huR_pos.le),
          div_mul_div_cancel₀ hrR_pos.ne', div_self huR_pos.ne', Real.one_rpow]
      calc criticalA r
          = (c_A⁻¹ * c_A) * (((u : ℝ) / (r : ℝ)) ^ pMinus * ((r : ℝ) / (u : ℝ)) ^ pMinus) *
              criticalA r := by rw [inv_mul_cancel₀ hc_A.ne', hprod1, one_mul, one_mul]
        _ = (c_A⁻¹ * ((u : ℝ) / (r : ℝ)) ^ pMinus) *
              (c_A * ((r : ℝ) / (u : ℝ)) ^ pMinus * criticalA r) := by ring
        _ ≤ (c_A⁻¹ * ((u : ℝ) / (r : ℝ)) ^ pMinus) * criticalA u :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
    let gI (d : Fin q) : ℝ := J_col.pairMeasure (embCol (bandSet (y i) (v_rad (j_of d) / 64))) δ_g
    let gO (d : Fin q) : ℝ := J_col.pairMeasure (embCol (bandSet (y i) (64 * v_rad (j_of d)))) δ_g
    let gStep (d : Fin q) : ℝ :=
      J_col.pairMeasure (embCol (bandSet (y i) (v_rad (j_of d) / 64)))
        (embCol (bandSet (y i) (64 * v_rad (j_of d))))
    let A_v (d : Fin q) : ℝ := criticalA (v_rad (j_of d))
    let T_d (d : Fin q) : ℝ :=
      J_box.pairMeasure (embBox (bandSet (y i) (v_rad (j_of d) / 64)))
        (embBox (bandSet (y i) (64 * v_rad (j_of d)))) / A_v d
    have hband_sub_half : ∀ (m : ℕ), 16 * m ≤ r / 4 →
        ∀ z ∈ bandSet (y i) m, 2 * supDist z (y i) ≤ r / 4 := by
      intro m hm z hz; have hbd := (mem_bandSet_supDist hz).2; omega
    have hpair_δg_eq : ∀ Q : Finset Site,
        J_col.pairMeasure (embCol Q) δ_g =
          ∑ a : ↥(U i \ L i), uniformWeight Q a.1.1 * J_col.pair (Sum.inl a) (Sum.inr ()) := by
      intro Q
      unfold FiniteGraph.pairMeasure
      rw [Fintype.sum_sum_type]
      have hinr0 : (∑ u : Unit, ∑ v : ↥(U i \ L i) ⊕ Unit,
          embCol Q (Sum.inr u) * δ_g v * J_col.pair (Sum.inr u) v) = 0 :=
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          dsimp [embCol, collapsedEmb]; ring
      rw [hinr0, add_zero]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_sum_type]
      have h0 : (∑ b : ↥(U i \ L i), embCol Q (Sum.inl a) *
          δ_g (Sum.inl b) * J_col.pair (Sum.inl a) (Sum.inl b)) = 0 :=
        Finset.sum_eq_zero fun _ _ => by dsimp [δ_g, collapsedGhost]; ring
      have h1 : (∑ u : Unit, embCol Q (Sum.inl a) *
          δ_g (Sum.inr u) * J_col.pair (Sum.inl a) (Sum.inr u)) =
          uniformWeight Q a.1.1 * J_col.pair (Sum.inl a) (Sum.inr ()) := by
        rw [Finset.univ_unique, Finset.sum_singleton]
        dsimp [embCol, collapsedEmb, δ_g, collapsedGhost]; ring
      rw [h0, zero_add, h1]
    have hunif_nn : ∀ (Q : Finset Site) (z : Site), 0 ≤ uniformWeight Q z := by
      intro Q z; unfold uniformWeight; by_cases hz : z ∈ Q <;> simp [hz]
    have hunif_sum_le1 : ∀ Q : Finset Site, ∑ z ∈ Q, uniformWeight Q z ≤ 1 := by
      intro Q
      by_cases hQ : Q.Nonempty
      · unfold uniformWeight
        rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hQ))]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hQ, Finset.sum_empty]; exact zero_le_one
    have hg_delta_bounds : ∀ (m : ℕ), 16 * m ≤ r / 4 →
        0 ≤ J_col.pairMeasure (embCol (bandSet (y i) m)) δ_g ∧
        J_col.pairMeasure (embCol (bandSet (y i) m)) δ_g ≤ C_base0 * √(criticalA r) := by
      intro m hm
      rw [hpair_δg_eq]
      have hterm : ∀ a : ↥(U i \ L i),
          0 ≤ uniformWeight (bandSet (y i) m) a.1.1 * J_col.pair (Sum.inl a) (Sum.inr ()) ∧
          uniformWeight (bandSet (y i) m) a.1.1 * J_col.pair (Sum.inl a) (Sum.inr ()) ≤
            uniformWeight (bandSet (y i) m) a.1.1 * (C_0 * √(criticalA r)) := by
        intro a
        by_cases ha : a.1.1 ∈ bandSet (y i) m
        · obtain ⟨h1, h2⟩ := hBdry a (hband_sub_half m hm a.1.1 ha)
          exact ⟨mul_nonneg (hunif_nn _ _) h1, mul_le_mul_of_nonneg_left h2 (hunif_nn _ _)⟩
        · have hw0 : uniformWeight (bandSet (y i) m) a.1.1 = 0 := by simp [uniformWeight, ha]
          rw [hw0, zero_mul, zero_mul]; exact ⟨le_rfl, le_rfl⟩
      refine ⟨Finset.sum_nonneg fun a _ => (hterm a).1, ?_⟩
      refine (Finset.sum_le_sum fun a _ => (hterm a).2).trans ?_
      rw [← Finset.sum_mul]
      have hsum_u : (∑ a : ↥(U i \ L i), uniformWeight (bandSet (y i) m) a.1.1) ≤ 1 := by
        have hinj : Function.Injective (fun a : ↥(U i \ L i) => a.1.1) :=
          fun a₁ a₂ h => Subtype.ext (Subtype.ext h)
        rw [← Finset.sum_image (f := fun z => uniformWeight (bandSet (y i) m) z)
          (fun a _ b _ h => hinj h)]
        have hfilt : ∀ z ∈ Finset.univ.image (fun a : ↥(U i \ L i) => a.1.1),
            z ∉ bandSet (y i) m → uniformWeight (bandSet (y i) m) z = 0 := by
          intro z _ hz; simp [uniformWeight, hz]
        rw [← Finset.sum_filter_of_ne (p := fun z => z ∈ bandSet (y i) m)
          (fun z hz hne => by by_contra hmem; exact hne (hfilt z hz hmem))]
        refine (Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => (Finset.mem_filter.mp hz).2)
          (fun z _ _ => hunif_nn _ z)).trans (hunif_sum_le1 _)
      have hC0_le : C_0 ≤ C_base0 := le_max_left _ _
      calc (∑ a : ↥(U i \ L i), uniformWeight (bandSet (y i) m) a.1.1) * (C_0 * √(criticalA r))
          ≤ 1 * (C_base0 * √(criticalA r)) :=
            mul_le_mul hsum_u
              (mul_le_mul_of_nonneg_right hC0_le (Real.sqrt_nonneg _))
              (mul_nonneg (zero_le_one.trans hC0_ge1) (Real.sqrt_nonneg _)) zero_le_one
        _ = C_base0 * √(criticalA r) := one_mul _
    have hgI_nn : ∀ d : Fin q, 0 ≤ gI d := fun d =>
      (hg_delta_bounds (v_rad (j_of d) / 64) (by have := h16_64v (j_of d); omega)).1
    have hgO_nn : ∀ d : Fin q, 0 ≤ gO d := fun d =>
      (hg_delta_bounds (64 * v_rad (j_of d)) (h16_64v (j_of d))).1
    have hlast_le : gO ⟨q - 1, Nat.sub_lt hq1 Nat.one_pos⟩ ≤ C_base0 * √(criticalA r) :=
      (hg_delta_bounds _ (h16_64v _)).2
    let d0 : Fin q := ⟨0, hq1⟩
    let m_first : ℕ := v_rad (j_of d0) / 64
    have hm_first_16 : 16 * m_first ≤ r / 4 := by
      dsimp [m_first]; have := h16_64v (j_of d0); omega
    have hfirst_raw := hA3 ϱ₀ m_first (hm_ge_ϱ (j_of d0)).1 (hm_ge_ϱ (j_of d0)).2 hm_first_16
      (hS_loss (i, j_of d0) (hj_in_S d0)).1
    have hfirst : J_edge.collapsedConnectProb (U i) (L i) (B_sub i) ≤
        C_M_chain * (criticalA m_first)⁻¹ * √(criticalA r) * gI d0 := by
      refine hfirst_raw.trans ?_
      have hsq_le : (∑ a : ↥(U i \ L i),
          uniformWeight (bandSet (y i) m_first) a.1.1 * (J_col.pair (Sum.inl a) (Sum.inr ())) ^ 2) ≤
          (C_0 * √(criticalA r)) * gI d0 := by
        dsimp [gI]
        rw [hpair_δg_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        by_cases ha : a.1.1 ∈ bandSet (y i) m_first
        · obtain ⟨h1, h2⟩ := hBdry a (hband_sub_half m_first hm_first_16 a.1.1 ha)
          have h3 : (J_col.pair (Sum.inl a) (Sum.inr ())) ^ 2 ≤
              (C_0 * √(criticalA r)) * J_col.pair (Sum.inl a) (Sum.inr ()) := by
            rw [sq]; exact mul_le_mul_of_nonneg_right h2 h1
          calc uniformWeight (bandSet (y i) m_first) a.1.1 * (J_col.pair (Sum.inl a) (Sum.inr ())) ^ 2
              ≤ uniformWeight (bandSet (y i) m_first) a.1.1 *
                  ((C_0 * √(criticalA r)) * J_col.pair (Sum.inl a) (Sum.inr ())) :=
                mul_le_mul_of_nonneg_left h3 (hunif_nn _ _)
            _ = C_0 * √(criticalA r) *
                  (uniformWeight (bandSet (y i) m_first) a.1.1 * J_col.pair (Sum.inl a) (Sum.inr ())) := by
                ring
        · have hw0 : uniformWeight (bandSet (y i) m_first) a.1.1 = 0 := by simp [uniformWeight, ha]
          rw [hw0, zero_mul, zero_mul, mul_zero]
      have hAm_inv_nn : 0 ≤ (criticalA m_first)⁻¹ :=
        inv_nonneg.mpr (h.critical.criticalA_pos m_first).le
      have hCM_C0_le : C_M * C_0 ≤ C_M_chain := by
        dsimp [C_M_chain]
        have h1 : C_M ≤ C_M ^ 2 := by nlinarith only [hCM_ge1]
        have h2 : C_M ≤ C_M ^ 2 * C_64 := le_mul_of_one_le_right (by positivity) hC64_ge1 |> h1.trans
        exact mul_le_mul h2 (le_max_left C_0 _) (zero_le_one.trans hC0_ge1) (by positivity)
      calc C_M * (criticalA m_first)⁻¹ *
            ∑ a : ↥(U i \ L i), uniformWeight (bandSet (y i) m_first) a.1.1 *
              (J_col.pair (Sum.inl a) (Sum.inr ())) ^ 2
          ≤ C_M * (criticalA m_first)⁻¹ * ((C_0 * √(criticalA r)) * gI d0) :=
            mul_le_mul_of_nonneg_left hsq_le (mul_nonneg (zero_le_one.trans hCM_ge1) hAm_inv_nn)
        _ = (C_M * C_0) * ((criticalA m_first)⁻¹ * √(criticalA r) * gI d0) := by ring
        _ ≤ C_M_chain * ((criticalA m_first)⁻¹ * √(criticalA r) * gI d0) :=
            mul_le_mul_of_nonneg_right hCM_C0_le
              (mul_nonneg (mul_nonneg hAm_inv_nn (Real.sqrt_nonneg _)) (hgI_nn d0))
        _ = C_M_chain * (criticalA m_first)⁻¹ * √(criticalA r) * gI d0 := by ring
    -- Verify step properties for `band_cut_chain_induction` and `lem_B_3_chain_product`:
    have hgS_cmp : ∀ d : Fin q,
        0 ≤ T_d d ∧ 0 ≤ gStep d ∧ gStep d ≤ T_d d * A_v d + C_base0 * criticalA r := by
      intro d
      have hcmp := hGraph_cmp (bandSet (y i) (v_rad (j_of d) / 64))
        (bandSet (y i) (64 * v_rad (j_of d)))
        (hband_sub_half _ (by have := h16_64v (j_of d); omega))
        (hband_sub_half _ (h16_64v (j_of d)))
      have hAv_pos : 0 < A_v d := h.critical.criticalA_pos _
      have hT_nn : 0 ≤ T_d d := div_nonneg hcmp.1 hAv_pos.le
      have hTA : T_d d * A_v d = J_box.pairMeasure
          (embBox (bandSet (y i) (v_rad (j_of d) / 64)))
          (embBox (bandSet (y i) (64 * v_rad (j_of d)))) :=
        div_mul_cancel₀ _ hAv_pos.ne'
      have hC0_le : C_0 ≤ C_base0 := le_max_left _ _
      refine ⟨hT_nn, hcmp.2.1, hcmp.2.2.trans ?_⟩
      rw [hTA]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hC0_le hAr_pos.le)
    have hcut1 : ∀ d : Fin q, gI d ≤ (C_M * C_64) * (gStep d / A_v d) * gO d := by
      intro d
      set vd := v_rad (j_of d)
      have hvd1 : 1 ≤ vd := by have := hv_ge (j_of d); omega
      have h64_1 : 1 ≤ 64 * vd := by omega
      have hcut := hT56 (64 * vd) h64_1 (h16_64v (j_of d))
        (hS_loss (i, j_of d) (hj_in_S d)).2
        (embCol (bandSet (y i) (vd / 64))) δ_g
        (fun p => by rcases p with a | ⟨⟩; exact hunif_nn _ _; exact le_rfl)
        (fun p => by rcases p with a | ⟨⟩ <;> simp [δ_g, collapsedGhost])
        (fun a ha => by
          change uniformWeight (bandSet (y i) (vd / 64)) a.1.1 = 0
          have hnot : a.1.1 ∉ bandSet (y i) (vd / 64) := fun hmem => by
            have := (mem_bandSet_supDist hmem).2; omega
          simp [uniformWeight, hnot])
        rfl (fun _ _ => rfl)
      have hA64_pos : 0 < criticalA (64 * vd) := h.critical.criticalA_pos _
      have hAv_pos : 0 < A_v d := h.critical.criticalA_pos vd
      have hrat64 : A_v d / criticalA (64 * vd) ≤ C_64 := by
        have h1 := (hA_ratio vd (64 * vd) hvd1 (by omega)).2
        have h2 : ((64 * vd : ℕ) : ℝ) / (vd : ℝ) = 64 := by
          push_cast; exact mul_div_cancel_right₀ 64 (Nat.cast_pos.mpr hvd1).ne'
        rw [h2] at h1
        exact h1.trans (le_max_right _ _)
      have hinv64 : (criticalA (64 * vd))⁻¹ ≤ C_64 * (A_v d)⁻¹ := by
        have h1 : A_v d ≤ C_64 * criticalA (64 * vd) := (div_le_iff₀ hA64_pos).mp hrat64
        rw [inv_le_iff_one_le_mul₀ hA64_pos]
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hAv_pos.le)
        rw [inv_mul_cancel₀ hAv_pos.ne'] at h2
        exact h2.trans_eq (by ring)
      calc gI d
          ≤ C_M * gStep d * gO d * (criticalA (64 * vd))⁻¹ := by
            rw [← div_eq_mul_inv]; exact hcut
        _ ≤ C_M * gStep d * gO d * (C_64 * (A_v d)⁻¹) :=
            mul_le_mul_of_nonneg_left hinv64
              (mul_nonneg (mul_nonneg (zero_le_one.trans hCM_ge1) (hgS_cmp d).2.1) (hgO_nn d))
        _ = (C_M * C_64) * (gStep d / A_v d) * gO d := by
            rw [div_eq_mul_inv]; ring
    have hcut2 : ∀ (d : ℕ) (hd : d + 1 < q),
        gO ⟨d, Nat.lt_of_succ_lt hd⟩ ≤ C_M * C_base0 * gI ⟨d + 1, hd⟩ := by
      intro d hd
      let d_cur : Fin q := ⟨d, Nat.lt_of_succ_lt hd⟩
      let d_nxt : Fin q := ⟨d + 1, hd⟩
      have hord_lt : ord d_cur < ord d_nxt := ord.lt_iff_lt.mpr (by show d < d + 1; omega)
      have hj_lt : (j_of d_cur).1 + 1 ≤ (j_of d_nxt).1 := Nat.succ_le_of_lt hord_lt
      have hv_gap : 2 ^ 18 * v_rad (j_of d_cur) ≤ v_rad (j_of d_nxt) := by
        dsimp [v_rad]
        have hexp : 18 + 18 * ((j_of d_cur).1 + 2) ≤ 18 * ((j_of d_nxt).1 + 2) := by omega
        calc 2 ^ 18 * (2 ^ (18 * ((j_of d_cur).1 + 2)) * ϱ₀)
            = 2 ^ (18 + 18 * ((j_of d_cur).1 + 2)) * ϱ₀ := by rw [pow_add, mul_assoc]
          _ ≤ 2 ^ (18 * ((j_of d_nxt).1 + 2)) * ϱ₀ :=
              Nat.mul_le_mul_right ϱ₀ (Nat.pow_le_pow_right (by norm_num) hexp)
      set m_nxt := v_rad (j_of d_nxt) / 64
      have hm_nxt_ge : 384 * v_rad (j_of d_cur) ≤ m_nxt := by
        have h64 := hv_div64 (j_of d_nxt)
        have h218 : (2 : ℕ) ^ 18 = 64 * 4096 := by norm_num
        omega
      have hm_nxt_16 : 16 * m_nxt ≤ r / 4 := by
        dsimp [m_nxt]; have := h16_64v (j_of d_nxt); omega
      have hOd_sub : ∀ z ∈ bandSet (y i) (64 * v_rad (j_of d_cur)), supDist z (y i) ≤ m_nxt := by
        intro z hz
        have hbd := (mem_bandSet_supDist hz).2
        omega
      have hcut := hT56 m_nxt (hm_ge_ϱ (j_of d_nxt)).2 hm_nxt_16
        (hS_loss (i, j_of d_nxt) (hj_in_S d_nxt)).1
        (embCol (bandSet (y i) (64 * v_rad (j_of d_cur)))) δ_g
        (fun p => by rcases p with a | ⟨⟩; exact hunif_nn _ _; exact le_rfl)
        (fun p => by rcases p with a | ⟨⟩ <;> simp [δ_g, collapsedGhost])
        (fun a ha => by
          change uniformWeight (bandSet (y i) (64 * v_rad (j_of d_cur))) a.1.1 = 0
          have hnot : a.1.1 ∉ bandSet (y i) (64 * v_rad (j_of d_cur)) :=
            fun hmem => not_le_of_gt ha (hOd_sub a.1.1 hmem)
          simp [uniformWeight, hnot])
        rfl (fun _ _ => rfl)
      have hOI_ub := (hStep_ub m_nxt (bandSet (y i) (64 * v_rad (j_of d_cur)))
        (hm_ge_ϱ (j_of d_nxt)).2 hm_nxt_16 hOd_sub).2
      have hAm_pos : 0 < criticalA m_nxt := h.critical.criticalA_pos _
      have hOI_div : J_col.pairMeasure (embCol (bandSet (y i) (64 * v_rad (j_of d_cur))))
          (embCol (bandSet (y i) m_nxt)) / criticalA m_nxt ≤ C_base0 :=
        ((div_le_iff₀ hAm_pos).mpr hOI_ub).trans (le_max_left C_0 _)
      calc gO d_cur
          ≤ C_M * (J_col.pairMeasure (embCol (bandSet (y i) (64 * v_rad (j_of d_cur))))
              (embCol (bandSet (y i) m_nxt)) / criticalA m_nxt) * gI d_nxt :=
            hcut.trans_eq (by dsimp [gO, gI, m_nxt]; ring)
        _ ≤ C_M * C_base0 * gI d_nxt :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hOI_div (zero_le_one.trans hCM_ge1)) (hgI_nn d_nxt)
    have hchain := band_cut_chain_induction hCM_ge1 hC64_ge1 hCb0_ge1 q hq1 gI gO gStep A_v
      hgI_nn hgO_nn (fun d => (hgS_cmp d).2.1) (fun d => h.critical.criticalA_pos _) hcut1 hcut2
    have hArAv : ∀ d : Fin q, criticalA r / A_v d ≤ C_base0 * κ₁ ^ pMinus := by
      intro d
      have hvd1 : 1 ≤ v_rad (j_of d) := by have := hv_ge (j_of d); omega
      have hvd_le_r : v_rad (j_of d) ≤ r := by
        have h1 := hv_ub (j_of d)
        have h2 : (2 : ℝ) ^ (-18 : ℤ) * κ₁ ≤ 1 := by
          have hp : (2 : ℝ) ^ (-18 : ℤ) ≤ 1 := by norm_num
          calc (2 : ℝ) ^ (-18 : ℤ) * κ₁
              ≤ 1 * (1 / 4) := mul_le_mul hp hκ1 hκ0.le zero_le_one
            _ ≤ 1 := by norm_num
        have h3 : ((v_rad (j_of d) : ℕ) : ℝ) ≤ (r : ℝ) :=
          h1.trans (by
            calc (2 : ℝ) ^ (-18 : ℤ) * κ₁ * (r : ℝ)
                ≤ 1 * (r : ℝ) := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg r)
              _ = (r : ℝ) := one_mul _)
        exact_mod_cast h3
      have h1 := hA_inv_ratio (v_rad (j_of d)) hvd1 hvd_le_r
      have hvr_le_κ : ((v_rad (j_of d) : ℕ) : ℝ) / (r : ℝ) ≤ κ₁ := by
        rw [div_le_iff₀ (by positivity)]
        have h2 := hv_ub (j_of d)
        have hp : (2 : ℝ) ^ (-18 : ℤ) ≤ 1 := by norm_num
        calc ((v_rad (j_of d) : ℕ) : ℝ)
            ≤ (2 : ℝ) ^ (-18 : ℤ) * (κ₁ * (r : ℝ)) := by
              rw [← mul_assoc]; exact h2
          _ ≤ 1 * (κ₁ * (r : ℝ)) :=
              mul_le_mul_of_nonneg_right hp (mul_nonneg hκ0.le (Nat.cast_nonneg r))
          _ = κ₁ * (r : ℝ) := one_mul _
      have hrpow_le : (((v_rad (j_of d) : ℕ) : ℝ) / (r : ℝ)) ^ pMinus ≤ κ₁ ^ pMinus :=
        Real.rpow_le_rpow (by positivity) hvr_le_κ (zero_le_one.trans hpM1.le)
      calc criticalA r / A_v d
          ≤ c_A⁻¹ * (((v_rad (j_of d) : ℕ) : ℝ) / (r : ℝ)) ^ pMinus := h1
        _ ≤ C_base0 * κ₁ ^ pMinus :=
            mul_le_mul (le_max_right C_0 _) hrpow_le (by positivity) (zero_le_one.trans hCb0_ge1)
    have hB3_alg := AppBCapacityChain.lem_B_3_chain_product hq1 (hP_nn i)
      (h.critical.criticalA_pos m_first) hAr_pos hCM_chain_pos hCb0_ge1 hκ0
      T_d gStep A_v (fun d => (hgS_cmp d).1) (fun d => (hgS_cmp d).2.1)
      (fun d => h.critical.criticalA_pos _) hfirst hchain hlast_le
      (fun d => (hgS_cmp d).2.2) hArAv
    have hArAm : criticalA r / criticalA m_first ≤ c_A⁻¹ := by
      have hm1 : 1 ≤ m_first := (hm_ge_ϱ (j_of d0)).2
      have hmr : m_first ≤ r := by omega
      have h1 := hA_inv_ratio m_first hm1 hmr
      have hdiv1 : (m_first : ℝ) / (r : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hmr)
      have hrpow1 : ((m_first : ℝ) / (r : ℝ)) ^ pMinus ≤ 1 :=
        Real.rpow_le_one (by positivity) hdiv1 (zero_le_one.trans hpM1.le)
      exact h1.trans (mul_le_of_le_one_right (inv_nonneg.mpr hc_A.le) hrpow1)
    have hpref_le : (C_M_chain * C_base0) * (criticalA r / criticalA m_first) ≤ K_pref :=
      (mul_le_mul_of_nonneg_left hArAm (by positivity)).trans (le_max_right 1 _)
    have hprod_nn : 0 ≤ ∏ d : Fin q, ((C_M_chain * C_base0 ^ 3) * (T_d d + κ₁ ^ pMinus)) :=
      Finset.prod_nonneg fun d _ => mul_nonneg (by positivity)
        (add_nonneg (hgS_cmp d).1 (Real.rpow_pos_of_pos hκ0 pMinus).le)
    have hK_pow : K_pref ≤ K_pref ^ q :=
      le_self_pow₀ hK_pref_ge1 (Nat.ne_of_gt hq1)
    have hprod_absorb :
        K_pref * (∏ d : Fin q, ((C_M_chain * C_base0 ^ 3) * (T_d d + κ₁ ^ pMinus))) ≤
          ∏ d : Fin q, (C_M_out * (T_d d + κ₁ ^ pMinus)) := by
      calc K_pref * (∏ d : Fin q, ((C_M_chain * C_base0 ^ 3) * (T_d d + κ₁ ^ pMinus)))
          ≤ K_pref ^ q * (∏ d : Fin q, ((C_M_chain * C_base0 ^ 3) * (T_d d + κ₁ ^ pMinus))) :=
            mul_le_mul_of_nonneg_right hK_pow hprod_nn
        _ = (∏ _d : Fin q, K_pref) *
              (∏ d : Fin q, ((C_M_chain * C_base0 ^ 3) * (T_d d + κ₁ ^ pMinus))) := by
            rw [Fin.prod_const]
        _ = ∏ d : Fin q, ((K_pref * (C_M_chain * C_base0 ^ 3)) * (T_d d + κ₁ ^ pMinus)) := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun _ _ => by ring
        _ ≤ ∏ d : Fin q, (C_M_out * (T_d d + κ₁ ^ pMinus)) := by
            refine Finset.prod_le_prod₀ (fun d _ => mul_nonneg (by positivity)
              (add_nonneg (hgS_cmp d).1 (Real.rpow_pos_of_pos hκ0 _).le)) fun d _ => ?_
            exact mul_le_mul_of_nonneg_right (le_max_right 1 _)
              (add_nonneg (hgS_cmp d).1 (Real.rpow_pos_of_pos hκ0 _).le)
    have hreindex :
        (∏ d : Fin q, (C_M_out * (T_d d + κ₁ ^ pMinus))) =
          ∏ j ∈ Si, (C_M_out * (J_box.pairMeasure
            (embBox (bandSet (y i) (v_rad j / 64)))
            (embBox (bandSet (y i) (64 * v_rad j))) /
            criticalA (v_rad j) + κ₁ ^ pMinus)) := by
      rw [← Finset.prod_coe_sort Si]
      exact Equiv.prod_comp ord.toEquiv (fun j : Si =>
        C_M_out * (J_box.pairMeasure
          (embBox (bandSet (y i) (v_rad j.1 / 64)))
          (embBox (bandSet (y i) (64 * v_rad j.1))) /
          criticalA (v_rad j.1) + κ₁ ^ pMinus))
    rw [← hreindex]
    exact (hB3_alg.trans (mul_le_mul_of_nonneg_right hpref_le hprod_nn)).trans hprod_absorb

open scoped Classical in
/-- **Lemma B.4 (`cap:single`, public v3):**
Proved completely from **Lemma B.3 (`lem_B_3_cap_product`)**,
`AppBCapacityChain.lem_B_4_product_decay`, and `cube_visit_reduction`. -/
theorem lem_B_4_cap_single {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hLemB1 : LemB1MeetSeveral)
    (hColl : OrderedA3Therm56Collapsed δ)
    (hB2 : CapacityInputs δ)
    (B : ℝ) (hB : 1 ≤ B) :
    ∃ (κ₁ : ℝ) (K₀ : ℕ), 0 < κ₁ ∧ κ₁ ≤ 1 ∧ 1 ≤ K₀ ∧
      ∀ (K : ℕ), K₀ ≤ K →
        ∃ (c_def c₁_B4 : ℝ) (r₀ : ℕ), 0 < c_def ∧ 0 < c₁_B4 ∧ 64 ≤ r₀ ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            0 ≤ β ∧
            let N := firstExcessScale β δ
            ∀ (M_box r : ℕ),
              r₀ ≤ r → (r : ℝ) ≤ c₁_B4 * (N : ℝ) →
              let ϱ₀ : ℕ := ⌊(2 : ℝ) ^ (-(18 * (K + 2) : ℤ)) * κ₁ * (r : ℝ)⌋₊
              1 ≤ ϱ₀ ∧
              ∀ {k : ℕ} (y q_ctr : Fin k → Site) (x : Site)
                (h0 : (0 : Site) ∈ cube M_box) (hx : x ∈ cube M_box),
                1 ≤ k →
                (∀ i : Fin k, supDist (y i) (q_ctr i) ≤ r) →
                (∀ i j : Fin k, i ≠ j → 18 * r ≤ supDist (y i) (y j)) →
                (∀ i : Fin k, 3 * r ≤ supDist (y i) 0 ∧ 3 * r ≤ supDist (y i) x) →
                (∀ i : Fin k, closedCube (y i) r ⊆ cube M_box) →
                (∀ i : Fin k, AppBB10.AdmissibleAt β (AppBB10.ordFirstExcessScale β (δ / 8)) M_box (y i)) →
                let F_box := boxSubFiniteGraph M_box (fun _ => max β 0) (fun _ => le_max_right _ _)
                let isDeficientHit (D : Finset Site) : Prop :=
                  ∀ (i : Fin k),
                    (D ∩ closedCube (y i) ϱ₀).Nonempty ∧
                    ∀ (π : Site → ℝ),
                      (∀ z, 0 ≤ π z) →
                      (∀ z, z ∉ D ∩ closedCube (q_ctr i) (4 * r) → π z = 0) →
                      (∑ z ∈ D ∩ closedCube (q_ctr i) (4 * r), π z = 1) →
                      (criticalA r / c_def) ≤ F_box.pairMeasure (fun w => π w.1) (fun w => π w.1)
                (∑ D ∈ (cube M_box).powerset.filter (fun D => isDeficientHit D),
                  singleCurrentCompWeight β M_box h0 hx D) ≤
                  (4 / 3 : ℝ) * Real.exp (-(B * ((k * K : ℕ) : ℝ))) := by
  let pMinus : ℝ := (1 + 2 * Δ) / 2
  let pPlus : ℝ := (2 * Δ + 3 / 2) / 2
  have hpM1 : 1 < pMinus := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpM2 : pMinus < 2 * Δ := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpP1 : 2 * Δ < pPlus := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  have hpP2 : pPlus < 3 / 2 := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  obtain ⟨c_A, C_A, hc_A, hC_A, _, hA_ratio⟩ :=
    h.critical.critical_pair_bounds pMinus pPlus hpM1 hpM2 hpP1 hpP2
  obtain ⟨cstar, ν₀, hcstar, hν₀, hB3⟩ := lem_B_3_cap_product h hLemB1 hColl
  obtain ⟨D₀, M_loss, C_clock, hD₀, hM_loss, hC_clock, hLT_part2⟩ :=
    hB2.cube_visit_reduction cstar ν₀ hcstar hν₀ B hB
  obtain ⟨C_M, hCM_ge1, hB3_ev⟩ := hB3 M_loss hM_loss
  let θ : ℝ := 1 / 8
  have hθ_pos : 0 < θ := by norm_num
  let δ₁ : ℝ := (1 / 2 : ℝ) * C_M⁻¹ * Real.exp (-(4 * (D₀ + 3) / θ))
  have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; positivity
  obtain ⟨K₁, ε_cap, η_min, c₁_lt, hK₁, hε_cap, hη_min, hc₁_lt, hLT_ev⟩ := hLT_part2 δ₁ hδ₁_pos
  -- Choose `κ₁ > 0` small enough that `κ₁ ≤ 1/4`, `((K₁ : ℝ) + 500) * κ₁ < 1/4`, and `κ₁ ^ pMinus ≤ δ₁`.
  let κ₁ : ℝ := min (1 / 8) (min (1 / (8 * ((K₁ : ℝ) + 500))) (min 1 (δ₁ / 2)))
  have hκ₁_pos : 0 < κ₁ := by
    refine lt_min (by norm_num) (lt_min ?_ (lt_min zero_lt_one (half_pos hδ₁_pos)))
    positivity
  have hκ₁_le_quarter : κ₁ ≤ 1 / 4 := (min_le_left _ _).trans (by norm_num)
  have hκ₁_K₁ : ((K₁ : ℝ) + 500) * κ₁ < 1 / 4 := by
    have hle : κ₁ ≤ 1 / (8 * ((K₁ : ℝ) + 500)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hpos : 0 < (K₁ : ℝ) + 500 := by positivity
    calc ((K₁ : ℝ) + 500) * κ₁
        ≤ ((K₁ : ℝ) + 500) * (1 / (8 * ((K₁ : ℝ) + 500))) :=
          mul_le_mul_of_nonneg_left hle hpos.le
      _ = 1 / 8 := by field_simp [hpos.ne']
      _ < 1 / 4 := by norm_num
  have hκ₁_le1 : κ₁ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκ₁_pM : κ₁ ^ pMinus ≤ δ₁ := by
    have h1 : κ₁ ^ pMinus ≤ κ₁ ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hκ₁_pos hκ₁_le1 hpM1.le
    rw [Real.rpow_one] at h1
    have h2 : κ₁ ≤ δ₁ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  obtain ⟨K_clk, hK_clk⟩ := exists_nat_ge C_clock
  let K₀ : ℕ := max 1 K_clk
  have hK₀_ge1 : 1 ≤ K₀ := le_max_left _ _
  refine ⟨κ₁, K₀, hκ₁_pos, hκ₁_le1, hK₀_ge1, fun K hK => ?_⟩
  have hK_ge1 : 1 ≤ K := hK₀_ge1.trans hK
  have hC_clock_exp : C_clock ≤ Real.exp (K : ℝ) := by
    have h1 : C_clock ≤ (K : ℝ) := hK_clk.trans (Nat.cast_le.mpr ((le_max_right 1 K_clk).trans hK))
    exact h1.trans ((by linarith : (K : ℝ) ≤ (K : ℝ) + 1).trans (Real.add_one_le_exp (K : ℝ)))
  -- Choose `c_def` and `r₀` for given `K`:
  let scale_min : ℝ := (1 / 2 : ℝ) * (2 : ℝ) ^ (-(18 * (K : ℤ))) * κ₁
  have hscale_pos : 0 < scale_min := by dsimp [scale_min]; positivity
  let c_def : ℝ := (ε_cap / C_A) * scale_min ^ pPlus
  have hc_def_pos : 0 < c_def := by dsimp [c_def]; positivity
  let c₁_B4 : ℝ := min cstar c₁_lt
  have hc₁_B4_pos : 0 < c₁_B4 := lt_min hcstar hc₁_lt
  let r_need : ℝ := max 64 ((2 + 4 / η_min) / ((2 : ℝ) ^ (-(18 * (K + 2) : ℤ)) * κ₁))
  obtain ⟨r_nat, hr_nat⟩ := exists_nat_ge r_need
  let r₀ : ℕ := max 64 r_nat
  refine ⟨c_def, c₁_B4, r₀, hc_def_pos, hc₁_B4_pos, le_max_left _ _, ?_⟩
  filter_upwards [hB3_ev, hLT_ev] with β ⟨hβ_nn, hB3_β⟩ ⟨_, hLT_β⟩
  refine ⟨hβ_nn, ?_⟩
  intro N M_box r hr_ge hr_le ϱ₀
  have hr64 : 64 ≤ r := (le_max_left 64 r_nat).trans hr_ge
  have hr_ge_need : r_need ≤ (r : ℝ) :=
    hr_nat.trans (Nat.cast_le.mpr ((le_max_right 64 r_nat).trans hr_ge))
  have hden_ϱ_pos : 0 < (2 : ℝ) ^ (-(18 * (K + 2) : ℤ)) * κ₁ := by positivity
  have hϱ_real_ge : 2 + 4 / η_min ≤ (2 : ℝ) ^ (-(18 * (K + 2) : ℤ)) * κ₁ * (r : ℝ) := by
    have h1 : (2 + 4 / η_min) / ((2 : ℝ) ^ (-(18 * (K + 2) : ℤ)) * κ₁) ≤ (r : ℝ) :=
      (le_max_right 64 _).trans hr_ge_need
    have := (div_le_iff₀ hden_ϱ_pos).mp h1
    linarith
  have hϱ_ge2 : 2 ≤ ϱ₀ := by
    refine Nat.le_floor ?_
    have : (0 : ℝ) < 4 / η_min := by positivity
    push_cast; linarith
  have hϱ_ge1 : 1 ≤ ϱ₀ := by omega
  have hϱ_lb_half : (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(18 * (K + 2) : ℤ)) * κ₁ * (r : ℝ)) ≤ (ϱ₀ : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((2 : ℝ) ^ (-(18 * (K + 2) : ℤ)) * κ₁ * (r : ℝ))
    have hϱ1 : (1 : ℝ) ≤ (ϱ₀ : ℝ) := by exact_mod_cast hϱ_ge1
    change _ < (ϱ₀ : ℝ) + 1 at hlt
    linarith
  have hη_v0 : 2 ≤ η_min * ((2 ^ 36 * ϱ₀ : ℕ) : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((2 : ℝ) ^ (-(18 * (K + 2) : ℤ)) * κ₁ * (r : ℝ))
    change _ < (ϱ₀ : ℝ) + 1 at hlt
    have hϱ_gt : 4 / η_min ≤ (ϱ₀ : ℝ) := by linarith
    have h1 : 4 ≤ η_min * (ϱ₀ : ℝ) := by
      have := (div_le_iff₀ hη_min).mp hϱ_gt
      linarith
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ 36 := by norm_num
    push_cast
    nlinarith
  refine ⟨hϱ_ge1, ?_⟩
  intro k y q_ctr x h0 hx hk1 hyq hy_sep hy_0x hy_in hadm F_box isDeficientHit
  -- Invoke `hLT_β` by proving the product-decay premise from `hB3_β` + `lem_B_4_product_decay`:
  let v_rad (j : Fin K) : ℕ := 2 ^ (18 * (j.1 + 2)) * ϱ₀
  let embBox (Q : Finset Site) : cube M_box → ℝ := fun w => uniformWeight Q w.1
  let ι_box : Site → Option (cube M_box) :=
    fun z => if hz : z ∈ cube M_box then some ⟨z, hz⟩ else none
  have hprod_premise :
      ∀ (K_sub : BoxEdge M_box → ℝ) (hK_nn : ∀ e, 0 ≤ K_sub e),
        (∀ e, K_sub e ≤ max β 0) →
        let J_box := boxSubFiniteGraph M_box K_sub hK_nn
        let J_edge := boxSubEdgeGraph M_box K_sub hK_nn
        let goodBands : Finset (Fin k × Fin K) :=
          Finset.univ.filter fun iv =>
            bandLoss F_box J_box ι_box (y iv.1) (v_rad iv.2 / 64) ν₀ ≤ M_loss ∧
            bandLoss F_box J_box ι_box (y iv.1) (64 * v_rad iv.2) ν₀ ≤ M_loss ∧
            J_box.pairMeasure (embBox (bandSet (y iv.1) (v_rad iv.2 / 64)))
              (embBox (bandSet (y iv.1) (64 * v_rad iv.2))) /
              criticalA (v_rad iv.2) < δ₁
        (1 / 32 : ℝ) * ((k * K : ℕ) : ℝ) ≤ (goodBands.card : ℝ) →
        let v₀ : cube M_box := ⟨0, h0⟩
        let vx : cube M_box := ⟨x, hx⟩
        let A : Finset (cube M_box) := if v₀ = vx then ∅ else {v₀, vx}
        let B_sub (i : Fin k) : Finset (cube M_box) := boxSubCube M_box (y i) ϱ₀
        J_edge.twoCurrentEventWeight A
          (fun n₁ n₂ => ∀ i : Fin k, ∃ b ∈ B_sub i,
            J_edge.connectedIn Finset.univ n₁ n₂ v₀ b) /
        ((2 : ℝ) ^ (-(2 * Fintype.card (cube M_box) : ℤ)) *
          J_edge.partFnOn Finset.univ Finset.univ (fun _ => true) ^ 2) ≤
          Real.exp (-((D₀ + 2) * ((k * K : ℕ) : ℝ))) := by
    intro K_sub hK_nn hK_le J_box J_edge goodBands hgood_card v₀ vx A B_sub
    have hr_cstar : (r : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ) :=
      hr_le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
    have hB3_app := hB3_β M_box r K κ₁ hr64 hr_cstar hK_ge1 hκ₁_pos hκ₁_le_quarter hϱ_ge1
      y x h0 hx hy_sep hy_0x hy_in K_sub hK_nn hK_le goodBands
      (fun iv hiv => ⟨(Finset.mem_filter.mp hiv).2.1, (Finset.mem_filter.mp hiv).2.2.1⟩)
    -- Bound each factor in `∏ iv ∈ goodBands` by `2 * C_M * δ₁`:
    have hfac_le : ∀ iv ∈ goodBands,
        0 ≤ C_M * (J_box.pairMeasure (embBox (bandSet (y iv.1) (v_rad iv.2 / 64)))
          (embBox (bandSet (y iv.1) (64 * v_rad iv.2))) / criticalA (v_rad iv.2) + κ₁ ^ pMinus) ∧
        C_M * (J_box.pairMeasure (embBox (bandSet (y iv.1) (v_rad iv.2 / 64)))
          (embBox (bandSet (y iv.1) (64 * v_rad iv.2))) / criticalA (v_rad iv.2) + κ₁ ^ pMinus) ≤
          2 * C_M * δ₁ := by
      intro iv hiv
      have hT_lt : J_box.pairMeasure (embBox (bandSet (y iv.1) (v_rad iv.2 / 64)))
          (embBox (bandSet (y iv.1) (64 * v_rad iv.2))) / criticalA (v_rad iv.2) < δ₁ :=
        (Finset.mem_filter.mp hiv).2.2.2
      -- Also `J_box.pairMeasure ≥ 0` by Griffiths' first inequality!
      have hJ_nn : 0 ≤ J_box.pairMeasure (embBox (bandSet (y iv.1) (v_rad iv.2 / 64)))
          (embBox (bandSet (y iv.1) (64 * v_rad iv.2))) := by
        unfold FiniteGraph.pairMeasure
        refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ => ?_
        have hu : 0 ≤ embBox (bandSet (y iv.1) (v_rad iv.2 / 64)) u := by
          dsimp [embBox]; unfold uniformWeight
          by_cases hm : u.1 ∈ bandSet (y iv.1) (v_rad iv.2 / 64) <;> simp [hm]
        have hw : 0 ≤ embBox (bandSet (y iv.1) (64 * v_rad iv.2)) w := by
          dsimp [embBox]; unfold uniformWeight
          by_cases hm : w.1 ∈ bandSet (y iv.1) (64 * v_rad iv.2) <;> simp [hm]
        have hp : 0 ≤ J_box.pair u w := by
          unfold FiniteGraph.pair FiniteGraph.expect
          have heq : (fun σ : cube M_box → Bool => spin (σ u) * spin (σ w)) =
              spinProd (Pi.single u 1 + Pi.single w 1) := by
            funext σ; rw [spinProd_add, spinProd_single, spinProd_single]
          rw [heq]
          exact gibbsMean_spinProd_nonneg J_box.J J_box.nonneg _ (fun _ => le_rfl) _
        exact mul_nonneg (mul_nonneg hu hw) hp
      have hT_nn : 0 ≤ J_box.pairMeasure (embBox (bandSet (y iv.1) (v_rad iv.2 / 64)))
          (embBox (bandSet (y iv.1) (64 * v_rad iv.2))) / criticalA (v_rad iv.2) :=
        div_nonneg hJ_nn (h.critical.criticalA_pos _).le
      have hsum_le2 : J_box.pairMeasure (embBox (bandSet (y iv.1) (v_rad iv.2 / 64)))
          (embBox (bandSet (y iv.1) (64 * v_rad iv.2))) / criticalA (v_rad iv.2) +
          κ₁ ^ pMinus ≤ 2 * δ₁ := by
        linarith only [hT_lt, hκ₁_pM]
      refine ⟨mul_nonneg (zero_le_one.trans hCM_ge1)
        (add_nonneg hT_nn (Real.rpow_pos_of_pos hκ₁_pos _).le), ?_⟩
      calc C_M * (J_box.pairMeasure (embBox (bandSet (y iv.1) (v_rad iv.2 / 64)))
            (embBox (bandSet (y iv.1) (64 * v_rad iv.2))) / criticalA (v_rad iv.2) + κ₁ ^ pMinus)
          ≤ C_M * (2 * δ₁) := mul_le_mul_of_nonneg_left hsum_le2 (zero_le_one.trans hCM_ge1)
        _ = 2 * C_M * δ₁ := by ring
    have hprod_le :
        (∏ iv ∈ goodBands,
          (C_M * (J_box.pairMeasure (embBox (bandSet (y iv.1) (v_rad iv.2 / 64)))
            (embBox (bandSet (y iv.1) (64 * v_rad iv.2))) / criticalA (v_rad iv.2) + κ₁ ^ pMinus))) ≤
        (1 : ℝ) ^ k * (2 * C_M * δ₁) ^ ((goodBands.card : ℕ) : ℝ) := by
      rw [one_pow, one_mul, Real.rpow_natCast]
      calc (∏ iv ∈ goodBands, _)
          ≤ ∏ _iv ∈ goodBands, (2 * C_M * δ₁) :=
            Finset.prod_le_prod₀ (fun iv hiv => (hfac_le iv hiv).1) (fun iv hiv => (hfac_le iv hiv).2)
        _ = (2 * C_M * δ₁) ^ goodBands.card := by rw [Finset.prod_const]
    have h1_exp : (1 : ℝ) ^ k ≤ Real.exp ((k * K : ℕ) : ℝ) := by
      rw [one_pow]; exact Real.one_le_exp (Nat.cast_nonneg _)
    have hm_card : (θ / 4) * ((k * K : ℕ) : ℝ) ≤ (goodBands.card : ℝ) := by
      change ((1 / 8 : ℝ) / 4) * ((k * K : ℕ) : ℝ) ≤ (goodBands.card : ℝ)
      linarith only [hgood_card]
    have hdecay := AppBCapacityChain.lem_B_4_product_decay zero_lt_one
      (lt_of_lt_of_le zero_lt_one hCM_ge1)
      hD₀ hθ_pos (Nat.cast_nonneg (k * K)) h1_exp rfl hm_card
    rw [neg_mul] at hdecay
    exact (hB3_app.trans hprod_le).trans hdecay
  have hr_c₁_lt : (r : ℝ) ≤ c₁_lt * (firstExcessScale β δ : ℝ) :=
    hr_le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
  have hLT_app := hLT_β M_box r K κ₁ hr64 hr_c₁_lt hK_ge1 hκ₁_pos hκ₁_K₁ hC_clock_exp
    hϱ_ge1 hη_v0 y x h0 hx hk1 hy_sep hy_0x hy_in hadm hprod_premise
  generalize (cube M_box).powerset = P_set at hLT_app ⊢
  -- Show `isDeficientHit D → isLowCapAt D` via `closedCube (y i) (K₁ * v_rad j) ⊆ closedCube (q_ctr i) (4 * r)`
  -- and `criticalA (v_rad j) / ε_cap ≤ criticalA r / c_def`:
  refine (Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun D _ _ => singleCurrentCompWeight_nonneg β M_box h0 hx D)).trans hLT_app
  intro D hD
  obtain ⟨hD_pow, hD_def⟩ := Finset.mem_filter.mp hD
  refine Finset.mem_filter.mpr ⟨hD_pow, fun i => ⟨(hD_def i).1, fun j π hπ_nn hπ_supp hπ_sum => ?_⟩⟩
  -- 1. `closedCube (y i) (K₁ * v_rad j) ⊆ closedCube (q_ctr i) (4 * r)`:
  have hv_le_κr : ((v_rad j : ℕ) : ℝ) ≤ κ₁ * (r : ℝ) := by
    have h1 : ((v_rad j : ℕ) : ℝ) ≤ (2 : ℝ) ^ (-18 : ℤ) * κ₁ * (r : ℝ) := by
      dsimp [v_rad]; push_cast
      have hϱ_ub : (ϱ₀ : ℝ) ≤ (2 : ℝ) ^ (-(18 * (K + 2) : ℤ)) * κ₁ * (r : ℝ) :=
        Nat.floor_le (by positivity)
      have hj_le : (18 * (j.1 + 2) : ℤ) - (18 * (K + 2) : ℤ) ≤ -18 := by have := j.2; omega
      have hp : (2 : ℝ) ^ (18 * (j.1 + 2) : ℕ) * (2 : ℝ) ^ (-(18 * (K + 2) : ℤ)) ≤
          (2 : ℝ) ^ (-18 : ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj_le
      calc (2 : ℝ) ^ (18 * (j.1 + 2)) * (ϱ₀ : ℝ)
          ≤ (2 : ℝ) ^ (18 * (j.1 + 2)) * ((2 : ℝ) ^ (-(18 * (K + 2) : ℤ)) * κ₁ * (r : ℝ)) :=
            mul_le_mul_of_nonneg_left hϱ_ub (by positivity)
        _ = ((2 : ℝ) ^ (18 * (j.1 + 2)) * (2 : ℝ) ^ (-(18 * (K + 2) : ℤ))) * (κ₁ * (r : ℝ)) := by ring
        _ ≤ (2 : ℝ) ^ (-18 : ℤ) * (κ₁ * (r : ℝ)) := mul_le_mul_of_nonneg_right hp (by positivity)
        _ = _ := by ring
    have hp1 : (2 : ℝ) ^ (-18 : ℤ) ≤ 1 := by norm_num
    calc ((v_rad j : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ (-18 : ℤ) * (κ₁ * (r : ℝ)) := by rw [← mul_assoc]; exact h1
      _ ≤ 1 * (κ₁ * (r : ℝ)) :=
          mul_le_mul_of_nonneg_right hp1 (mul_nonneg hκ₁_pos.le (Nat.cast_nonneg r))
      _ = κ₁ * (r : ℝ) := one_mul _
  have hK₁v_le_r : K₁ * v_rad j ≤ r := by
    have h1 : ((K₁ * v_rad j : ℕ) : ℝ) ≤ (K₁ : ℝ) * (κ₁ * (r : ℝ)) := by
      push_cast; exact mul_le_mul_of_nonneg_left hv_le_κr (Nat.cast_nonneg K₁)
    have h2 : (K₁ : ℝ) * κ₁ ≤ 1 := by
      have hK₁_nn : (0 : ℝ) ≤ (K₁ : ℝ) := Nat.cast_nonneg K₁
      nlinarith only [hκ₁_K₁, hκ₁_pos, hK₁_nn]
    have h3 : ((K₁ * v_rad j : ℕ) : ℝ) ≤ (r : ℝ) :=
      h1.trans (by
        calc (K₁ : ℝ) * (κ₁ * (r : ℝ))
            = ((K₁ : ℝ) * κ₁) * (r : ℝ) := by ring
          _ ≤ 1 * (r : ℝ) := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg r)
          _ = (r : ℝ) := one_mul _)
    exact_mod_cast h3
  have hsub_cube : D ∩ closedCube (y i) (K₁ * v_rad j) ⊆ D ∩ closedCube (q_ctr i) (4 * r) := by
    intro z hz
    obtain ⟨hzD, hzy⟩ := Finset.mem_inter.mp hz
    refine Finset.mem_inter.mpr ⟨hzD, ?_⟩
    exact closedCube_subset_closedCube (by have := hyq i; omega) hzy
  have hπ_supp' : ∀ z, z ∉ D ∩ closedCube (q_ctr i) (4 * r) → π z = 0 :=
    fun z hz => hπ_supp z (fun h' => hz (hsub_cube h'))
  have hπ_sum' : ∑ z ∈ D ∩ closedCube (q_ctr i) (4 * r), π z = 1 := by
    rw [← Finset.sum_subset hsub_cube (fun z _ hz => hπ_supp z hz)]
    exact hπ_sum
  -- 2. `criticalA (v_rad j) / ε_cap ≤ criticalA r / c_def`:
  have hv_lb : scale_min * (r : ℝ) ≤ ((v_rad j : ℕ) : ℝ) := by
    have h236 : (2 ^ 36 * ϱ₀ : ℕ) ≤ v_rad j :=
      Nat.mul_le_mul_right ϱ₀ (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h1 : (2 : ℝ) ^ 36 * (ϱ₀ : ℝ) ≤ ((v_rad j : ℕ) : ℝ) := by exact_mod_cast h236
    have h2 : (2 : ℝ) ^ 36 * ((1 / 2 : ℝ) * ((2 : ℝ) ^ (-(18 * (K + 2) : ℤ)) * κ₁ * (r : ℝ))) ≤
        (2 : ℝ) ^ 36 * (ϱ₀ : ℝ) := mul_le_mul_of_nonneg_left hϱ_lb_half (by positivity)
    have h3 : (2 : ℝ) ^ (36 : ℕ) * (2 : ℝ) ^ (-(18 * (K + 2) : ℤ)) =
        (2 : ℝ) ^ (-(18 * (K : ℤ))) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; push_cast; omega
    have h4 : (2 : ℝ) ^ 36 * ((1 / 2 : ℝ) * ((2 : ℝ) ^ (-(18 * (K + 2) : ℤ)) * κ₁ * (r : ℝ))) =
        scale_min * (r : ℝ) := by
      dsimp [scale_min]
      calc (2 : ℝ) ^ 36 * ((1 / 2 : ℝ) * ((2 : ℝ) ^ (-(18 * (K + 2) : ℤ)) * κ₁ * (r : ℝ)))
          = (1 / 2 : ℝ) * ((2 : ℝ) ^ (36 : ℕ) * (2 : ℝ) ^ (-(18 * (K + 2) : ℤ))) * κ₁ * (r : ℝ) := by ring
        _ = _ := by rw [h3]
    linarith only [h1, h2, h4]
  have hv1 : 1 ≤ v_rad j := by
    have : 2 ^ 36 * 1 ≤ v_rad j :=
      (Nat.mul_le_mul_left _ hϱ_ge1).trans
        (Nat.mul_le_mul_right ϱ₀ (Nat.pow_le_pow_right (by norm_num) (by omega)))
    omega
  have hvr : v_rad j ≤ r := by
    have : 1 * v_rad j ≤ K₁ * v_rad j := Nat.mul_le_mul_right _ hK₁
    omega
  have hAv_ub : criticalA (v_rad j) / criticalA r ≤ C_A * scale_min ^ (-pPlus) := by
    have h1 := (hA_ratio (v_rad j) r hv1 hvr).2
    have hrat_ub : (r : ℝ) / ((v_rad j : ℕ) : ℝ) ≤ scale_min⁻¹ := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hv1)]
      have hmul_inv := mul_le_mul_of_nonneg_left hv_lb (inv_nonneg.mpr hscale_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hscale_pos.ne', one_mul] at hmul_inv
      exact hmul_inv
    have hrpow : ((r : ℝ) / ((v_rad j : ℕ) : ℝ)) ^ pPlus ≤ scale_min ^ (-pPlus) := by
      rw [Real.rpow_neg hscale_pos.le, ← Real.inv_rpow hscale_pos.le]
      exact Real.rpow_le_rpow (by positivity) hrat_ub (zero_le_one.trans (hpM1.trans hpM2).le |>.trans hpP1.le)
    exact h1.trans (mul_le_mul_of_nonneg_left hrpow hC_A.le)
  have hcap_cmp : criticalA (v_rad j) / ε_cap ≤ criticalA r / c_def := by
    have hAr_pos : 0 < criticalA r := h.critical.criticalA_pos r
    rw [div_le_div_iff₀ hε_cap hc_def_pos]
    have h1 : criticalA (v_rad j) ≤ C_A * scale_min ^ (-pPlus) * criticalA r :=
      (div_le_iff₀ hAr_pos).mp hAv_ub
    have h2 : c_def * (C_A * scale_min ^ (-pPlus)) = ε_cap := by
      dsimp [c_def]
      have hsp : scale_min ^ pPlus * scale_min ^ (-pPlus) = 1 := by
        rw [← Real.rpow_add hscale_pos, add_neg_cancel, Real.rpow_zero]
      calc (ε_cap / C_A) * scale_min ^ pPlus * (C_A * scale_min ^ (-pPlus))
          = (ε_cap / C_A * C_A) * (scale_min ^ pPlus * scale_min ^ (-pPlus)) := by ring
        _ = ε_cap := by rw [div_mul_cancel₀ _ hC_A.ne', hsp, mul_one]
    calc criticalA (v_rad j) * c_def
        ≤ (C_A * scale_min ^ (-pPlus) * criticalA r) * c_def :=
          mul_le_mul_of_nonneg_right h1 hc_def_pos.le
      _ = criticalA r * (c_def * (C_A * scale_min ^ (-pPlus))) := by ring
      _ = criticalA r * ε_cap := by rw [h2]
  exact hcap_cmp.trans ((hD_def i).2 π hπ_nn hπ_supp' hπ_sum')

/-- Cell `q : Fin 3 → ℤ` of side `r` (`[q_i r, (q_i + 1) r)` in each coordinate). -/
def cellSet (r : ℕ) (q : Fin 3 → ℤ) : Finset Site :=
  Fintype.piFinset fun i : Fin 3 => Finset.Ico (q i * (r : ℤ)) ((q i + 1) * (r : ℤ))

/-- Anchor / center site `q_i * r` of cell `q`. -/
def cellCenter (r : ℕ) (q : Fin 3 → ℤ) : Site :=
  fun i : Fin 3 => q i * (r : ℤ)

/-- Grid of mark centers `y` covering `cellSet r q` by `closedCube y ϱ₀` (`ϱ₀ ≥ 1`). -/
def markGrid (r ϱ₀ : ℕ) (q : Fin 3 → ℤ) : Finset Site :=
  Fintype.piFinset fun i : Fin 3 =>
    (Finset.range (r / ϱ₀ + 1)).image fun m : ℕ => q i * (r : ℤ) + ((m * ϱ₀ : ℕ) : ℤ)

private lemma mem_cellSet_supDist {r : ℕ} {q : Fin 3 → ℤ} {z : Site}
    (hz : z ∈ cellSet r q) : supDist z (cellCenter r q) ≤ r := by
  unfold supDist
  rw [supNorm_le_iff']
  intro i
  unfold cellSet at hz
  have hi := Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp hz) i)
  have hexp : (q i + 1) * (r : ℤ) = q i * (r : ℤ) + (r : ℤ) := by ring
  rw [Pi.sub_apply, cellCenter]
  omega

private lemma markGrid_covers_cellSet {r ϱ₀ : ℕ} (hϱ : 1 ≤ ϱ₀) (q : Fin 3 → ℤ)
    {z : Site} (hz : z ∈ cellSet r q) :
    ∃ y ∈ markGrid r ϱ₀ q, z ∈ closedCube y ϱ₀ := by
  unfold cellSet at hz
  have hcoord : ∀ i : Fin 3, q i * (r : ℤ) ≤ z i ∧ z i < (q i + 1) * (r : ℤ) :=
    fun i => Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp hz) i)
  let m (i : Fin 3) : ℕ := (z i - q i * (r : ℤ)).toNat / ϱ₀
  let y : Site := fun i => q i * (r : ℤ) + ((m i * ϱ₀ : ℕ) : ℤ)
  refine ⟨y, ?_, ?_⟩
  · unfold markGrid
    rw [Fintype.mem_piFinset]
    intro i
    refine Finset.mem_image.mpr ⟨m i, Finset.mem_range.mpr ?_, rfl⟩
    have hlt_r : (z i - q i * (r : ℤ)).toNat < r := by
      have h1 := (hcoord i).1
      have h2 := (hcoord i).2
      have hexp : (q i + 1) * (r : ℤ) = q i * (r : ℤ) + (r : ℤ) := by ring
      omega
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hlt_r.le)
  · rw [mem_closedCube_iff_supDist]
    unfold supDist
    rw [supNorm_le_iff']
    intro i
    have h1 := (hcoord i).1
    set d : ℕ := (z i - q i * (r : ℤ)).toNat
    have hd_eq : z i - q i * (r : ℤ) = (d : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
    have hdiv : d / ϱ₀ * ϱ₀ + d % ϱ₀ = d := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod d ϱ₀
    have hmod := Nat.mod_lt d (by omega : 0 < ϱ₀)
    have hdiff : z i - y i = ((d % ϱ₀ : ℕ) : ℤ) := by
      have hm_eq : m i * ϱ₀ = d / ϱ₀ * ϱ₀ := rfl
      have hy_eq : y i = q i * (r : ℤ) + ((d / ϱ₀ * ϱ₀ : ℕ) : ℤ) := rfl
      rw [hy_eq]
      omega
    rw [Pi.sub_apply, hdiff]
    omega

private lemma mem_markGrid_supDist {r ϱ₀ : ℕ} {q : Fin 3 → ℤ} {y : Site}
    (hy : y ∈ markGrid r ϱ₀ q) : supDist y (cellCenter r q) ≤ r := by
  unfold supDist
  rw [supNorm_le_iff']
  intro i
  unfold markGrid at hy
  obtain ⟨m, hm, hyi⟩ := Finset.mem_image.mp ((Fintype.mem_piFinset.mp hy) i)
  have hm_le : m ≤ r / ϱ₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hmϱ : m * ϱ₀ ≤ r := (Nat.mul_le_mul_right ϱ₀ hm_le).trans (Nat.div_mul_le_self r ϱ₀)
  rw [Pi.sub_apply, ← hyi, cellCenter]
  omega

private lemma markGrid_card_le (r ϱ₀ : ℕ) (q : Fin 3 → ℤ) :
    (markGrid r ϱ₀ q).card ≤ (r / ϱ₀ + 1) ^ 3 := by
  unfold markGrid
  rw [Fintype.card_piFinset, Fin.prod_univ_three]
  have h1 : ∀ i : Fin 3, ((Finset.range (r / ϱ₀ + 1)).image
      fun m : ℕ => q i * (r : ℤ) + ((m * ϱ₀ : ℕ) : ℤ)).card ≤ r / ϱ₀ + 1 :=
    fun _ => Finset.card_image_le.trans (by simp)
  calc _ ≤ (r / ϱ₀ + 1) * (r / ϱ₀ + 1) * (r / ϱ₀ + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul (h1 0) (h1 1)) (h1 2)
    _ = (r / ϱ₀ + 1) ^ 3 := by ring

open scoped Classical in
/-- **Proposition B.2 (`cap:main`, public v3):**
For every `P ≥ 1`, there exist `c_def > 0`, `c₁_B2 > 0`, and `r₀ ≥ 64` such that for all `β > β_c`
close to `β_c`, `r₀ ≤ r ≤ c₁_B2 N(β)`, `k ≥ 1`, and cells `q_1, ..., q_k` at mutual center distances
`≥ 20 r`, center distances `≥ 4 r` from `0` and `x`, and `closedCube (cellCenter r (q_i)) (2 * r) ⊆ cube M_box`,
the single-current weight `G_F(0, x) * Pr^{0x}(all q_i visited and c_def-deficient)` is `≤ exp(-P k)`.
Proved completely from **Lemma B.4 (`lem_B_4_cap_single`)**, 3D grid covering (`markGrid`), and
`AppBCapacityChain.prop_B_2_union_bound`! -/
theorem prop_B_2_cap_main {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hLemB1 : LemB1MeetSeveral)
    (hColl : OrderedA3Therm56Collapsed δ)
    (hB2 : CapacityInputs δ)
    (P : ℝ) (hP : 1 ≤ P) :
    ∃ (c_def c₁_B2 : ℝ) (r₀ : ℕ), 0 < c_def ∧ 0 < c₁_B2 ∧ 64 ≤ r₀ ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        0 ≤ β ∧
        let N := firstExcessScale β δ
        ∀ (M_box r : ℕ),
          r₀ ≤ r → (r : ℝ) ≤ c₁_B2 * (N : ℝ) →
          ∀ {k : ℕ} (q : Fin k → (Fin 3 → ℤ)) (x : Site)
            (h0 : (0 : Site) ∈ cube M_box) (hx : x ∈ cube M_box),
            1 ≤ k →
            (∀ i j : Fin k, i ≠ j →
              20 * r ≤ supDist (cellCenter r (q i)) (cellCenter r (q j))) →
            (∀ i : Fin k,
              4 * r ≤ supDist (cellCenter r (q i)) 0 ∧
              4 * r ≤ supDist (cellCenter r (q i)) x) →
            (∀ i : Fin k, closedCube (cellCenter r (q i)) (2 * r) ⊆ cube M_box) →
            (∀ i : Fin k, ∀ y ∈ closedCube (cellCenter r (q i)) r, AppBB10.AdmissibleAt β (AppBB10.ordFirstExcessScale β (δ / 8)) M_box y) →
            let F_box := boxSubFiniteGraph M_box (fun _ => max β 0) (fun _ => le_max_right _ _)
            let isCellVisitedDeficient (D : Finset Site) : Prop :=
              ∀ (i : Fin k),
                (D ∩ cellSet r (q i)).Nonempty ∧
                ∀ (π : Site → ℝ),
                  (∀ z, 0 ≤ π z) →
                  (∀ z, z ∉ D ∩ closedCube (cellCenter r (q i)) (4 * r) → π z = 0) →
                  (∑ z ∈ D ∩ closedCube (cellCenter r (q i)) (4 * r), π z = 1) →
                  (criticalA r / c_def) ≤ F_box.pairMeasure (fun w => π w.1) (fun w => π w.1)
            (∑ D ∈ (cube M_box).powerset.filter (fun D => isCellVisitedDeficient D),
              singleCurrentCompWeight β M_box h0 hx D) ≤
              Real.exp (-(P * (k : ℝ))) := by
  have hB : 1 ≤ P + 40 := by linarith
  obtain ⟨κ₁, K₀_B4, hκ₁, hκ₁_le1, hK₀_B4, hB4⟩ := lem_B_4_cap_single h hLemB1 hColl hB2 (P + 40) hB
  let C_grid : ℝ := (3 * (2 : ℝ) ^ 36) ^ 3
  have hC_grid_pos : 0 < C_grid := by dsimp [C_grid]; positivity
  obtain ⟨K₀_ub, hK₀_ub⟩ := AppBCapacityChain.prop_B_2_union_bound hC_grid_pos hκ₁ hP
  let K : ℕ := max K₀_B4 K₀_ub
  obtain ⟨c_def, c₁_B2, r₀, hc_def, hc₁_B2, hr₀, hB4_ev⟩ := hB4 K (le_max_left _ _)
  refine ⟨c_def, c₁_B2, r₀, hc_def, hc₁_B2, hr₀, ?_⟩
  filter_upwards [hB4_ev] with β ⟨hβ_nn, hB4_β⟩
  refine ⟨hβ_nn, ?_⟩
  intro N M_box r hr_ge hr_le k q x h0 hx hk1 hq_sep hq_0x hq_in hadm F_box isCellVisitedDeficient
  obtain ⟨hϱ_ge1, hB4_apply⟩ := hB4_β M_box r hr_ge hr_le
  set ϱ₀ : ℕ := ⌊(2 : ℝ) ^ (-(18 * (K + 2) : ℤ)) * κ₁ * (r : ℝ)⌋₊
  let Choices : Finset (Fin k → Site) := Fintype.piFinset fun i : Fin k => markGrid r ϱ₀ (q i)
  let E_tot : Finset (Finset Site) :=
    (cube M_box).powerset.filter (fun D => isCellVisitedDeficient D)
  let isHitFor (y : Fin k → Site) (D : Finset Site) : Prop :=
    ∀ (i : Fin k),
      (D ∩ closedCube (y i) ϱ₀).Nonempty ∧
      ∀ (π : Site → ℝ),
        (∀ z, 0 ≤ π z) →
        (∀ z, z ∉ D ∩ closedCube (cellCenter r (q i)) (4 * r) → π z = 0) →
        (∑ z ∈ D ∩ closedCube (cellCenter r (q i)) (4 * r), π z = 1) →
        (criticalA r / c_def) ≤ F_box.pairMeasure (fun w => π w.1) (fun w => π w.1)
  -- Every `D ∈ E_tot` satisfies `isHitFor y D` for at least one `y ∈ Choices`!
  have hcover_D : ∀ D ∈ E_tot, ∃ y ∈ Choices, isHitFor y D := by
    intro D hD
    have hD_cell := (Finset.mem_filter.mp hD).2
    have hex_yi : ∀ i : Fin k, ∃ yi ∈ markGrid r ϱ₀ (q i), (D ∩ closedCube yi ϱ₀).Nonempty := by
      intro i
      obtain ⟨z, hz⟩ := (hD_cell i).1
      obtain ⟨hzD, hzq⟩ := Finset.mem_inter.mp hz
      obtain ⟨yi, hyi_grid, hzyi⟩ := markGrid_covers_cellSet hϱ_ge1 (q i) hzq
      exact ⟨yi, hyi_grid, ⟨z, Finset.mem_inter.mpr ⟨hzD, hzyi⟩⟩⟩
    choose y hy_grid hy_hit using hex_yi
    refine ⟨y, Fintype.mem_piFinset.mpr hy_grid, fun i => ⟨hy_hit i, (hD_cell i).2⟩⟩
  -- Pointwise union bound over `y ∈ Choices`:
  have hunion :
      (∑ D ∈ E_tot, singleCurrentCompWeight β M_box h0 hx D) ≤
        ∑ y ∈ Choices,
          ∑ D ∈ (cube M_box).powerset.filter (fun D => isHitFor y D),
            singleCurrentCompWeight β M_box h0 hx D := by
    have hpt : ∀ D ∈ E_tot,
        singleCurrentCompWeight β M_box h0 hx D ≤
          ∑ y ∈ Choices, if isHitFor y D then singleCurrentCompWeight β M_box h0 hx D else 0 := by
      intro D hD
      obtain ⟨y₀, hy₀_mem, hy₀_hit⟩ := hcover_D D hD
      calc singleCurrentCompWeight β M_box h0 hx D
          = ∑ y ∈ ({y₀} : Finset (Fin k → Site)),
              (if isHitFor y D then singleCurrentCompWeight β M_box h0 hx D else 0) := by
            simp [hy₀_hit]
        _ ≤ ∑ y ∈ Choices,
              (if isHitFor y D then singleCurrentCompWeight β M_box h0 hx D else 0) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.singleton_subset_iff.mpr hy₀_mem)
              fun y _ _ => ?_
            by_cases hh : isHitFor y D
            · rw [if_pos hh]; exact singleCurrentCompWeight_nonneg β M_box h0 hx D
            · rw [if_neg hh]
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun D hD => ?_)
      (fun D _ _ => singleCurrentCompWeight_nonneg β M_box h0 hx D)
    obtain ⟨hDE, hyD⟩ := Finset.mem_filter.mp hD
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hDE).1, hyD⟩
  -- Apply Lemma B.4 to each `y ∈ Choices`:
  have hterm_B4 : ∀ y ∈ Choices,
      (∑ D ∈ (cube M_box).powerset.filter (fun D => isHitFor y D),
        singleCurrentCompWeight β M_box h0 hx D) ≤
      (4 / 3 : ℝ) * Real.exp (-((P + 40) * ((k * K : ℕ) : ℝ))) := by
    intro y hy
    have hy_mem : ∀ i : Fin k, y i ∈ markGrid r ϱ₀ (q i) := Fintype.mem_piFinset.mp hy
    have hyq : ∀ i : Fin k, supDist (y i) (cellCenter r (q i)) ≤ r :=
      fun i => mem_markGrid_supDist (hy_mem i)
    have hy_sep : ∀ i j : Fin k, i ≠ j → 18 * r ≤ supDist (y i) (y j) := by
      intro i j hij
      have hsep := hq_sep i j hij
      have h1 := supDist_triangle (cellCenter r (q i)) (y i) (cellCenter r (q j))
      have h2 := supDist_triangle (y i) (y j) (cellCenter r (q j))
      have hi := hyq i
      have hj := hyq j
      rw [supDist_comm (cellCenter r (q i)) (y i)] at h1
      omega
    have hy_0x : ∀ i : Fin k, 3 * r ≤ supDist (y i) 0 ∧ 3 * r ≤ supDist (y i) x := by
      intro i
      obtain ⟨h0i, hxi⟩ := hq_0x i
      have hi := hyq i
      have ht0 := supDist_triangle (cellCenter r (q i)) (y i) 0
      have htx := supDist_triangle (cellCenter r (q i)) (y i) x
      rw [supDist_comm (cellCenter r (q i)) (y i)] at ht0 htx
      omega
    have hy_in : ∀ i : Fin k, closedCube (y i) r ⊆ cube M_box := by
      intro i
      exact (closedCube_subset_closedCube (by have := hyq i; omega)).trans (hq_in i)
    exact hB4_apply y (fun i => cellCenter r (q i)) x h0 hx hk1 hyq hy_sep hy_0x hy_in
      (fun i => hadm i (y i) ((mem_closedCube_iff_supDist _ _ _).mpr (hyq i)))
  -- Bound `(Choices.card : ℝ) ≤ (C_grid * κ₁ ^ (-3) * 2 ^ (54 * K)) ^ k`:
  have hgrid_card : ∀ i : Fin k,
      ((markGrid r ϱ₀ (q i)).card : ℝ) ≤ C_grid * κ₁ ^ (-(3 : ℝ)) * (2 : ℝ) ^ (54 * K) := by
    intro i
    have hcard_nat := markGrid_card_le r ϱ₀ (q i)
    have hlt := Nat.lt_floor_add_one ((2 : ℝ) ^ (-(18 * (K + 2) : ℤ)) * κ₁ * (r : ℝ))
    change _ < (ϱ₀ : ℝ) + 1 at hlt
    have hϱ1 : (1 : ℝ) ≤ (ϱ₀ : ℝ) := by exact_mod_cast hϱ_ge1
    have h2ϱ : (2 : ℝ) ^ (-(18 * (K + 2) : ℤ)) * κ₁ * (r : ℝ) ≤ 2 * (ϱ₀ : ℝ) := by linarith
    have hr_div_ϱ : (r : ℝ) / (ϱ₀ : ℝ) ≤ 2 * (2 : ℝ) ^ (18 * (K + 2) : ℕ) * κ₁⁻¹ := by
      rw [div_le_iff₀ (by linarith)]
      have hpow_cancel : (2 : ℝ) ^ (18 * (K + 2) : ℕ) * (2 : ℝ) ^ (-(18 * (K + 2) : ℤ)) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        have hexp0 : ((18 * (K + 2) : ℕ) : ℤ) + -(18 * ((K : ℤ) + 2)) = 0 := by push_cast; ring
        rw [hexp0, zpow_zero]
      have hmul := mul_le_mul_of_nonneg_left h2ϱ
        (show 0 ≤ (2 : ℝ) ^ (18 * (K + 2) : ℕ) * κ₁⁻¹ by positivity)
      calc (r : ℝ)
          = ((2 : ℝ) ^ (18 * (K + 2) : ℕ) * (2 : ℝ) ^ (-(18 * (K + 2) : ℤ))) * (κ₁⁻¹ * κ₁) * (r : ℝ) := by
            rw [hpow_cancel, inv_mul_cancel₀ hκ₁.ne', one_mul, one_mul]
        _ = ((2 : ℝ) ^ (18 * (K + 2) : ℕ) * κ₁⁻¹) *
              ((2 : ℝ) ^ (-(18 * (K + 2) : ℤ)) * κ₁ * (r : ℝ)) := by ring
        _ ≤ ((2 : ℝ) ^ (18 * (K + 2) : ℕ) * κ₁⁻¹) * (2 * (ϱ₀ : ℝ)) := hmul
        _ = 2 * (2 : ℝ) ^ (18 * (K + 2) : ℕ) * κ₁⁻¹ * (ϱ₀ : ℝ) := by ring
    have h1_le_rhs : (1 : ℝ) ≤ (2 : ℝ) ^ (18 * (K + 2) : ℕ) * κ₁⁻¹ := by
      have h1 : (1 : ℝ) ≤ κ₁⁻¹ := one_le_inv₀ hκ₁ |>.mpr hκ₁_le1
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (18 * (K + 2) : ℕ) :=
        one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      nlinarith
    have hdiv_nat : ((r / ϱ₀ + 1 : ℕ) : ℝ) ≤ 3 * (2 : ℝ) ^ 36 * (2 : ℝ) ^ (18 * K) * κ₁⁻¹ := by
      have hdiv_le : ((r / ϱ₀ : ℕ) : ℝ) ≤ (r : ℝ) / (ϱ₀ : ℝ) :=
        Nat.cast_div_le
      have hpow_split : (2 : ℝ) ^ (18 * (K + 2) : ℕ) = (2 : ℝ) ^ (18 * K) * (2 : ℝ) ^ 36 := by
        rw [show 18 * (K + 2) = 18 * K + 36 by omega, pow_add]
      rw [hpow_split] at hr_div_ϱ h1_le_rhs
      push_cast
      linarith only [hdiv_le, hr_div_ϱ, h1_le_rhs]
    have hcube : ((r / ϱ₀ + 1 : ℕ) : ℝ) ^ 3 ≤ C_grid * κ₁ ^ (-(3 : ℝ)) * (2 : ℝ) ^ (54 * K) := by
      have h1 : ((r / ϱ₀ + 1 : ℕ) : ℝ) ^ 3 ≤
          (3 * (2 : ℝ) ^ 36 * (2 : ℝ) ^ (18 * K) * κ₁⁻¹) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hdiv_nat 3
      have hκ_cube : (κ₁⁻¹) ^ 3 = κ₁ ^ (-(3 : ℝ)) := by
        rw [inv_pow, ← Real.rpow_natCast κ₁ 3, ← Real.rpow_neg hκ₁.le]
        norm_num
      have h2_cube : ((2 : ℝ) ^ (18 * K)) ^ 3 = (2 : ℝ) ^ (54 * K) := by
        rw [← pow_mul]; congr 1; omega
      refine h1.trans (le_of_eq ?_)
      dsimp [C_grid]
      calc (3 * (2 : ℝ) ^ 36 * (2 : ℝ) ^ (18 * K) * κ₁⁻¹) ^ 3
          = (3 * (2 : ℝ) ^ 36) ^ 3 * (κ₁⁻¹) ^ 3 * ((2 : ℝ) ^ (18 * K)) ^ 3 := by ring
        _ = (3 * (2 : ℝ) ^ 36) ^ 3 * κ₁ ^ (-(3 : ℝ)) * (2 : ℝ) ^ (54 * K) := by
            rw [hκ_cube, h2_cube]
    exact (by exact_mod_cast hcard_nat : ((markGrid r ϱ₀ (q i)).card : ℝ) ≤
      ((r / ϱ₀ + 1 : ℕ) : ℝ) ^ 3).trans hcube
  have hChoices_card :
      (Choices.card : ℝ) ≤ (C_grid * κ₁ ^ (-(3 : ℝ)) * (2 : ℝ) ^ (54 * K)) ^ k := by
    dsimp [Choices]
    rw [Fintype.card_piFinset, Nat.cast_prod]
    calc (∏ i : Fin k, ((markGrid r ϱ₀ (q i)).card : ℝ))
        ≤ ∏ _i : Fin k, (C_grid * κ₁ ^ (-(3 : ℝ)) * (2 : ℝ) ^ (54 * K)) :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hgrid_card i)
      _ = (C_grid * κ₁ ^ (-(3 : ℝ)) * (2 : ℝ) ^ (54 * K)) ^ k := Fin.prod_const k _
  have hexp_pow : Real.exp (-((P + 40) * ((k * K : ℕ) : ℝ))) =
      (Real.exp (-((P + 40) * (K : ℝ)))) ^ k := by
    rw [← Real.exp_nat_mul]
    congr 1; push_cast; ring
  calc (∑ D ∈ E_tot, singleCurrentCompWeight β M_box h0 hx D)
      ≤ ∑ y ∈ Choices,
          ∑ D ∈ (cube M_box).powerset.filter (fun D => isHitFor y D),
            singleCurrentCompWeight β M_box h0 hx D := hunion
    _ ≤ ∑ _y ∈ Choices, (4 / 3 : ℝ) * Real.exp (-((P + 40) * ((k * K : ℕ) : ℝ))) :=
        Finset.sum_le_sum hterm_B4
    _ = (Choices.card : ℝ) * ((4 / 3 : ℝ) * (Real.exp (-((P + 40) * (K : ℝ)))) ^ k) := by
        rw [Finset.sum_const, nsmul_eq_mul, hexp_pow]
    _ ≤ (C_grid * κ₁ ^ (-(3 : ℝ)) * (2 : ℝ) ^ (54 * K)) ^ k *
          ((4 / 3 : ℝ) * (Real.exp (-((P + 40) * (K : ℝ)))) ^ k) :=
        mul_le_mul_of_nonneg_right hChoices_card (by positivity)
    _ = (4 / 3 : ℝ) * (C_grid * κ₁ ^ (-(3 : ℝ)) * (2 : ℝ) ^ (54 * K) *
          Real.exp (-((P + 40) * (K : ℝ)))) ^ k := by
        rw [mul_pow]; ring
    _ ≤ Real.exp (-(P * (k : ℝ))) := hK₀_ub K (le_max_right _ _) k hk1

/-! ### 5. Lemma B.5 (`cap:many`) and Target 1: Proposition B.6 (`cap:gap`) -/

private lemma int_ediv_mul_add_emod (a b : ℤ) : (a / b) * b + a % b = a := by
  calc (a / b) * b + a % b = a % b + b * (a / b) := by ring
    _ = a := Int.emod_add_mul_ediv a b

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have heq : s.filter (fun x => ¬ p x) = s \ s.filter p := by
    ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
  rw [heq, add_comm]
  exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset p s)

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hun : (∑ x ∈ t a ∪ s'.biUnion t, f x) ≤
        (∑ x ∈ t a, f x) + (∑ x ∈ s'.biUnion t, f x) := by
      have h1 := Finset.sum_union_inter (s₁ := t a) (s₂ := s'.biUnion t) (f := f)
      have h2 : 0 ≤ ∑ x ∈ t a ∩ s'.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
      linarith only [h1, h2]
    exact hun.trans (add_le_add le_rfl ih)

private def isCellChain {α : Type*} (R : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: xs => R a b ∧ isCellChain R (b :: xs)

private lemma isCellChain_singleton {α : Type*} (R : α → α → Prop) (a : α) :
    isCellChain R [a] := trivial

private lemma isCellChain_cons {α : Type*} (R : α → α → Prop) (a b : α) (xs : List α) :
    isCellChain R (a :: b :: xs) ↔ R a b ∧ isCellChain R (b :: xs) := Iff.rfl

private lemma isCellChain_imp {α : Type*} {R₁ R₂ : α → α → Prop}
    (h : ∀ a b, R₁ a b → R₂ a b) :
    ∀ L : List α, isCellChain R₁ L → isCellChain R₂ L
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: xs, ⟨h1, h2⟩ => ⟨h a b h1, isCellChain_imp h (b :: xs) h2⟩

private lemma isCellChain_map {α β : Type*} (f : α → β) {R : β → β → Prop} :
    ∀ L : List α, isCellChain (fun a b => R (f a) (f b)) L → isCellChain R (L.map f)
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: b :: xs, ⟨h1, h2⟩ => ⟨h1, isCellChain_map f (b :: xs) h2⟩

private lemma isCellChain_append {α : Type*} (R : α → α → Prop) :
    ∀ (L₁ L₂ : List α),
      isCellChain R (L₁ ++ L₂) ↔
        isCellChain R L₁ ∧ isCellChain R L₂ ∧
        (∀ x, L₁.getLast? = some x → ∀ y, L₂.head? = some y → R x y)
  | [], L₂ => by simp [isCellChain]
  | [a], [] => by simp [isCellChain]
  | [a], b :: ys => by
    simp only [List.singleton_append, isCellChain, List.getLast?_singleton, List.head?_cons,
      Option.some.injEq, forall_eq', true_and]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨h1, h2⟩⟩
  | a :: b :: xs, L₂ => by
    have ih := isCellChain_append R (b :: xs) L₂
    simp only [List.cons_append, isCellChain, ih,
      List.getLast?_cons_of_ne_nil (List.cons_ne_nil b xs)]
    tauto

/-- Cell index `z_i / r` containing a site `z : Site` (`r ≥ 1`). -/
def cellOf (r : ℕ) (z : Site) : Site :=
  fun i : Fin 3 => z i / (r : ℤ)

private lemma mem_cellSet_cellOf {r : ℕ} (hr : 1 ≤ r) (z : Site) :
    z ∈ cellSet r (cellOf r z) := by
  unfold cellSet cellOf
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Ico]
  have hrZ : (0 : ℤ) < (r : ℤ) := by omega
  have hmod0 : 0 ≤ z i % (r : ℤ) := Int.emod_nonneg (z i) (by omega)
  have hmod1 : z i % (r : ℤ) < (r : ℤ) := Int.emod_lt_of_pos (z i) hrZ
  have hdiv : (z i / (r : ℤ)) * (r : ℤ) + z i % (r : ℤ) = z i :=
    int_ediv_mul_add_emod (z i) (r : ℤ)
  have hexp : (z i / (r : ℤ) + 1) * (r : ℤ) = (z i / (r : ℤ)) * (r : ℤ) + (r : ℤ) := by ring
  omega

private lemma cellOf_zero (r : ℕ) : cellOf r 0 = 0 := by
  funext i; simp [cellOf]

private lemma cellCenter_zero (r : ℕ) : cellCenter r 0 = 0 := by
  funext i; simp [cellCenter]

private lemma cellCenter_inj {r : ℕ} (hr : 1 ≤ r) {q₁ q₂ : Site}
    (h : cellCenter r q₁ = cellCenter r q₂) : q₁ = q₂ := by
  funext i
  have hi := congrFun h i
  dsimp [cellCenter] at hi
  exact mul_right_cancel₀ (by omega : (r : ℤ) ≠ 0) hi

private lemma supDist_cellCenter_eq (r : ℕ) (q₁ q₂ : Site) :
    supDist (cellCenter r q₁) (cellCenter r q₂) = supDist q₁ q₂ * r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · unfold supDist supNorm cellCenter
    simp
  · apply le_antisymm
    · unfold supDist
      rw [supNorm_le_iff']
      intro i
      rw [Pi.sub_apply, cellCenter, cellCenter, ← sub_mul, Int.natAbs_mul, Int.natAbs_natCast]
      have hi := natAbs_le_supNorm' (q₁ - q₂) i
      rw [Pi.sub_apply] at hi
      exact Nat.mul_le_mul_right r hi
    · by_contra hlt
      push Not at hlt
      have hpos_q : 1 ≤ supDist q₁ q₂ := by
        by_contra h0
        have hq0 : supDist q₁ q₂ = 0 := by omega
        rw [hq0, Nat.zero_mul] at hlt
        omega
      have hall : ∀ i : Fin 3, (q₁ i - q₂ i).natAbs ≤ supDist q₁ q₂ - 1 := by
        intro i
        have hi := natAbs_le_supNorm' (cellCenter r q₁ - cellCenter r q₂) i
        rw [Pi.sub_apply, cellCenter, cellCenter, ← sub_mul, Int.natAbs_mul,
          Int.natAbs_natCast] at hi
        have hlt_i : (q₁ i - q₂ i).natAbs * r < supDist q₁ q₂ * r := hi.trans_lt hlt
        have hlt_n : (q₁ i - q₂ i).natAbs < supDist q₁ q₂ :=
          (Nat.mul_lt_mul_right hr_pos).mp hlt_i
        omega
      have hsup_le : supDist q₁ q₂ ≤ supDist q₁ q₂ - 1 := by
        unfold supDist
        rw [supNorm_le_iff']
        intro i; rw [Pi.sub_apply]; exact hall i
      omega

private lemma supDist_cellOf_le_one_of_adjacent {r : ℕ} (hr : 1 ≤ r) {a b : Site}
    (h : Adjacent a b) : supDist (cellOf r a) (cellOf r b) ≤ 1 := by
  have hab : supDist a b ≤ 1 := supDist_le_one_of_adjacent h
  unfold supDist
  rw [supNorm_le_iff']
  intro i
  have hi := natAbs_le_supNorm' (a - b) i
  rw [Pi.sub_apply] at hi
  have hai_bi : (a i - b i).natAbs ≤ 1 := hi.trans hab
  have hrZ : (0 : ℤ) < (r : ℤ) := by omega
  have hma0 : 0 ≤ a i % (r : ℤ) := Int.emod_nonneg (a i) (by omega)
  have hma1 : a i % (r : ℤ) < (r : ℤ) := Int.emod_lt_of_pos (a i) hrZ
  have hmb0 : 0 ≤ b i % (r : ℤ) := Int.emod_nonneg (b i) (by omega)
  have hmb1 : b i % (r : ℤ) < (r : ℤ) := Int.emod_lt_of_pos (b i) hrZ
  have hda : (a i / (r : ℤ)) * (r : ℤ) + a i % (r : ℤ) = a i :=
    int_ediv_mul_add_emod (a i) (r : ℤ)
  have hdb : (b i / (r : ℤ)) * (r : ℤ) + b i % (r : ℤ) = b i :=
    int_ediv_mul_add_emod (b i) (r : ℤ)
  set k : ℤ := a i / (r : ℤ) - b i / (r : ℤ)
  have hk_mul : k * (r : ℤ) = (a i - b i) - (a i % (r : ℤ) - b i % (r : ℤ)) := by
    dsimp [k]; linarith
  have hk_bd : -(r : ℤ) ≤ k * (r : ℤ) ∧ k * (r : ℤ) ≤ (r : ℤ) := by omega
  have hk_le1 : k ≤ 1 := by
    by_contra hgt; have : 2 ≤ k := by omega
    nlinarith
  have hk_ge1 : -1 ≤ k := by
    by_contra hlt; have : k ≤ -2 := by omega
    nlinarith
  rw [Pi.sub_apply, cellOf, cellOf]
  change k.natAbs ≤ 1
  omega

private lemma div_le_supDist_zero_cellOf {r : ℕ} (hr : 1 ≤ r) (x : Site) :
    supNorm x / r ≤ supDist 0 (cellOf r x) := by
  rcases Nat.eq_zero_or_pos (supNorm x / r) with h0 | hd_pos
  · omega
  · by_contra hlt
    push Not at hlt
    have hx_pos : 1 ≤ supNorm x := by
      by_contra h0
      have hx0 : supNorm x = 0 := by omega
      rw [hx0, Nat.zero_div] at hd_pos
      omega
    have hall : ∀ i : Fin 3, (x i).natAbs ≤ supNorm x - 1 := by
      intro i
      have hi := natAbs_le_supNorm' (0 - cellOf r x) i
      rw [Pi.sub_apply, Pi.zero_apply, zero_sub, Int.natAbs_neg] at hi
      have hqi_lt : (cellOf r x i).natAbs < supNorm x / r := hi.trans_lt hlt
      have hrZ : (0 : ℤ) < (r : ℤ) := by omega
      have hm0 : 0 ≤ x i % (r : ℤ) := Int.emod_nonneg (x i) (by omega)
      have hm1 : x i % (r : ℤ) < (r : ℤ) := Int.emod_lt_of_pos (x i) hrZ
      have hd : (cellOf r x i) * (r : ℤ) + x i % (r : ℤ) = x i :=
        int_ediv_mul_add_emod (x i) (r : ℤ)
      set m : ℕ := supNorm x / r - 1
      have hm_mul : (m + 1) * r ≤ supNorm x := by
        have : m + 1 = supNorm x / r := by omega
        rw [this]; exact Nat.div_mul_le_self (supNorm x) r
      have hq_le : -(m : ℤ) ≤ cellOf r x i ∧ cellOf r x i ≤ (m : ℤ) := by omega
      have hup : cellOf r x i * (r : ℤ) ≤ (m : ℤ) * (r : ℤ) :=
        mul_le_mul_of_nonneg_right hq_le.2 (by omega)
      have hlo : -((m : ℤ) * (r : ℤ)) ≤ cellOf r x i * (r : ℤ) := by
        have := mul_le_mul_of_nonneg_right hq_le.1 (by omega : (0 : ℤ) ≤ (r : ℤ))
        linarith
      have hmr_z : (m : ℤ) * (r : ℤ) + (r : ℤ) ≤ (supNorm x : ℤ) := by
        have : (((m + 1) * r : ℕ) : ℤ) ≤ (supNorm x : ℤ) := by exact_mod_cast hm_mul
        push_cast at this; linarith
      omega
    have hsup : supNorm x ≤ supNorm x - 1 := (supNorm_le_iff' x _).mpr hall
    omega

/-- Truncate a cell path at the first cell reaching distance `≥ d_nat` from `0`. -/
private def takeUntilDist (d_nat : ℕ) : List Site → List Site
  | [] => []
  | q :: qs => if d_nat ≤ supDist 0 q then [q] else q :: takeUntilDist d_nat qs

private lemma takeUntilDist_spec (d_nat : ℕ) :
    ∀ (C : List Site) (q₀ : Site),
      C.head? = some q₀ →
      supDist 0 q₀ ≤ d_nat →
      isCellChain (fun a b => supDist a b ≤ 1) C →
      (∃ w ∈ C, d_nat ≤ supDist 0 w) →
      ∃ q_end : Site,
        (takeUntilDist d_nat C).head? = some q₀ ∧
        (takeUntilDist d_nat C).getLast? = some q_end ∧
        supDist 0 q_end = d_nat ∧
        isCellChain (fun a b => supDist a b ≤ 1) (takeUntilDist d_nat C) ∧
        ∀ w ∈ takeUntilDist d_nat C, supDist 0 w ≤ d_nat ∧ w ∈ C := by
  intro C
  induction C with
  | nil => intro _ h; simp at h
  | cons q qs ih =>
    intro q₀ hhead hq_le hchain hex
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst q
    by_cases hge : d_nat ≤ supDist 0 q₀
    · have heq : supDist 0 q₀ = d_nat := le_antisymm hq_le hge
      refine ⟨q₀, ?_, ?_, heq, ?_, ?_⟩
      · simp [takeUntilDist, hge]
      · simp [takeUntilDist, hge]
      · simp [takeUntilDist, hge, isCellChain]
      · intro w hw
        simp only [takeUntilDist, if_pos hge, List.mem_singleton] at hw
        subst hw
        exact ⟨hq_le, List.mem_cons_self⟩
    · obtain ⟨w₀, hw₀_mem, hw₀_ge⟩ := hex
      rcases List.mem_cons.mp hw₀_mem with rfl | hw₀_qs
      · exact absurd hw₀_ge hge
      · rcases qs with _ | ⟨q₂, qs'⟩
        · simp at hw₀_qs
        · rw [isCellChain_cons] at hchain
          have hq₂_le : supDist 0 q₂ ≤ d_nat := by
            have htri := supDist_triangle 0 q₀ q₂
            have h1 := hchain.1
            omega
          obtain ⟨q_end, hh, hl, hend, hch, hmem⟩ :=
            ih q₂ rfl hq₂_le hchain.2 ⟨w₀, hw₀_qs, hw₀_ge⟩
          have hne : takeUntilDist d_nat (q₂ :: qs') ≠ [] := by
            intro hnil; rw [hnil] at hh; simp at hh
          have htd_def : takeUntilDist d_nat (q₀ :: q₂ :: qs') =
              q₀ :: takeUntilDist d_nat (q₂ :: qs') := by
            unfold takeUntilDist; exact if_neg hge
          refine ⟨q_end, ?_, ?_, hend, ?_, ?_⟩
          · rw [htd_def]; rfl
          · rw [htd_def, List.getLast?_cons_of_ne_nil hne]; exact hl
          · rw [htd_def]
            rcases htd : takeUntilDist d_nat (q₂ :: qs') with _ | ⟨c, cs⟩
            · exact absurd htd hne
            · rw [htd] at hh hch
              simp only [List.head?_cons, Option.some.injEq] at hh
              subst c
              exact ⟨hchain.1, hch⟩
          · intro w hw
            rw [htd_def, List.mem_cons] at hw
            rcases hw with rfl | hw_tl
            · exact ⟨hq_le, List.mem_cons_self⟩
            · obtain ⟨h1, h2⟩ := hmem w hw_tl
              exact ⟨h1, List.mem_cons_of_mem q₀ h2⟩

/-- Extract a cell path `γ` from `0` to cell-distance `d_nat = supNorm x / r` inside `D`. -/
private lemma exists_cellPath_of_connected {r : ℕ} (hr : 1 ≤ r) (x : Site) (D : Finset Site)
    (h0D : (0 : Site) ∈ D)
    (hconn : Relation.ReflTransGen (fun a b : Site => a ∈ D ∧ b ∈ D ∧ Adjacent a b) 0 x) :
    let d_nat : ℕ := supNorm x / r
    ∃ (γ : List Site) (q_end : Site),
      γ.head? = some 0 ∧
      γ.getLast? = some q_end ∧
      supDist 0 q_end = d_nat ∧
      isCellChain (fun q₁ q₂ => supDist q₁ q₂ ≤ 1) γ ∧
      ∀ q ∈ γ, supDist 0 q ≤ d_nat ∧ (D ∩ cellSet r q).Nonempty := by
  have hsite_list : ∀ z : Site,
      Relation.ReflTransGen (fun a b : Site => a ∈ D ∧ b ∈ D ∧ Adjacent a b) 0 z →
      z ∈ D →
      ∃ L : List Site,
        L.head? = some 0 ∧ L.getLast? = some z ∧ isCellChain Adjacent L ∧ ∀ w ∈ L, w ∈ D := by
    intro z hz
    induction hz with
    | refl =>
      intro _; exact ⟨[0], rfl, rfl, isCellChain_singleton _ 0, fun w hw => by
        rw [List.mem_singleton.mp hw]; exact h0D⟩
    | @tail b c _ hbc ih =>
      intro hcD
      obtain ⟨L, hh, hl, hch, hmem⟩ := ih hbc.1
      have hL_ne : L ≠ [] := fun hnil => by rw [hnil] at hh; simp at hh
      refine ⟨L ++ [c], ?_, ?_, ?_, ?_⟩
      · rwa [List.head?_append_of_ne_nil _ hL_ne]
      · simp
      · refine (isCellChain_append Adjacent L [c]).mpr ⟨hch, isCellChain_singleton _ c, ?_⟩
        intro u hu v hv
        rw [hl, Option.some.injEq] at hu
        simp only [List.head?_singleton, Option.some.injEq] at hv
        rw [← hu, ← hv]; exact hbc.2.2
      · intro w hw
        rcases List.mem_append.mp hw with hwL | hwc
        · exact hmem w hwL
        · rw [List.mem_singleton.mp hwc]; exact hcD
  have hxD : x ∈ D := by
    cases hconn with
    | refl => exact h0D
    | tail _ hbc => exact hbc.2.1
  obtain ⟨L, hh, hl, hch, hmem⟩ := hsite_list x hconn hxD
  let C : List Site := L.map (cellOf r)
  have hL_ne : L ≠ [] := fun hnil => by rw [hnil] at hh; simp at hh
  have hC_head : C.head? = some 0 := by
    dsimp [C]; rw [List.head?_map, hh, Option.map_some, cellOf_zero]
  have hC_chain : isCellChain (fun q₁ q₂ => supDist q₁ q₂ ≤ 1) C :=
    isCellChain_map (cellOf r) L
      (isCellChain_imp (fun _ _ h => supDist_cellOf_le_one_of_adjacent hr h) L hch)
  have hC_reach : ∃ w ∈ C, supNorm x / r ≤ supDist 0 w := by
    have hx_mem : x ∈ L := List.mem_of_getLast? hl
    exact ⟨cellOf r x, List.mem_map_of_mem hx_mem, div_le_supDist_zero_cellOf hr x⟩
  have h0_le : supDist (0 : Site) 0 ≤ supNorm x / r := by
    have h00 : supDist (0 : Site) 0 = 0 := by simp [supDist, supNorm]
    rw [h00]; exact Nat.zero_le _
  obtain ⟨q_end, hh', hl', hend, hch', hsub⟩ :=
    takeUntilDist_spec (supNorm x / r) C 0 hC_head h0_le hC_chain hC_reach
  refine ⟨takeUntilDist (supNorm x / r) C, q_end, hh', hl', hend, hch', fun q hq => ?_⟩
  obtain ⟨hq_dist, hq_C⟩ := hsub q hq
  obtain ⟨z, hzL, rfl⟩ := List.mem_map.mp hq_C
  exact ⟨hq_dist, ⟨z, Finset.mem_inter.mpr ⟨hmem z hzL, mem_cellSet_cellOf hr z⟩⟩⟩

/-- Shift cell coordinates by `d_nat + 1` so cells with `supDist 0 q ≤ d_nat` lie inside
`DyadicFlowSparse.DyadicCube (d_nat + 2) 0`. -/
private def shiftCell (d_nat : ℕ) (q : Site) : Site :=
  fun i => q i + ((d_nat : ℤ) + 1)

private def unshiftCell (d_nat : ℕ) (q : Site) : Site :=
  fun i => q i - ((d_nat : ℤ) + 1)

private lemma unshift_shiftCell (d_nat : ℕ) (q : Site) :
    unshiftCell d_nat (shiftCell d_nat q) = q := by
  funext i; dsimp [shiftCell, unshiftCell]; ring

private lemma shift_unshiftCell (d_nat : ℕ) (q : Site) :
    shiftCell d_nat (unshiftCell d_nat q) = q := by
  funext i; dsimp [shiftCell, unshiftCell]; ring

private lemma shiftCell_inj (d_nat : ℕ) : Function.Injective (shiftCell d_nat) :=
  Function.LeftInverse.injective (unshift_shiftCell d_nat)

private lemma unshiftCell_inj (d_nat : ℕ) : Function.Injective (unshiftCell d_nat) :=
  Function.LeftInverse.injective (shift_unshiftCell d_nat)

private lemma shiftCell_mem_dyadicCube_top {d_nat : ℕ} {q : Site}
    (hq : supDist 0 q ≤ d_nat) :
    shiftCell d_nat q ∈ DyadicFlowSparse.DyadicCube (d_nat + 2) 0 := by
  have h2pow : ∀ n : ℕ, 2 * n + 2 ≤ 2 ^ (n + 2) := by
    intro n
    induction n with
    | zero => norm_num
    | succ m ih =>
      have h2 : 2 ≤ 2 ^ (m + 2) := by
        rw [Nat.pow_succ]
        have := Nat.one_le_two_pow (n := m + 1)
        omega
      calc 2 * (m + 1) + 2 = (2 * m + 2) + 2 := by ring
        _ ≤ 2 ^ (m + 2) + 2 ^ (m + 2) := by omega
        _ = 2 ^ (m + 1 + 2) := by rw [Nat.pow_succ]; ring
  intro i
  have hi := natAbs_le_supNorm' (0 - q) i
  rw [Pi.sub_apply, Pi.zero_apply, zero_sub, Int.natAbs_neg] at hi
  have hqi : (q i).natAbs ≤ d_nat := hi.trans hq
  have hpZ : (2 * (d_nat : ℤ) + 2) ≤ (2 : ℤ) ^ (d_nat + 2) := by exact_mod_cast h2pow d_nat
  change (0 : ℤ) * (2 : ℤ) ^ (d_nat + 2) ≤ q i + ((d_nat : ℤ) + 1) ∧
    q i + ((d_nat : ℤ) + 1) < (0 + 1 : ℤ) * (2 : ℤ) ^ (d_nat + 2)
  simp only [zero_mul, zero_add, one_mul]
  omega

/-- Dyadic cube nesting / disjointness dichotomy. -/
private lemma dyadicCube_nested {k K : ℕ} (h : k ≤ K) {b c x y : Site}
    (hxb : x ∈ DyadicFlowSparse.DyadicCube k b)
    (hxc : x ∈ DyadicFlowSparse.DyadicCube K c)
    (hyb : y ∈ DyadicFlowSparse.DyadicCube k b) :
    y ∈ DyadicFlowSparse.DyadicCube K c := by
  have mem_iff : ∀ (m : ℕ) (a z : Site),
      z ∈ DyadicFlowSparse.DyadicCube m a ↔ ∀ i, z i / (2 : ℤ) ^ m = a i := by
    intro m a z
    have hp : (0 : ℤ) < 2 ^ m := Int.pow_pos (by decide)
    unfold DyadicFlowSparse.DyadicCube
    rw [Set.mem_setOf_eq]
    refine forall_congr' fun i => ?_
    rw [← Int.le_ediv_iff_mul_le hp, ← Int.ediv_lt_iff_lt_mul hp]
    omega
  rw [mem_iff] at *
  intro i
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have hp : (0 : ℤ) ≤ 2 ^ k := (Int.pow_pos (by decide)).le
  have key : ∀ z : ℤ, z / (2 : ℤ) ^ (k + d) = z / 2 ^ k / 2 ^ d := fun z => by
    rw [Int.ediv_ediv_of_nonneg hp, ← Int.pow_add]
  rw [key, hyb i, ← hxb i, ← key, hxc i]

private def dyadicAnchor (k : ℕ) (b : Site) : Site :=
  fun i => b i * (2 : ℤ) ^ k

private lemma dyadicAnchor_mem (k : ℕ) (b : Site) :
    dyadicAnchor k b ∈ DyadicFlowSparse.DyadicCube k b := by
  intro i
  dsimp [dyadicAnchor]
  have hp : (0 : ℤ) < (2 : ℤ) ^ k := Int.pow_pos (by decide)
  have hexp : (b i + 1) * (2 : ℤ) ^ k = b i * (2 : ℤ) ^ k + (2 : ℤ) ^ k := by ring
  omega

/-- Prune any dyadic cover into a pairwise-disjoint dyadic cover without increasing `coverContent`. -/
private lemma exists_disjoint_dyadic_cover (cover : List (ℕ × Site)) :
    ∃ dcover : List (ℕ × Site),
      dcover.Pairwise (fun q₁ q₂ =>
        Disjoint (DyadicFlowSparse.DyadicCube q₁.1 q₁.2)
                 (DyadicFlowSparse.DyadicCube q₂.1 q₂.2)) ∧
      (∀ x : Site, (∃ q ∈ cover, x ∈ DyadicFlowSparse.DyadicCube q.1 q.2) →
        ∃ q ∈ dcover, x ∈ DyadicFlowSparse.DyadicCube q.1 q.2) ∧
      DyadicFlowSparse.coverContent dcover ≤ DyadicFlowSparse.coverContent cover := by
  induction cover with
  | nil =>
    refine ⟨[], List.Pairwise.nil, fun _ ⟨_, h, _⟩ => by simp at h, le_rfl⟩
  | cons q rest ih =>
    obtain ⟨dc, hpw, hcov, hcont⟩ := ih
    by_cases hsub : ∃ q' ∈ dc, q.1 ≤ q'.1 ∧
        dyadicAnchor q.1 q.2 ∈ DyadicFlowSparse.DyadicCube q'.1 q'.2
    · refine ⟨dc, hpw, fun x ⟨q₀, hq₀, hx⟩ => ?_, ?_⟩
      · rcases List.mem_cons.mp hq₀ with hq_eq | hmem
        · rw [hq_eq] at hx
          obtain ⟨q', hq'_mem, hle, hanch⟩ := hsub
          exact ⟨q', hq'_mem, dyadicCube_nested hle (dyadicAnchor_mem q.1 q.2) hanch hx⟩
        · exact hcov x ⟨q₀, hmem, hx⟩
      · simp only [DyadicFlowSparse.coverContent, List.map_cons, List.sum_cons]
        exact hcont.trans (Nat.le_add_left _ _)
    · let keep (q' : ℕ × Site) : Bool :=
        !(decide (q'.1 ≤ q.1) && decide (dyadicAnchor q'.1 q'.2 ∈ DyadicFlowSparse.DyadicCube q.1 q.2))
      let dc' := q :: dc.filter keep
      have hdisj_head : ∀ q' ∈ dc.filter keep,
          Disjoint (DyadicFlowSparse.DyadicCube q.1 q.2)
                   (DyadicFlowSparse.DyadicCube q'.1 q'.2) := by
        intro q' hq'
        obtain ⟨hq'_dc, hkeep⟩ := List.mem_filter.mp hq'
        rw [Set.disjoint_left]
        intro x hxq hxq'
        rcases le_total q.1 q'.1 with hle | hle
        · exact hsub ⟨q', hq'_dc, hle, dyadicCube_nested hle hxq hxq' (dyadicAnchor_mem q.1 q.2)⟩
        · have hanch' : dyadicAnchor q'.1 q'.2 ∈ DyadicFlowSparse.DyadicCube q.1 q.2 :=
            dyadicCube_nested hle hxq' hxq (dyadicAnchor_mem q'.1 q'.2)
          have hk_false : keep q' = false := by
            dsimp [keep]; simp [hle, hanch']
          rw [hk_false] at hkeep; simp at hkeep
      have hcont_filt : DyadicFlowSparse.coverContent (dc.filter keep) ≤
          DyadicFlowSparse.coverContent dc := by
        unfold DyadicFlowSparse.coverContent
        clear hpw hcov hcont hsub hdisj_head dc'
        induction dc with
        | nil => simp
        | cons a as iha =>
          simp only [List.filter_cons, List.map_cons, List.sum_cons]
          by_cases hk : keep a = true
          · simp only [hk, ite_true, List.map_cons, List.sum_cons]
            exact Nat.add_le_add_left iha _
          · simp only [hk, Bool.false_eq_true, ite_false]
            exact iha.trans (Nat.le_add_left _ _)
      refine ⟨dc', List.pairwise_cons.mpr ⟨hdisj_head, hpw.filter _⟩,
        fun x ⟨q₀, hq₀, hx⟩ => ?_, ?_⟩
      · rcases List.mem_cons.mp hq₀ with hq_eq | hmem
        · rw [hq_eq] at hx
          exact ⟨q, List.mem_cons_self, hx⟩
        · obtain ⟨q', hq'_dc, hxq'⟩ := hcov x ⟨q₀, hmem, hx⟩
          by_cases hk : keep q' = true
          · exact ⟨q', List.mem_cons_of_mem q (List.mem_filter.mpr ⟨hq'_dc, hk⟩), hxq'⟩
          · have hk_sub : q'.1 ≤ q.1 ∧
                dyadicAnchor q'.1 q'.2 ∈ DyadicFlowSparse.DyadicCube q.1 q.2 := by
              by_contra hnot
              apply hk
              dsimp [keep]
              by_cases h1 : q'.1 ≤ q.1
              · have h2 : dyadicAnchor q'.1 q'.2 ∉ DyadicFlowSparse.DyadicCube q.1 q.2 :=
                  fun h2 => hnot ⟨h1, h2⟩
                simp [h1, h2]
              · simp [h1]
            exact ⟨q, List.mem_cons_self,
              dyadicCube_nested hk_sub.1 (dyadicAnchor_mem q'.1 q'.2) hk_sub.2 hxq'⟩
      · simp only [dc', DyadicFlowSparse.coverContent, List.map_cons, List.sum_cons]
        exact Nat.add_le_add_left (hcont_filt.trans hcont) _

/-- Closed-form 1D coordinate step from `a` toward `b` at time `t`. -/
private def stepCoord (a b : ℤ) (t : ℕ) : ℤ :=
  if a ≤ b then min b (a + (t : ℤ)) else max b (a - (t : ℤ))

/-- Chebyshev (`supDist ≤ 1`) geodesic from `u` to `v` of length `supDist u v + 1`. -/
private def chebyshevGeod (u v : Site) : List Site :=
  (List.range (supDist u v + 1)).map fun t => fun i => stepCoord (u i) (v i) t

private lemma chebyshevGeod_spec (u v : Site) :
    (chebyshevGeod u v).head? = some u ∧
    (chebyshevGeod u v).getLast? = some v ∧
    (chebyshevGeod u v).length = supDist u v + 1 ∧
    isCellChain (fun q₁ q₂ => supDist q₁ q₂ ≤ 1) (chebyshevGeod u v) ∧
    (∀ w ∈ chebyshevGeod u v, ∀ i : Fin 3,
      min (u i) (v i) ≤ w i ∧ w i ≤ max (u i) (v i)) := by
  set m : ℕ := supDist u v
  have h0 : (fun i => stepCoord (u i) (v i) 0) = u := by
    funext i; dsimp [stepCoord]
    by_cases h : u i ≤ v i
    · rw [if_pos h, add_zero, min_eq_right h]
    · rw [if_neg h, sub_zero, max_eq_right (le_of_not_ge h)]
  have hm : (fun i => stepCoord (u i) (v i) m) = v := by
    funext i; dsimp [stepCoord]
    have hi := natAbs_le_supNorm' (u - v) i
    rw [Pi.sub_apply] at hi
    have hdiff : (u i - v i).natAbs ≤ m := hi
    by_cases h : u i ≤ v i
    · rw [if_pos h]; exact min_eq_left (by omega)
    · rw [if_neg h]; exact max_eq_left (by omega)
  have hstep : ∀ t : ℕ,
      supDist (fun i => stepCoord (u i) (v i) t) (fun i => stepCoord (u i) (v i) (t + 1)) ≤ 1 := by
    intro t
    unfold supDist
    rw [supNorm_le_iff']
    intro i
    rw [Pi.sub_apply]
    dsimp [stepCoord]
    by_cases h : u i ≤ v i
    · rw [if_pos h, if_pos h]; omega
    · rw [if_neg h, if_neg h]; omega
  have hhead : (chebyshevGeod u v).head? = some u := by
    unfold chebyshevGeod
    rw [List.range_succ_eq_map, List.map_cons, List.head?_cons, h0]
  have hlast : (chebyshevGeod u v).getLast? = some v := by
    unfold chebyshevGeod
    rw [List.range_succ, List.map_append, List.map_singleton, List.getLast?_append_of_ne_nil _ (by simp)]
    simp [m, hm]
  have hlen : (chebyshevGeod u v).length = m + 1 := by
    unfold chebyshevGeod; simp [m]
  have hchain : isCellChain (fun q₁ q₂ => supDist q₁ q₂ ≤ 1) (chebyshevGeod u v) := by
    unfold chebyshevGeod
    have hrange_ch : ∀ k : ℕ, isCellChain (fun q₁ q₂ => supDist q₁ q₂ ≤ 1)
        ((List.range (k + 1)).map (fun t => fun i => stepCoord (u i) (v i) t)) := by
      intro k
      induction k with
      | zero => simp [isCellChain]
      | succ n ihn =>
        rw [List.range_succ (n := n + 1), List.map_append, List.map_singleton]
        refine (isCellChain_append _ _ _).mpr ⟨ihn, isCellChain_singleton _ _, fun x hx y hy => ?_⟩
        have hlast_n : ((List.range (n + 1)).map
            (fun t => fun i => stepCoord (u i) (v i) t)).getLast? =
            some (fun i => stepCoord (u i) (v i) n) := by
          rw [List.range_succ, List.map_append, List.map_singleton]
          simp
        rw [hlast_n, Option.some.injEq] at hx
        simp only [List.head?_singleton, Option.some.injEq] at hy
        rw [← hx, ← hy]
        exact hstep n
    exact hrange_ch m
  refine ⟨hhead, hlast, hlen, hchain, fun w hw i => ?_⟩
  unfold chebyshevGeod at hw
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hw
  dsimp [stepCoord]
  by_cases h : u i ≤ v i
  · rw [if_pos h, min_eq_left h, max_eq_right h]; omega
  · have h' : v i ≤ u i := le_of_not_ge h
    rw [if_neg h, min_eq_right h', max_eq_left h']; omega

/-- First-occurrence split of a list at a boolean predicate `p`. -/
private def splitFirst {α : Type*} (p : α → Bool) : List α → Option (List α × α × List α)
  | [] => none
  | x :: xs =>
    if p x then some ([], x, xs)
    else match splitFirst p xs with
      | none => none
      | some (A, u, rest) => some (x :: A, u, rest)

private lemma splitFirst_none {α : Type*} (p : α → Bool) :
    ∀ L : List α, splitFirst p L = none ↔ ∀ x ∈ L, p x = false := by
  intro L
  induction L with
  | nil => simp [splitFirst]
  | cons x xs ih =>
    simp only [splitFirst, List.mem_cons]
    by_cases hx : p x = true
    · simp [hx]
    · have hxf : p x = false := Bool.eq_false_iff.mpr hx
      simp only [hxf, Bool.false_eq_true, ite_false]
      cases hs : splitFirst p xs with
      | none =>
        have hxs := ih.mp hs
        simp only [true_iff]
        rintro y (rfl | hy); exact hxf; exact hxs y hy
      | some val =>
        simp only [reduceCtorEq, false_iff]
        intro hall
        have hxs : splitFirst p xs = none := ih.mpr (fun y hy => hall y (Or.inr hy))
        rw [hxs] at hs; simp at hs

private lemma splitFirst_some {α : Type*} (p : α → Bool) :
    ∀ (L A rest : List α) (u : α),
      splitFirst p L = some (A, u, rest) →
      L = A ++ (u :: rest) ∧ p u = true ∧ ∀ x ∈ A, p x = false := by
  intro L
  induction L with
  | nil => intro _ _ _ h; simp [splitFirst] at h
  | cons x xs ih =>
    intro A rest u h
    simp only [splitFirst] at h
    by_cases hx : p x = true
    · simp only [hx, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, hx, fun _ hmem => by simp at hmem⟩
    · have hxf : p x = false := Bool.eq_false_iff.mpr hx
      simp only [hxf, Bool.false_eq_true, ite_false] at h
      cases hs : splitFirst p xs with
      | none => rw [hs] at h; simp at h
      | some val =>
        rcases val with ⟨A', u', rest'⟩
        rw [hs] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hA_eq, hu_eq, hrest_eq⟩ := h
        obtain ⟨heq, hpu, hall⟩ := ih A' rest' u' hs
        subst hA_eq; subst hu_eq; subst hrest_eq
        refine ⟨by simp [heq], hpu, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hxf
        · exact hall y hy'

/-- Excursion shortcutting for one shifted dyadic cube `(k, b)`: replaces `[first visit .. last visit]`
by `chebyshevGeod` inside the cube, bounding visits to `(k, b)` by `2^k` without adding visits
to any disjoint set. -/
private lemma shortcut_one_shifted_cube (d_nat k : ℕ) (b a q_end : Site) (L : List Site)
    (hhead : L.head? = some a) (hlast : L.getLast? = some q_end)
    (hchain : isCellChain (fun q₁ q₂ => supDist q₁ q₂ ≤ 1) L) :
    let inQ : Site → Bool := fun w => decide (shiftCell d_nat w ∈ DyadicFlowSparse.DyadicCube k b)
    ∃ L' : List Site,
      L'.head? = some a ∧
      L'.getLast? = some q_end ∧
      isCellChain (fun q₁ q₂ => supDist q₁ q₂ ≤ 1) L' ∧
      (L'.filter inQ).length ≤ 2 ^ k ∧
      (∀ P' : Site → Bool, (∀ w, inQ w = true → P' w = false) →
        (L'.filter P').length ≤ (L.filter P').length) ∧
      (∀ w ∈ L', inQ w = true ∨ w ∈ L) := by
  intro inQ
  cases hs1 : splitFirst inQ L with
  | none =>
    have hall := (splitFirst_none inQ L).mp hs1
    have hfilt0 : L.filter inQ = [] := List.filter_eq_nil_iff.mpr (fun w hw => by simp [hall w hw])
    refine ⟨L, hhead, hlast, hchain, by rw [hfilt0]; exact Nat.zero_le _,
      fun _ _ => le_rfl, fun w hw => Or.inr hw⟩
  | some val1 =>
    rcases val1 with ⟨A, u, rest⟩
    obtain ⟨hL_eq, hu_in, hA_out⟩ := splitFirst_some inQ L A rest u hs1
    cases hs2 : splitFirst inQ (u :: rest).reverse with
    | none =>
      have hall := (splitFirst_none inQ (u :: rest).reverse).mp hs2
      have : inQ u = false := hall u (List.mem_reverse.mpr List.mem_cons_self)
      rw [hu_in] at this; simp at this
    | some val2 =>
      rcases val2 with ⟨B_rev, v, mid_rev⟩
      obtain ⟨hrev_eq, hv_in, hB_rev_out⟩ :=
        splitFirst_some inQ (u :: rest).reverse B_rev mid_rev v hs2
      let B := B_rev.reverse
      have hB_out : ∀ w ∈ B, inQ w = false :=
        fun w hw => hB_rev_out w (List.mem_reverse.mp hw)
      have hur_eq : u :: rest = mid_rev.reverse ++ (v :: B) := by
        have h1 := congrArg List.reverse hrev_eq
        simp only [List.reverse_reverse, List.reverse_append, List.reverse_cons,
          List.append_assoc, List.singleton_append] at h1
        exact h1
      have hL_eq2 : L = A ++ (mid_rev.reverse ++ [v]) ++ B := by
        rw [hL_eq, hur_eq]; simp [List.append_assoc]
      obtain ⟨hG_head, hG_last, hG_len, hG_ch, hG_box⟩ := chebyshevGeod_spec u v
      have hG_ne : chebyshevGeod u v ≠ [] := fun hnil => by rw [hnil] at hG_head; simp at hG_head
      have hG_in : ∀ w ∈ chebyshevGeod u v, inQ w = true := by
        intro w hw
        dsimp [inQ]; rw [decide_eq_true_iff]
        intro i
        have hu_i := (decide_eq_true_iff.mp hu_in) i
        have hv_i := (decide_eq_true_iff.mp hv_in) i
        have hw_i := hG_box w hw i
        dsimp [shiftCell] at hu_i hv_i ⊢
        rcases le_total (u i) (v i) with huv | hvu
        · rw [min_eq_left huv, max_eq_right huv] at hw_i; omega
        · rw [min_eq_right hvu, max_eq_left hvu] at hw_i; omega
      have hdist_uv : supDist u v + 1 ≤ 2 ^ k := by
        have hu_c := decide_eq_true_iff.mp hu_in
        have hv_c := decide_eq_true_iff.mp hv_in
        have hle : supDist u v ≤ 2 ^ k - 1 := by
          unfold supDist; rw [supNorm_le_iff']
          intro i
          have hui := hu_c i; have hvi := hv_c i
          dsimp [shiftCell] at hui hvi
          have hexp : (b i + 1) * (2 : ℤ) ^ k = b i * (2 : ℤ) ^ k + (2 : ℤ) ^ k := by ring
          have hcast : ((2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ k := Nat.cast_pow 2 k
          have hp : (1 : ℕ) ≤ 2 ^ k := Nat.one_le_two_pow
          rw [Pi.sub_apply]
          omega
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega
      let L' := A ++ chebyshevGeod u v ++ B
      refine ⟨L', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp [L']
        rcases A with _ | ⟨x₀, A'⟩
        · simp only [List.nil_append] at hL_eq ⊢
          rw [hL_eq, List.head?_cons, Option.some.injEq] at hhead
          subst u
          rwa [List.head?_append_of_ne_nil _ hG_ne]
        · rw [hL_eq] at hhead
          simp only [List.cons_append, List.head?_cons] at hhead ⊢
          exact hhead
      · dsimp [L']
        by_cases hB_nil : B = []
        · rw [hB_nil, List.append_nil] at hL_eq2 ⊢
          have hAmv_last : (A ++ (mid_rev.reverse ++ [v])).getLast? = some v := by
            rw [List.getLast?_append_of_ne_nil _ (by simp),
              List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton]
          rw [hL_eq2, hAmv_last, Option.some.injEq] at hlast
          subst v
          rw [List.getLast?_append_of_ne_nil _ hG_ne]
          exact hG_last
        · rw [hL_eq2, List.getLast?_append_of_ne_nil _ hB_nil] at hlast
          rw [List.getLast?_append_of_ne_nil _ hB_nil]
          exact hlast
      · dsimp [L']
        have hch1 := hchain; rw [hL_eq] at hch1
        obtain ⟨hA_ch, _, hAu⟩ := (isCellChain_append _ _ _).mp hch1
        have hch2 := hchain; rw [hL_eq2] at hch2
        obtain ⟨_, hB_ch, hvB⟩ := (isCellChain_append _ _ _).mp hch2
        have hAG_ch : isCellChain (fun q₁ q₂ => supDist q₁ q₂ ≤ 1) (A ++ chebyshevGeod u v) := by
          refine (isCellChain_append _ _ _).mpr ⟨hA_ch, hG_ch, fun x hx y hy => ?_⟩
          rw [hG_head, Option.some.injEq] at hy
          subst y
          exact hAu x hx u rfl
        refine (isCellChain_append _ _ _).mpr ⟨hAG_ch, hB_ch, fun x hx y hy => ?_⟩
        have hAG_last : (A ++ chebyshevGeod u v).getLast? = some v := by
          rw [List.getLast?_append_of_ne_nil _ hG_ne]; exact hG_last
        rw [hAG_last, Option.some.injEq] at hx
        subst x
        have hAmv_last : (A ++ (mid_rev.reverse ++ [v])).getLast? = some v := by
          rw [List.getLast?_append_of_ne_nil _ (by simp),
            List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton]
        exact hvB v hAmv_last y hy
      · dsimp [L']
        rw [List.filter_append, List.filter_append]
        have hAf : A.filter inQ = [] :=
          List.filter_eq_nil_iff.mpr (fun w hw => by simp [hA_out w hw])
        have hBf : B.filter inQ = [] :=
          List.filter_eq_nil_iff.mpr (fun w hw => by simp [hB_out w hw])
        rw [hAf, hBf, List.nil_append, List.append_nil]
        exact (List.length_filter_le _ _).trans (hG_len.trans_le hdist_uv)
      · intro P' hdisj
        dsimp [L']
        rw [List.filter_append, List.filter_append]
        have hGf : (chebyshevGeod u v).filter P' = [] :=
          List.filter_eq_nil_iff.mpr (fun w hw => by simp [hdisj w (hG_in w hw)])
        rw [hGf, List.append_nil, List.length_append]
        have hLf : L.filter P' =
            A.filter P' ++ (mid_rev.reverse ++ [v]).filter P' ++ B.filter P' := by
          conv_lhs => rw [hL_eq2]
          rw [List.filter_append, List.filter_append]
        rw [hLf, List.length_append, List.length_append]
        omega
      · intro w hw
        dsimp [L'] at hw
        rcases List.mem_append.mp hw with hAG | hBw
        · rcases List.mem_append.mp hAG with hAw | hGw
          · right; rw [hL_eq]; exact List.mem_append_left _ hAw
          · left; exact hG_in w hGw
        · right; rw [hL_eq2]; exact List.mem_append_right _ hBw

/-- Simultaneous excursion shortcutting across a pairwise-disjoint list of shifted dyadic cubes. -/
private lemma shortcut_disjoint_cubes (d_nat : ℕ) (a q_end : Site) :
    ∀ (dc : List (ℕ × Site)) (L : List Site),
      dc.Pairwise (fun q₁ q₂ =>
        Disjoint (DyadicFlowSparse.DyadicCube q₁.1 q₁.2)
                 (DyadicFlowSparse.DyadicCube q₂.1 q₂.2)) →
      L.head? = some a →
      L.getLast? = some q_end →
      isCellChain (fun q₁ q₂ => supDist q₁ q₂ ≤ 1) L →
      ∃ L' : List Site,
        L'.head? = some a ∧
        L'.getLast? = some q_end ∧
        isCellChain (fun q₁ q₂ => supDist q₁ q₂ ≤ 1) L' ∧
        (∀ q ∈ dc,
          (L'.filter (fun w =>
            decide (shiftCell d_nat w ∈ DyadicFlowSparse.DyadicCube q.1 q.2))).length ≤ 2 ^ q.1) ∧
        (∀ w ∈ L',
          (∃ q ∈ dc, shiftCell d_nat w ∈ DyadicFlowSparse.DyadicCube q.1 q.2) ∨ w ∈ L) := by
  intro dc
  induction dc with
  | nil =>
    intro L _ hh hl hch
    refine ⟨L, hh, hl, hch, fun _ h => by simp at h, fun _ hw => Or.inr hw⟩
  | cons q₀ rest ih =>
    intro L hpw hh hl hch
    obtain ⟨hdisj₀, hpw_rest⟩ := List.pairwise_cons.mp hpw
    obtain ⟨L₁, hh₁, hl₁, hch₁, hcnt₁, hmem₁⟩ := ih L hpw_rest hh hl hch
    obtain ⟨L₂, hh₂, hl₂, hch₂, hcnt₀, hmono, hmem₂⟩ :=
      shortcut_one_shifted_cube d_nat q₀.1 q₀.2 a q_end L₁ hh₁ hl₁ hch₁
    refine ⟨L₂, hh₂, hl₂, hch₂, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq_rest
      · exact hcnt₀
      · refine (hmono _ fun w hw => ?_).trans (hcnt₁ q hq_rest)
        rw [decide_eq_false_iff_not]
        exact Set.disjoint_left.mp (hdisj₀ q hq_rest) (decide_eq_true_iff.mp hw)
    · intro w hw
      rcases hmem₂ w hw with hw0 | hw1
      · exact Or.inl ⟨q₀, List.mem_cons_self, decide_eq_true_iff.mp hw0⟩
      · rcases hmem₁ w hw1 with ⟨q, hq, hcube⟩ | hwL
        · exact Or.inl ⟨q, List.mem_cons_of_mem q₀ hq, hcube⟩
        · exact Or.inr hwL

/-- Loop-erasure existence lemma by strong induction on path length. -/
private lemma exists_nodup_subpath :
    ∀ (n : ℕ) (L : List Site) (a b : Site),
      L.length = n →
      L.head? = some a →
      L.getLast? = some b →
      isCellChain (fun q₁ q₂ => supDist q₁ q₂ ≤ 1) L →
      ∃ γ' : List Site,
        γ'.Nodup ∧
        γ'.head? = some a ∧
        γ'.getLast? = some b ∧
        isCellChain (fun q₁ q₂ => supDist q₁ q₂ ≤ 1) γ' ∧
        ∀ q ∈ γ', q ∈ L := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L a b hlen hhead hlast hchain
    rcases L with _ | ⟨x, xs⟩
    · simp at hhead
    · simp only [List.head?_cons, Option.some.injEq] at hhead
      subst x
      by_cases ha : a ∈ xs
      · obtain ⟨mid, ys, hxs⟩ := List.append_of_mem ha
        let L_short := a :: ys
        have hlt : L_short.length < n := by
          rw [← hlen, hxs]; simp [L_short]
        have hlast_s : L_short.getLast? = some b := by
          rw [hxs] at hlast
          have h1 : (a :: (mid ++ a :: ys)) = (a :: mid) ++ L_short := by simp [L_short]
          rw [h1, List.getLast?_append_of_ne_nil _ (by simp [L_short])] at hlast
          exact hlast
        have hch_s : isCellChain (fun q₁ q₂ => supDist q₁ q₂ ≤ 1) L_short := by
          rw [hxs] at hchain
          have h1 : (a :: (mid ++ a :: ys)) = (a :: mid) ++ L_short := by simp [L_short]
          rw [h1] at hchain
          exact ((isCellChain_append _ _ _).mp hchain).2.1
        obtain ⟨γ', hnd, hh, hl, hch, hsub⟩ := ih L_short.length hlt L_short a b rfl rfl hlast_s hch_s
        refine ⟨γ', hnd, hh, hl, hch, fun q hq => ?_⟩
        rw [hxs]
        rcases List.mem_cons.mp (hsub q hq) with rfl | hys
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (List.mem_append_right _ (List.mem_cons_of_mem a hys))
      · rcases xs with _ | ⟨c, xs'⟩
        · simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          subst b
          exact ⟨[a], List.nodup_singleton a, rfl, rfl, isCellChain_singleton _ a, fun _ h => h⟩
        · rw [isCellChain_cons] at hchain
          have hlt : (c :: xs').length < n := by rw [← hlen]; simp
          have hlast_tl : (c :: xs').getLast? = some b := by
            rw [List.getLast?_cons_of_ne_nil (by simp)] at hlast
            exact hlast
          obtain ⟨γ₁, hnd₁, hh₁, hl₁, hch₁, hsub₁⟩ :=
            ih (c :: xs').length hlt (c :: xs') c b rfl rfl hlast_tl hchain.2
          have hne₁ : γ₁ ≠ [] := fun hnil => by rw [hnil] at hh₁; simp at hh₁
          have ha_not : a ∉ γ₁ := fun hmem => ha (hsub₁ a hmem)
          refine ⟨a :: γ₁, List.nodup_cons.mpr ⟨ha_not, hnd₁⟩, rfl, ?_, ?_, ?_⟩
          · rwa [List.getLast?_cons_of_ne_nil hne₁]
          · rcases hγ : γ₁ with _ | ⟨d, ds⟩
            · exact absurd hγ hne₁
            · rw [hγ] at hh₁ hch₁
              simp only [List.head?_cons, Option.some.injEq] at hh₁
              subst d
              exact (isCellChain_cons _ _ _ _).mpr ⟨hchain.1, hch₁⟩
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq₁
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem a (hsub₁ q hq₁)

/-- Path length lower bound: a `supDist ≤ 1` path from `a` to `b` has length `≥ supDist a b + 1`. -/
private lemma supDist_le_length_sub_one :
    ∀ (L : List Site) (a b : Site),
      L.head? = some a →
      L.getLast? = some b →
      isCellChain (fun q₁ q₂ => supDist q₁ q₂ ≤ 1) L →
      supDist a b + 1 ≤ L.length := by
  intro L
  induction L with
  | nil => intro _ _ h; simp at h
  | cons x xs ih =>
    intro a b hh hl hch
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst x
    rcases xs with _ | ⟨c, xs'⟩
    · simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst b
      have h0 : supDist a a = 0 := by simp [supDist, supNorm]
      rw [h0]; simp
    · rw [isCellChain_cons] at hch
      rw [List.getLast?_cons_of_ne_nil (by simp)] at hl
      have htl := ih c b rfl hl hch.2
      have htri := supDist_triangle a c b
      have h1 := hch.1
      simp only [List.length_cons] at htl ⊢
      omega

/-- The `27` Chebyshev neighbor step vectors `{-1, 0, 1}^3`. -/
private def neighborSteps : Finset Site :=
  Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-1 : ℤ) 1

private lemma neighborSteps_card : neighborSteps.card = 27 := by
  unfold neighborSteps
  rw [Fintype.card_piFinset, Fin.prod_univ_three]
  decide

/-- Enumeration `Finset` of all `supDist ≤ 1` cell paths starting at `0` with `ℓ` steps (`ℓ + 1` vertices). -/
private def cellPathsOfLen : ℕ → Finset (List Site)
  | 0 => {[0]}
  | ℓ + 1 =>
    (cellPathsOfLen ℓ ×ˢ neighborSteps).image fun ps =>
      ps.1 ++ [(ps.1.getLast?).getD 0 + ps.2]

private lemma cellPathsOfLen_card_le (ℓ : ℕ) :
    (cellPathsOfLen ℓ).card ≤ 27 ^ ℓ := by
  induction ℓ with
  | zero => simp [cellPathsOfLen]
  | succ m ih =>
    unfold cellPathsOfLen
    calc ((cellPathsOfLen m ×ˢ neighborSteps).image _).card
        ≤ (cellPathsOfLen m ×ˢ neighborSteps).card := Finset.card_image_le
      _ = (cellPathsOfLen m).card * neighborSteps.card := Finset.card_product _ _
      _ ≤ 27 ^ m * 27 := by rw [neighborSteps_card]; exact Nat.mul_le_mul_right 27 ih
      _ = 27 ^ (m + 1) := (pow_succ 27 m).symm

private lemma mem_cellPathsOfLen :
    ∀ (ℓ : ℕ) (γ' : List Site),
      γ'.length = ℓ + 1 →
      γ'.head? = some 0 →
      isCellChain (fun q₁ q₂ => supDist q₁ q₂ ≤ 1) γ' →
      γ' ∈ cellPathsOfLen ℓ := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro γ' hlen hh _
    rcases γ' with _ | ⟨x, _ | _⟩
    · simp at hlen
    · simp only [List.head?_cons, Option.some.injEq] at hh
      subst x; simp [cellPathsOfLen]
    · simp at hlen
  | succ m ih =>
    intro γ' hlen hh hch
    have hne : γ' ≠ [] := fun hnil => by rw [hnil] at hlen; simp at hlen
    let pre := γ'.dropLast
    let lst := γ'.getLast hne
    have hγ'_eq : γ' = pre ++ [lst] := (List.dropLast_append_getLast hne).symm
    have hpre_len : pre.length = m + 1 := by
      dsimp [pre]; rw [List.length_dropLast, hlen]; omega
    have hpre_ne : pre ≠ [] := fun hnil => by rw [hnil] at hpre_len; simp at hpre_len
    have hpre_head : pre.head? = some 0 := by
      rw [hγ'_eq, List.head?_append_of_ne_nil _ hpre_ne] at hh; exact hh
    rw [hγ'_eq] at hch
    obtain ⟨hpre_ch, _, hstep_last⟩ := (isCellChain_append _ _ _).mp hch
    have hpre_mem : pre ∈ cellPathsOfLen m := ih pre hpre_len hpre_head hpre_ch
    let prev := pre.getLast hpre_ne
    have hprev_opt : pre.getLast? = some prev := List.getLast?_eq_some_getLast hpre_ne
    have hdist_step : supDist prev lst ≤ 1 := hstep_last prev hprev_opt lst rfl
    let step_vec : Site := lst - prev
    have hstep_mem : step_vec ∈ neighborSteps := by
      unfold neighborSteps
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hi := natAbs_le_supNorm' (prev - lst) i
      rw [Pi.sub_apply] at hi
      have h1 : (prev i - lst i).natAbs ≤ 1 := hi.trans hdist_step
      dsimp [step_vec]; omega
    unfold cellPathsOfLen
    refine Finset.mem_image.mpr ⟨(pre, step_vec), Finset.mem_product.mpr ⟨hpre_mem, hstep_mem⟩, ?_⟩
    dsimp only
    rw [hprev_opt, Option.getD_some]
    have hadd : prev + step_vec = lst := by dsimp [step_vec]; abel
    rw [hadd, ← hγ'_eq]

/-- General greedy extraction of a separated subset from any `Finset` with bounded balls. -/
private lemma exists_separated_subset_of_bounded_ball {α : Type*} [DecidableEq α]
    (S : Finset α) (close : α → α → Prop) [DecidableRel close]
    (hrefl : ∀ a ∈ S, close a a)
    (hsymm : ∀ a b, close a b → close b a)
    (B : ℕ)
    (hball : ∀ a ∈ S, (S.filter (fun b => close a b)).card ≤ B) :
    ∃ T ⊆ S,
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → ¬ close a b) ∧
      S.card ≤ B * T.card := by
  have hind : ∀ n : ℕ, ∀ U : Finset α, U.card = n → U ⊆ S →
      ∃ T ⊆ U,
        (∀ a ∈ T, ∀ b ∈ T, a ≠ b → ¬ close a b) ∧
        U.card ≤ B * T.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro U hcard hUS
      rcases Finset.eq_empty_or_nonempty U with rfl | ⟨a₀, ha₀⟩
      · exact ⟨∅, Finset.Subset.refl _, fun _ h => by simp at h, by simp⟩
      · let N₀ := U.filter (fun b => close a₀ b)
        have ha₀_N₀ : a₀ ∈ N₀ := Finset.mem_filter.mpr ⟨ha₀, hrefl a₀ (hUS ha₀)⟩
        have hN₀_pos : 1 ≤ N₀.card := Finset.card_pos.mpr ⟨a₀, ha₀_N₀⟩
        have hN₀_le : N₀.card ≤ B :=
          (Finset.card_le_card (Finset.filter_subset_filter _ hUS)).trans (hball a₀ (hUS ha₀))
        let U' := U \ N₀
        have hN₀_sub : N₀ ⊆ U := Finset.filter_subset _ _
        have hcard_split : U'.card + N₀.card = U.card := Finset.card_sdiff_add_card_eq_card hN₀_sub
        have hlt : U'.card < n := by omega
        obtain ⟨T', hT'U', hsep', hB_T'⟩ := ih U'.card hlt U' rfl (Finset.sdiff_subset.trans hUS)
        have ha₀_not_T' : a₀ ∉ T' := fun hmem =>
          (Finset.mem_sdiff.mp (hT'U' hmem)).2 ha₀_N₀
        refine ⟨insert a₀ T', Finset.insert_subset_iff.mpr ⟨ha₀, hT'U'.trans Finset.sdiff_subset⟩,
          ?_, ?_⟩
        · intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact absurd rfl hxy
            · exact fun hc => (Finset.mem_sdiff.mp (hT'U' hy')).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hT'U' hy')).1, hc⟩)
          · rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact fun hc => (Finset.mem_sdiff.mp (hT'U' hx')).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hT'U' hx')).1, hsymm _ _ hc⟩)
            · exact hsep' x hx' y hy' hxy
        · rw [Finset.card_insert_of_notMem ha₀_not_T', Nat.mul_add, Nat.mul_one]
          omega
  obtain ⟨T, hTS, hsep, hbd⟩ := hind S.card S rfl (Finset.Subset.refl _)
  exact ⟨T, hTS, hsep, hbd⟩

/-- Bounding `closedCube` count for `H`-thinned dyadic cells (`C₀ = 72`, eq. `(B.4)`). -/
private lemma dyadic_thinned_sparse_count {r step d_nat : ℕ} {H : ℝ}
    (hr : 1 ≤ r) (hH : 1 ≤ H) (hstep_ge : H ≤ (step : ℝ)) (hstep1 : 1 ≤ step)
    {Z_τ : Finset Site}
    (hpack : ∀ (k : ℕ) (b : Site),
      (Z_τ.filter fun w => w ∈ DyadicFlowSparse.DyadicCube k b).card ≤ 1 + 2 ^ k / step)
    (R : ℕ) (hR : 1 ≤ R) (y : Site) :
    ((Z_τ.filter fun w => cellCenter r (unshiftCell d_nat w) ∈ closedCube y R).card : ℝ) ≤
      72 * (1 + (R : ℝ) / (H * (r : ℝ))) := by
  -- Choose smallest level `k` such that `2^k ≥ 2 * (R / r) + 3`:
  let L_side : ℕ := 2 * (R / r) + 3
  let k : ℕ := Nat.log 2 L_side + 1
  have hk_gt : L_side < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) L_side
  have hk_le : 2 ^ k ≤ 2 * L_side := by
    dsimp [k]
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by dsimp [L_side]; omega))
  -- Any `w` with `cellCenter r (unshiftCell d_nat w) ∈ closedCube y R` lies in at most 2 dyadic
  -- intervals of length `2^k` in each coordinate (`8` dyadic cubes total):
  let q_lo (i : Fin 3) : ℤ := (y i - (R : ℤ)) / (r : ℤ) + ((d_nat : ℤ) + 1)
  let b_lo (i : Fin 3) : ℤ := q_lo i / (2 : ℤ) ^ k
  let octants : Finset Site :=
    Fintype.piFinset fun i : Fin 3 => ({b_lo i, b_lo i + 1} : Finset ℤ)
  have hoct_card : octants.card ≤ 8 := by
    unfold octants
    rw [Fintype.card_piFinset, Fin.prod_univ_three]
    have hc : ∀ i : Fin 3, ({b_lo i, b_lo i + 1} : Finset ℤ).card ≤ 2 :=
      fun _ => Finset.card_insert_le _ _
    calc _ ≤ 2 * 2 * 2 := Nat.mul_le_mul (Nat.mul_le_mul (hc 0) (hc 1)) (hc 2)
      _ = 8 := by norm_num
  have hcover_oct : ∀ w ∈ Z_τ,
      cellCenter r (unshiftCell d_nat w) ∈ closedCube y R →
      ∃ b ∈ octants, w ∈ DyadicFlowSparse.DyadicCube k b := by
    intro w _ hw_in
    let b_w : Site := fun i => w i / (2 : ℤ) ^ k
    have hbw_mem : w ∈ DyadicFlowSparse.DyadicCube k b_w := by
      intro i
      dsimp [b_w]
      have hp : (0 : ℤ) < (2 : ℤ) ^ k := Int.pow_pos (by decide)
      have hm0 := Int.emod_nonneg (w i) (by positivity : (2 : ℤ) ^ k ≠ 0)
      have hm1 := Int.emod_lt_of_pos (w i) hp
      have hd : (w i / (2 : ℤ) ^ k) * (2 : ℤ) ^ k + w i % (2 : ℤ) ^ k = w i :=
        int_ediv_mul_add_emod (w i) ((2 : ℤ) ^ k)
      have hexp : (w i / (2 : ℤ) ^ k + 1) * (2 : ℤ) ^ k =
          (w i / (2 : ℤ) ^ k) * (2 : ℤ) ^ k + (2 : ℤ) ^ k := by ring
      omega
    refine ⟨b_w, ?_, hbw_mem⟩
    unfold octants
    rw [Fintype.mem_piFinset]
    intro i
    unfold closedCube at hw_in
    have hwi := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hw_in) i)
    dsimp [cellCenter, unshiftCell] at hwi
    have hrZ : (0 : ℤ) < (r : ℤ) := by omega
    -- Bound `q_lo i ≤ w i` and `w i < q_lo i + 2^k`:
    have hdiv_lo : ((y i - (R : ℤ)) / (r : ℤ)) * (r : ℤ) + (y i - (R : ℤ)) % (r : ℤ) =
        y i - (R : ℤ) :=
      int_ediv_mul_add_emod _ _
    have hmod_lo0 : 0 ≤ (y i - (R : ℤ)) % (r : ℤ) := Int.emod_nonneg _ (by omega)
    have hmod_lo1 : (y i - (R : ℤ)) % (r : ℤ) < (r : ℤ) := Int.emod_lt_of_pos _ hrZ
    set u_i : ℤ := w i - ((d_nat : ℤ) + 1)
    have hu_ge : (y i - (R : ℤ)) / (r : ℤ) ≤ u_i := by
      by_contra hlt
      have : u_i + 1 ≤ (y i - (R : ℤ)) / (r : ℤ) := by omega
      have hmul := mul_le_mul_of_nonneg_right this hrZ.le
      have hexp : (u_i + 1) * (r : ℤ) = u_i * (r : ℤ) + (r : ℤ) := by ring
      change y i - (R : ℤ) ≤ u_i * (r : ℤ) ∧ u_i * (r : ℤ) ≤ y i + (R : ℤ) at hwi
      omega
    have hRr_div : (R / r : ℕ) * r + R % r = R := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod R r
    have hRr_mod : R % r < r := Nat.mod_lt R (by omega)
    have hR_lt : (R : ℤ) < ((R / r + 1 : ℕ) : ℤ) * (r : ℤ) := by
      have : R < (R / r + 1) * r := by rw [Nat.add_mul, Nat.one_mul]; omega
      exact_mod_cast this
    have hu_le : u_i ≤ (y i - (R : ℤ)) / (r : ℤ) + 2 * ((R / r : ℕ) : ℤ) + 2 := by
      by_contra hgt
      have : (y i - (R : ℤ)) / (r : ℤ) + 2 * ((R / r : ℕ) : ℤ) + 3 ≤ u_i := by omega
      have hmul := mul_le_mul_of_nonneg_right this hrZ.le
      change y i - (R : ℤ) ≤ u_i * (r : ℤ) ∧ u_i * (r : ℤ) ≤ y i + (R : ℤ) at hwi
      have hexp : ((y i - (R : ℤ)) / (r : ℤ) + 2 * ((R / r : ℕ) : ℤ) + 3) * (r : ℤ) =
          ((y i - (R : ℤ)) / (r : ℤ)) * (r : ℤ) + 2 * (((R / r : ℕ) : ℤ) * (r : ℤ)) + 3 * (r : ℤ) := by
        ring
      have hR_ub : (R : ℤ) < (((R / r : ℕ) : ℤ) + 1) * (r : ℤ) := by push_cast at hR_lt; exact hR_lt
      have hR_ub2 : (R : ℤ) ≤ ((R / r : ℕ) : ℤ) * (r : ℤ) + (r : ℤ) - 1 := by linarith
      omega
    have hw_ge_qlo : q_lo i ≤ w i := by dsimp [q_lo, u_i] at *; omega
    have hw_lt_qlo : w i < q_lo i + (2 : ℤ) ^ k := by
      have hL_lt : (L_side : ℤ) < (2 : ℤ) ^ k := by exact_mod_cast hk_gt
      dsimp [q_lo, L_side, u_i] at *
      omega
    have hp : (0 : ℤ) < (2 : ℤ) ^ k := Int.pow_pos (by decide)
    have hlo_div : b_lo i ≤ b_w i := Int.ediv_le_ediv hp hw_ge_qlo
    have hhi_div : b_w i ≤ b_lo i + 1 := by
      have h1 : w i < (b_lo i + 2) * (2 : ℤ) ^ k := by
        have hd_q : b_lo i * (2 : ℤ) ^ k + q_lo i % (2 : ℤ) ^ k = q_lo i :=
          int_ediv_mul_add_emod _ _
        have hm_q : q_lo i % (2 : ℤ) ^ k < (2 : ℤ) ^ k := Int.emod_lt_of_pos _ hp
        have hexp : (b_lo i + 2) * (2 : ℤ) ^ k = b_lo i * (2 : ℤ) ^ k + 2 * (2 : ℤ) ^ k := by ring
        omega
      have h2 : b_w i < b_lo i + 2 := (Int.ediv_lt_iff_lt_mul hp).mpr h1
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hsub_biUnion :
      (Z_τ.filter fun w => cellCenter r (unshiftCell d_nat w) ∈ closedCube y R) ⊆
      octants.biUnion (fun b => Z_τ.filter fun w => w ∈ DyadicFlowSparse.DyadicCube k b) := by
    intro w hw
    obtain ⟨hwZ, hwC⟩ := Finset.mem_filter.mp hw
    obtain ⟨b, hb_oct, hwb⟩ := hcover_oct w hwZ hwC
    exact Finset.mem_biUnion.mpr ⟨b, hb_oct, Finset.mem_filter.mpr ⟨hwZ, hwb⟩⟩
  have hcard_nat :
      (Z_τ.filter fun w => cellCenter r (unshiftCell d_nat w) ∈ closedCube y R).card ≤
        8 * (1 + 2 ^ k / step) := by
    calc (Z_τ.filter _).card
        ≤ (octants.biUnion _).card := Finset.card_le_card hsub_biUnion
      _ ≤ ∑ b ∈ octants, (Z_τ.filter fun w => w ∈ DyadicFlowSparse.DyadicCube k b).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ octants, (1 + 2 ^ k / step) := Finset.sum_le_sum fun b _ => hpack k b
      _ = octants.card * (1 + 2 ^ k / step) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 8 * (1 + 2 ^ k / step) := Nat.mul_le_mul_right _ hoct_card
  have h2k_real : ((2 ^ k : ℕ) : ℝ) ≤ 6 + 4 * ((R : ℝ) / (r : ℝ)) := by
    have h1 : ((2 ^ k : ℕ) : ℝ) ≤ (2 * (2 * (R / r) + 3) : ℕ) := by exact_mod_cast hk_le
    have hdiv_le : ((R / r : ℕ) : ℝ) ≤ (R : ℝ) / (r : ℝ) := Nat.cast_div_le
    push_cast at h1 ⊢
    linarith
  have hdiv_step : ((2 ^ k / step : ℕ) : ℝ) ≤ 6 + 4 * ((R : ℝ) / (H * (r : ℝ))) := by
    have h1 : ((2 ^ k / step : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) / (step : ℝ) := Nat.cast_div_le
    have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_one hH
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    have hstep_pos : (0 : ℝ) < (step : ℝ) := Nat.cast_pos.mpr hstep1
    have h2 : ((2 ^ k : ℕ) : ℝ) / (step : ℝ) ≤ (6 + 4 * ((R : ℝ) / (r : ℝ))) / H := by
      calc ((2 ^ k : ℕ) : ℝ) / (step : ℝ)
          ≤ (6 + 4 * ((R : ℝ) / (r : ℝ))) / (step : ℝ) :=
            div_le_div_of_nonneg_right h2k_real hstep_pos.le
        _ ≤ (6 + 4 * ((R : ℝ) / (r : ℝ))) / H :=
            div_le_div_of_nonneg_left (by positivity) hH_pos hstep_ge
    have h3 : (6 + 4 * ((R : ℝ) / (r : ℝ))) / H = 6 / H + 4 * ((R : ℝ) / (H * (r : ℝ))) := by
      field_simp [hH_pos.ne', hr_pos.ne']
    have h6H : 6 / H ≤ 6 := div_le_self (by norm_num) hH
    linarith
  have hcard_r : ((Z_τ.filter fun w => cellCenter r (unshiftCell d_nat w) ∈ closedCube y R).card : ℝ) ≤
      (8 : ℝ) * (1 + ((2 ^ k / step : ℕ) : ℝ)) := by
    exact_mod_cast hcard_nat
  have hRr_nn : 0 ≤ (R : ℝ) / (H * (r : ℝ)) := by
    have : 0 < H := lt_of_lt_of_le zero_lt_one hH
    positivity
  linarith

open scoped Classical in
/-- **Lemma B.5 (`cap:many`, public v3):**
Proved completely from **Proposition B.2 (`prop_B_2_cap_main`)**,
`mem_and_connected_of_singleCurrentCompWeight_pos`, `DyadicFlowSparse.{dyadic_tree_maxflow_mincut,
dyadic_step_thinning}`, and `AppBCapacityChain.lem_B_5_small_content_union`! -/
theorem lem_B_5_cap_many {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hLemB1 : LemB1MeetSeveral)
    (hColl : OrderedA3Therm56Collapsed δ)
    (hB2 : CapacityInputs δ) :
    ∃ (c₁_B5 C₀ c₂ C₀_err c₀_err c_sp C_sp : ℝ) (r₀ : ℕ),
      0 < c₁_B5 ∧ 0 < C₀ ∧ 0 < c₂ ∧ 0 < C₀_err ∧ 0 < c₀_err ∧ 0 < c_sp ∧ 0 ≤ C_sp ∧ 64 ≤ r₀ ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        0 ≤ β ∧
        let N := firstExcessScale β δ
        ∀ (M_box r : ℕ) (H : ℝ) (x : Site)
          (h0 : (0 : Site) ∈ cube M_box) (hx : x ∈ cube M_box),
          r₀ ≤ r → (r : ℝ) ≤ c₁_B5 * (N : ℝ) → 1 ≤ H →
          closedCube 0 (supNorm x + 4 * r) ⊆ cube M_box →
          (∀ y ∈ closedCube 0 (supNorm x + 20 * r), AppBB10.AdmissibleAt β (AppBB10.ordFirstExcessScale β (δ / 8)) M_box y) →
          let F_box := boxSubFiniteGraph M_box (fun _ => max β 0) (fun _ => le_max_right _ _)
          let hasGoodSparse (D : Finset Site) : Prop :=
            ∃ (n : ℕ) (z : Fin n → Site),
              IsSparseFamily r H C₀ z ∧
              ((c_sp / H) * ((supNorm x : ℝ) / (r : ℝ)) - C_sp ≤ (n : ℝ)) ∧
              (∀ i : Fin n, z i ∈ closedCube 0 (supNorm x) ∧
                (D ∩ closedCube (z i) (4 * r)).Nonempty ∧
                ∃ π : Site → ℝ,
                  (∀ w, 0 ≤ π w) ∧
                  (∀ w, w ∉ D ∩ closedCube (z i) (4 * r) → π w = 0) ∧
                  (∑ w ∈ D ∩ closedCube (z i) (4 * r), π w = 1) ∧
                  F_box.pairMeasure (fun w => π w.1) (fun w => π w.1) ≤ (1 / c₂) * criticalA r)
          (∑ D ∈ (cube M_box).powerset.filter (fun D => ¬ hasGoodSparse D),
            singleCurrentCompWeight β M_box h0 hx D) ≤
            C₀_err * Real.exp (-(c₀_err * ((supNorm x : ℝ) / (r : ℝ)))) := by
  let P_B2 : ℝ := 10 * (39 : ℝ) ^ 3
  have hP_ge1 : 1 ≤ P_B2 := by dsimp [P_B2]; norm_num
  obtain ⟨c_def, c₁_B2, r₀, hc_def, hc₁_B2, hr₀, hB2_ev⟩ :=
    prop_B_2_cap_main h hLemB1 hColl hB2 P_B2 hP_ge1
  obtain ⟨C_tail, hC_tail, htail_sum⟩ := AppBCapacityChain.lem_B_5_small_content_union
  refine ⟨c₁_B2, 72, c_def, C_tail * Real.exp 1, 1, 1 / 1728, 4, r₀,
    hc₁_B2, by norm_num, hc_def, mul_pos hC_tail (Real.exp_pos 1), zero_lt_one,
    by norm_num, by norm_num, hr₀, ?_⟩
  filter_upwards [hB2_ev] with β ⟨hβ_nn, hB2_β⟩
  refine ⟨hβ_nn, ?_⟩
  intro N M_box r H x h0 hx hr_ge hr_le hH hbox_sub hadm F_box hasGoodSparse
  have hr1 : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  let d_nat : ℕ := supNorm x / r
  -- Trivial regime `d_nat = 0` (`supNorm x < r`): `(1 / (1728 * H)) * (|x| / r) - 4 ≤ 0`,
  -- so the empty sparse family `n = 0` witnesses `hasGoodSparse D` for EVERY `D`!
  rcases Nat.eq_zero_or_pos d_nat with hd0 | hd_pos
  · have hall_good : ∀ D : Finset Site, hasGoodSparse D := by
      intro D
      refine ⟨0, Fin.elim0, ⟨fun i => Fin.elim0 i, fun R y _ => ?_⟩, ?_, fun i => Fin.elim0 i⟩
      · simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
        have : 0 < H := lt_of_lt_of_le zero_lt_one hH
        positivity
      · have hlt_r : supNorm x < r := by
          by_contra hge; push Not at hge
          have : 1 ≤ supNorm x / r := Nat.div_pos hge hr1
          dsimp [d_nat] at hd0; omega
        have hdiv1 : (supNorm x : ℝ) / (r : ℝ) ≤ 1 :=
          (div_le_one hr_pos).mpr (Nat.cast_le.mpr hlt_r.le)
        have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_one hH
        have h1 : (1 / 1728 / H) * ((supNorm x : ℝ) / (r : ℝ)) ≤ 1 / 1728 := by
          calc (1 / 1728 / H) * ((supNorm x : ℝ) / (r : ℝ))
              ≤ (1 / 1728 / 1) * 1 :=
                mul_le_mul (div_le_div_of_nonneg_left (by norm_num) zero_lt_one hH)
                  hdiv1 (by positivity) (by norm_num)
            _ = 1 / 1728 := by norm_num
        simp only [Nat.cast_zero]
        linarith only [h1]
    have hfilt_empty : (cube M_box).powerset.filter (fun D => ¬ hasGoodSparse D) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun D _ hnot => hnot (hall_good D))
    rw [hfilt_empty, Finset.sum_empty]
    positivity
  · -- Non-trivial regime `1 ≤ d_nat`:
    have hd1 : 1 ≤ d_nat := hd_pos
    let isDefCell (D : Finset Site) (q : Site) : Prop :=
      (D ∩ cellSet r q).Nonempty ∧
      ∀ (π : Site → ℝ),
        (∀ z, 0 ≤ π z) →
        (∀ z, z ∉ D ∩ closedCube (cellCenter r q) (4 * r) → π z = 0) →
        (∑ z ∈ D ∩ closedCube (cellCenter r q) (4 * r), π z = 1) →
        (criticalA r / c_def) ≤ F_box.pairMeasure (fun w => π w.1) (fun w => π w.1)
    let isNear0x (q : Site) : Prop :=
      supDist (cellCenter r q) 0 < 4 * r ∨ supDist (cellCenter r q) x < 4 * r
    -- Every `D` with `0 < singleCurrentCompWeight` and `¬ hasGoodSparse D` MUST produce a
    -- loop-erased neighbor-cell path `γ' ∈ cellPathsOfLen ℓ` (`d_nat ≤ ℓ ≤ (cube M_box).card`)
    -- and a subset `S ⊆ γ'.tail.toFinset` of size `≥ ℓ + 1 - ℓ / 4` of visited, `c_def`-deficient,
    -- far-from-`{0, x}` cells in `closedCube 0 d_nat`!
    let MaxLen : ℕ := (cube M_box).card + d_nat + 1
    let BadPairs : Finset (ℕ × List Site × Finset Site) :=
      (Finset.Icc d_nat MaxLen).biUnion fun ℓ =>
        (cellPathsOfLen ℓ).biUnion fun γ' =>
          ((γ'.tail.toFinset).powerset.filter fun S =>
            γ'.Nodup ∧
            ℓ + 1 - ℓ / 4 ≤ S.card ∧
            ∀ q ∈ S, supDist 0 q ≤ d_nat ∧ ¬ isNear0x q).map
            ⟨fun S => (ℓ, γ', S), fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2⟩
    have hD_covered : ∀ D : Finset Site,
        0 < singleCurrentCompWeight β M_box h0 hx D →
        ¬ hasGoodSparse D →
        ∃ p ∈ BadPairs, ∀ q ∈ p.2.2, isDefCell D q := by
      intro D hD_pos hD_not_good
      obtain ⟨hD_sub_box, h0D, hxD, hD_conn⟩ :=
        mem_and_connected_of_singleCurrentCompWeight_pos hD_pos
      obtain ⟨γ, q_end, hγ_head, hγ_last, hq_end_dist, hγ_ch, hγ_cells⟩ :=
        exists_cellPath_of_connected hr1 x D h0D (hD_conn x hxD)
      let W : Finset Site := γ.toFinset.filter (fun q => ¬ isDefCell D q ∨ isNear0x q)
      let W_τ : Finset Site := W.map ⟨shiftCell d_nat, shiftCell_inj d_nat⟩
      have hW_τ_in : ∀ w ∈ W_τ, w ∈ DyadicFlowSparse.DyadicCube (d_nat + 2) 0 := by
        intro w hw
        obtain ⟨q, hqW, rfl⟩ := Finset.mem_map.mp hw
        have hqγ : q ∈ γ := List.mem_toFinset.mp (Finset.mem_filter.mp hqW).1
        exact shiftCell_mem_dyadicCube_top (hγ_cells q hqγ).1
      obtain ⟨V_τ, cover, hV_sub, hW_cov, hV_pack, hV_eq_cont⟩ :=
        DyadicFlowSparse.dyadic_tree_maxflow_mincut (d_nat + 2) 0 W_τ hW_τ_in
      -- Dichotomy on `DyadicFlowSparse.coverContent cover`: `< d_nat / 4 + 1` vs `≥`:
      -- More precisely: compare `4 * V_τ.card < d_nat` vs `d_nat ≤ 4 * V_τ.card`!
      by_cases hsmall : 4 * V_τ.card < d_nat
      · -- **Case 1 (Small dyadic content `coverContent cover ≤ d_nat / 4`):**
        have hcont_le : DyadicFlowSparse.coverContent cover ≤ d_nat / 4 := by
          rw [← hV_eq_cont]; omega
        obtain ⟨dc, hdc_pw, hdc_cov, hdc_cont⟩ := exists_disjoint_dyadic_cover cover
        obtain ⟨L_sh, hL_head, hL_last, hL_ch, hL_cnt, hL_mem⟩ :=
          shortcut_disjoint_cubes d_nat 0 q_end dc γ hdc_pw hγ_head hγ_last hγ_ch
        obtain ⟨γ', hγ'_nd, hγ'_head, hγ'_last, hγ'_ch, hγ'_sub⟩ :=
          exists_nodup_subpath L_sh.length L_sh 0 q_end rfl hL_head hL_last hL_ch
        have hlen_ge : d_nat + 1 ≤ γ'.length := by
          have hd_eq : supDist 0 q_end = d_nat := hq_end_dist
          rw [← hd_eq]
          exact supDist_le_length_sub_one γ' 0 q_end hγ'_head hγ'_last hγ'_ch
        let ℓ : ℕ := γ'.length - 1
        have hγ'_len : γ'.length = ℓ + 1 := by omega
        have hd_le_ℓ : d_nat ≤ ℓ := by omega
        -- Bound `ℓ ≤ MaxLen` because every element of `γ'` is either in `γ` (`⊆ cells of D ⊆ cube M_box`)
        -- or in `dc` (`≤ d_nat / 4` cells total):
        let inAnyDC (q : Site) : Prop :=
          ∃ c ∈ dc, shiftCell d_nat q ∈ DyadicFlowSparse.DyadicCube c.1 c.2
        have hDC_card : (γ'.toFinset.filter (fun q => inAnyDC q)).card ≤ d_nat / 4 := by
          have hle_sum : ∀ cs : List (ℕ × Site),
              (γ'.toFinset.filter fun q =>
                ∃ c ∈ cs, shiftCell d_nat q ∈ DyadicFlowSparse.DyadicCube c.1 c.2).card ≤
              (cs.map fun c =>
                (γ'.toFinset.filter fun w =>
                  shiftCell d_nat w ∈ DyadicFlowSparse.DyadicCube c.1 c.2).card).sum := by
            intro cs
            induction cs with
            | nil =>
              have hem : (γ'.toFinset.filter fun q =>
                  ∃ c ∈ ([] : List (ℕ × Site)),
                    shiftCell d_nat q ∈ DyadicFlowSparse.DyadicCube c.1 c.2) = ∅ :=
                Finset.filter_eq_empty_iff.mpr (fun _ _ ⟨_, hc, _⟩ => by simp at hc)
              simp [hem]
            | cons c₀ cs' ih_dc =>
              simp only [List.map_cons, List.sum_cons]
              let A₀ := γ'.toFinset.filter fun w =>
                shiftCell d_nat w ∈ DyadicFlowSparse.DyadicCube c₀.1 c₀.2
              let B₀ := γ'.toFinset.filter fun q =>
                ∃ c ∈ cs', shiftCell d_nat q ∈ DyadicFlowSparse.DyadicCube c.1 c.2
              have hun : (γ'.toFinset.filter fun q =>
                  ∃ c ∈ c₀ :: cs', shiftCell d_nat q ∈ DyadicFlowSparse.DyadicCube c.1 c.2) ⊆
                  A₀ ∪ B₀ := by
                intro q hq
                obtain ⟨hqγ', c, hc, hqc⟩ := Finset.mem_filter.mp hq
                rcases List.mem_cons.mp hc with rfl | hcs
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqγ', hqc⟩)
                · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqγ', c, hcs, hqc⟩)
              exact (Finset.card_le_card hun).trans
                ((Finset.card_union_le A₀ B₀).trans (Nat.add_le_add_left ih_dc A₀.card))
          have hpt : ∀ c : ℕ × Site,
              (γ'.toFinset.filter fun w =>
                shiftCell d_nat w ∈ DyadicFlowSparse.DyadicCube c.1 c.2).card ≤
              (L_sh.filter fun w =>
                decide (shiftCell d_nat w ∈ DyadicFlowSparse.DyadicCube c.1 c.2)).length := by
            intro c
            have heq_set : (γ'.toFinset.filter fun w =>
                shiftCell d_nat w ∈ DyadicFlowSparse.DyadicCube c.1 c.2) =
                (γ'.filter fun w =>
                  decide (shiftCell d_nat w ∈ DyadicFlowSparse.DyadicCube c.1 c.2)).toFinset := by
              ext w; simp
            rw [heq_set]
            refine (Finset.card_le_card (fun w hw => ?_)).trans (List.toFinset_card_le _)
            obtain ⟨hwγ', hwc⟩ := List.mem_filter.mp (List.mem_toFinset.mp hw)
            exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hγ'_sub w hwγ', hwc⟩)
          have hsum_le : ∀ cs : List (ℕ × Site),
              (∀ c ∈ cs,
                (L_sh.filter fun w =>
                  decide (shiftCell d_nat w ∈ DyadicFlowSparse.DyadicCube c.1 c.2)).length ≤ 2 ^ c.1) →
              (cs.map fun c =>
                (γ'.toFinset.filter fun w =>
                  shiftCell d_nat w ∈ DyadicFlowSparse.DyadicCube c.1 c.2).card).sum ≤
              DyadicFlowSparse.coverContent cs := by
            intro cs
            induction cs with
            | nil => intro _; simp [DyadicFlowSparse.coverContent]
            | cons c₀ cs' ih_cs =>
              intro hcnt_cs
              simp only [List.map_cons, List.sum_cons, DyadicFlowSparse.coverContent]
              exact Nat.add_le_add
                ((hpt c₀).trans (hcnt_cs c₀ List.mem_cons_self))
                (ih_cs fun c hc => hcnt_cs c (List.mem_cons_of_mem c₀ hc))
          exact ((hle_sum dc).trans (hsum_le dc hL_cnt)).trans (hdc_cont.trans hcont_le)
        -- Define `S := γ'.toFinset.filter (fun q => ¬ inAnyDC q)`:
        let S : Finset Site := γ'.toFinset.filter (fun q => ¬ inAnyDC q)
        have hS_sub_good : ∀ q ∈ S,
            q ∈ γ ∧ supDist 0 q ≤ d_nat ∧ isDefCell D q ∧ ¬ isNear0x q := by
          intro q hq
          obtain ⟨hqγ', hnot_dc⟩ := Finset.mem_filter.mp hq
          have hqL : q ∈ L_sh := hγ'_sub q (List.mem_toFinset.mp hqγ')
          have hqγ : q ∈ γ := by
            rcases hL_mem q hqL with hdc_hit | hγ_hit
            · exact absurd hdc_hit hnot_dc
            · exact hγ_hit
          have hq_not_W : q ∉ W := by
            intro hqW
            have hτ : shiftCell d_nat q ∈ W_τ :=
              Finset.mem_map.mpr ⟨q, hqW, rfl⟩
            exact hnot_dc (hdc_cov _ (hW_cov _ hτ))
          have hnot_or : ¬ (¬ isDefCell D q ∨ isNear0x q) := fun hor =>
            hq_not_W (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hqγ, hor⟩)
          push Not at hnot_or
          exact ⟨hqγ, (hγ_cells q hqγ).1, hnot_or.1, hnot_or.2⟩
        have h0_not_S : (0 : Site) ∉ S := by
          intro h0S
          have hnot_near := (hS_sub_good 0 h0S).2.2.2
          apply hnot_near
          left
          rw [cellCenter_zero]
          have : supDist (0 : Site) 0 = 0 := by simp [supDist, supNorm]
          omega
        have hS_sub_tail : S ⊆ γ'.tail.toFinset := by
          intro q hq
          have hqγ' : q ∈ γ' := List.mem_toFinset.mp (Finset.mem_filter.mp hq).1
          rcases hγ'_cons : γ' with _ | ⟨x₀, tl⟩
          · rw [hγ'_cons] at hqγ'; simp at hqγ'
          · rw [hγ'_cons] at hγ'_head hqγ'
            simp only [List.head?_cons, Option.some.injEq] at hγ'_head
            subst hγ'_head
            simp only [List.tail_cons, List.mem_toFinset]
            rcases List.mem_cons.mp hqγ' with rfl | htl
            · exact absurd hq h0_not_S
            · exact htl
        have hγ'_card : γ'.toFinset.card = ℓ + 1 := by
          rw [List.toFinset_card_of_nodup hγ'_nd, hγ'_len]
        have hS_card : ℓ + 1 - ℓ / 4 ≤ S.card := by
          have hsplit := card_filter_add_not γ'.toFinset (fun q => inAnyDC q)
          have h1 : (γ'.toFinset.filter (fun q => inAnyDC q)).card ≤ ℓ / 4 :=
            hDC_card.trans (Nat.div_le_div_right hd_le_ℓ)
          change (γ'.toFinset.filter (fun q => inAnyDC q)).card + S.card = γ'.toFinset.card at hsplit
          omega
        -- Also `S.card ≤ (cube M_box).card` because distinct cells `q ∈ S` contain distinct sites of `D ⊆ cube M_box`!
        have hℓ_le_max : ℓ ≤ MaxLen := by
          have hS_le_box : S.card ≤ (cube M_box).card := by
            have hex_site : ∀ q ∈ S, ∃ z ∈ cube M_box, cellOf r z = q := by
              intro q hq
              obtain ⟨z, hz⟩ := (hγ_cells q (hS_sub_good q hq).1).2
              obtain ⟨hzD, hzq⟩ := Finset.mem_inter.mp hz
              refine ⟨z, hD_sub_box hzD, ?_⟩
              funext i
              unfold cellSet at hzq
              have hi := Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp hzq) i)
              dsimp [cellOf]
              have hrZ : (0 : ℤ) < (r : ℤ) := by omega
              have h1 : q i ≤ z i / (r : ℤ) := (Int.le_ediv_iff_mul_le hrZ).mpr hi.1
              have h2 : z i / (r : ℤ) < q i + 1 := (Int.ediv_lt_iff_lt_mul hrZ).mpr hi.2
              omega
            have hsub_img : S ⊆ (cube M_box).image (cellOf r) := by
              intro q hq
              obtain ⟨z, hz_box, rfl⟩ := hex_site q hq
              exact Finset.mem_image_of_mem _ hz_box
            exact (Finset.card_le_card hsub_img).trans Finset.card_image_le
          dsimp [MaxLen]
          have : ℓ + 1 ≤ S.card + d_nat / 4 := by
            have hsplit := card_filter_add_not γ'.toFinset (fun q => inAnyDC q)
            change (γ'.toFinset.filter (fun q => inAnyDC q)).card + S.card = γ'.toFinset.card at hsplit
            omega
          omega
        have hγ'_in_enum : γ' ∈ cellPathsOfLen ℓ :=
          mem_cellPathsOfLen ℓ γ' hγ'_len hγ'_head hγ'_ch
        refine ⟨(ℓ, γ', S), ?_, fun q hq => (hS_sub_good q hq).2.2.1⟩
        dsimp [BadPairs]
        refine Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_Icc.mpr ⟨hd_le_ℓ, hℓ_le_max⟩, ?_⟩
        refine Finset.mem_biUnion.mpr ⟨γ', hγ'_in_enum, ?_⟩
        refine Finset.mem_map.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS_sub_tail,
          hγ'_nd, hS_card, fun q hq => ⟨(hS_sub_good q hq).2.1, (hS_sub_good q hq).2.2.2⟩⟩, rfl⟩
      · -- **Case 2 (Large dyadic content `d_nat ≤ 4 * V_τ.card`):** contradicts `¬ hasGoodSparse D`!
        exfalso
        apply hD_not_good
        have hV_large : d_nat ≤ 4 * V_τ.card := le_of_not_gt hsmall
        let step : ℕ := ⌈H⌉₊
        have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_one hH
        have hstep1 : 1 ≤ step := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hH_pos).ne'
        have hstep_ge : H ≤ (step : ℝ) := Nat.le_ceil H
        have hstep_le : (step : ℝ) ≤ 2 * H := by
          have hlt := (Nat.ceil_lt_add_one hH_pos.le).le
          linarith only [hlt, hH]
        obtain ⟨Z_τ, hZ_sub_V, hZ_card_mul, hZ_pack⟩ :=
          DyadicFlowSparse.dyadic_step_thinning (d_nat + 2) 0 V_τ
            (fun w hw => hW_τ_in w (hV_sub hw)) hV_pack step hstep1
        have hsp_count : ∀ (R : ℕ) (y : Site), 1 ≤ R →
            ((Z_τ.filter fun w => cellCenter r (unshiftCell d_nat w) ∈ closedCube y R).card : ℝ) ≤
              72 * (1 + (R : ℝ) / (H * (r : ℝ))) :=
          fun R y hR => dyadic_thinned_sparse_count hr1 hH hstep_ge hstep1 hZ_pack R hR y
        -- Remove cells near `0` or `x`:
        let Z_far : Finset Site := Z_τ.filter fun w => ¬ isNear0x (unshiftCell d_nat w)
        have hnear0_le : (Z_τ.filter fun w =>
            supDist (cellCenter r (unshiftCell d_nat w)) 0 < 4 * r).card ≤ 360 := by
          have hsub0 : (Z_τ.filter fun w =>
              supDist (cellCenter r (unshiftCell d_nat w)) 0 < 4 * r) ⊆
              (Z_τ.filter fun w => cellCenter r (unshiftCell d_nat w) ∈ closedCube 0 (4 * r)) :=
            fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,
              (mem_closedCube_iff_supDist 0 _ _).mpr (Finset.mem_filter.mp hw).2.le⟩
          have h1 := hsp_count (4 * r) 0 (by omega)
          have h2 : (4 * (r : ℝ)) / (H * (r : ℝ)) ≤ 4 := by
            have : (4 * (r : ℝ)) / (H * (r : ℝ)) = 4 / H := by
              field_simp [hH_pos.ne', hr_pos.ne']
            rw [this]; exact div_le_self (by norm_num) hH
          have h3 : (((Z_τ.filter fun w => cellCenter r (unshiftCell d_nat w) ∈ closedCube 0 (4 * r)).card : ℕ) : ℝ) ≤ 360 := by
            push_cast at h1; linarith only [h1, h2]
          exact (Finset.card_le_card hsub0).trans (by exact_mod_cast h3)
        have hnearx_le : (Z_τ.filter fun w =>
            supDist (cellCenter r (unshiftCell d_nat w)) x < 4 * r).card ≤ 360 := by
          have hsubx : (Z_τ.filter fun w =>
              supDist (cellCenter r (unshiftCell d_nat w)) x < 4 * r) ⊆
              (Z_τ.filter fun w => cellCenter r (unshiftCell d_nat w) ∈ closedCube x (4 * r)) :=
            fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,
              (mem_closedCube_iff_supDist x _ _).mpr (Finset.mem_filter.mp hw).2.le⟩
          have h1 := hsp_count (4 * r) x (by omega)
          have h2 : (4 * (r : ℝ)) / (H * (r : ℝ)) ≤ 4 := by
            have : (4 * (r : ℝ)) / (H * (r : ℝ)) = 4 / H := by
              field_simp [hH_pos.ne', hr_pos.ne']
            rw [this]; exact div_le_self (by norm_num) hH
          have h3 : (((Z_τ.filter fun w => cellCenter r (unshiftCell d_nat w) ∈ closedCube x (4 * r)).card : ℕ) : ℝ) ≤ 360 := by
            push_cast at h1; linarith only [h1, h2]
          exact (Finset.card_le_card hsubx).trans (by exact_mod_cast h3)
        have hZ_far_card : Z_τ.card ≤ Z_far.card + 720 := by
          have hsplit := card_filter_add_not Z_τ (fun w => isNear0x (unshiftCell d_nat w))
          have hnear_sub : (Z_τ.filter fun w => isNear0x (unshiftCell d_nat w)) ⊆
              (Z_τ.filter fun w => supDist (cellCenter r (unshiftCell d_nat w)) 0 < 4 * r) ∪
              (Z_τ.filter fun w => supDist (cellCenter r (unshiftCell d_nat w)) x < 4 * r) := by
            intro w hw
            obtain ⟨hwZ, hnear⟩ := Finset.mem_filter.mp hw
            rcases hnear with h1 | h2
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwZ, h1⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwZ, h2⟩)
          have hnear_le : (Z_τ.filter fun w => isNear0x (unshiftCell d_nat w)).card ≤ 720 :=
            (Finset.card_le_card hnear_sub).trans
              ((Finset.card_union_le _ _).trans (by omega))
          change (Z_τ.filter fun w => isNear0x (unshiftCell d_nat w)).card + Z_far.card = Z_τ.card at hsplit
          omega
        -- Greedily extract `H * r`-separated subset `T_τ ⊆ Z_far` with ball bound `B = 216`:
        let closeHr (w₁ w₂ : Site) : Prop :=
          (supDist (cellCenter r (unshiftCell d_nat w₁))
                   (cellCenter r (unshiftCell d_nat w₂)) : ℝ) < H * (r : ℝ)
        have hball216 : ∀ w₁ ∈ Z_far, (Z_far.filter fun w₂ => closeHr w₁ w₂).card ≤ 216 := by
          intro w₁ _
          let R_blk : ℕ := ⌈H * (r : ℝ)⌉₊
          have hR_blk1 : 1 ≤ R_blk :=
            Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hH_pos hr_pos)).ne'
          have hsub_blk : (Z_far.filter fun w₂ => closeHr w₁ w₂) ⊆
              (Z_τ.filter fun w₂ =>
                cellCenter r (unshiftCell d_nat w₂) ∈
                  closedCube (cellCenter r (unshiftCell d_nat w₁)) R_blk) := by
            intro w₂ hw₂
            obtain ⟨hw₂_far, hcl⟩ := Finset.mem_filter.mp hw₂
            refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw₂_far).1, ?_⟩
            rw [mem_closedCube_iff_supDist, supDist_comm]
            have hle_r : (supDist (cellCenter r (unshiftCell d_nat w₁))
                (cellCenter r (unshiftCell d_nat w₂)) : ℝ) ≤ (R_blk : ℝ) :=
              hcl.le.trans (Nat.le_ceil _)
            exact_mod_cast hle_r
          have h1 := hsp_count R_blk (cellCenter r (unshiftCell d_nat w₁)) hR_blk1
          have hR_blk_le : (R_blk : ℝ) ≤ 2 * (H * (r : ℝ)) := by
            have hlt := (Nat.ceil_lt_add_one (mul_nonneg hH_pos.le hr_pos.le)).le
            have hHr1 : 1 ≤ H * (r : ℝ) := by
              have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
              nlinarith only [hH, this]
            linarith only [hlt, hHr1]
          have hdiv2 : (R_blk : ℝ) / (H * (r : ℝ)) ≤ 2 :=
            (div_le_iff₀ (mul_pos hH_pos hr_pos)).mpr (by linarith only [hR_blk_le])
          have h3 : (((Z_τ.filter fun w₂ =>
              cellCenter r (unshiftCell d_nat w₂) ∈
                closedCube (cellCenter r (unshiftCell d_nat w₁)) R_blk).card : ℕ) : ℝ) ≤ 216 := by
            linarith only [h1, hdiv2]
          exact (Finset.card_le_card hsub_blk).trans (by exact_mod_cast h3)
        obtain ⟨T_τ, hT_sub_far, hT_sep, hT_card_mul⟩ :=
          exists_separated_subset_of_bounded_ball Z_far closeHr
            (fun w _ => by
              dsimp [closeHr]
              have : supDist (cellCenter r (unshiftCell d_nat w))
                  (cellCenter r (unshiftCell d_nat w)) = 0 := by simp [supDist, supNorm]
              rw [this]; simp only [Nat.cast_zero]; exact mul_pos hH_pos hr_pos)
            (fun w₁ w₂ hc => by dsimp [closeHr] at hc ⊢; rwa [supDist_comm])
            216 hball216
        -- Enumerate `T_τ` as `z : Fin n → Site`:
        let n : ℕ := T_τ.card
        let eT : Fin n ≃ ↥T_τ := T_τ.equivFin.symm
        let z (i : Fin n) : Site := cellCenter r (unshiftCell d_nat (eT i).1)
        refine ⟨n, z, ⟨?_, ?_⟩, ?_, ?_⟩
        · intro i j hij
          have hne_w : (eT i).1 ≠ (eT j).1 := fun hval => hij (eT.injective (Subtype.ext hval))
          have hnot_cl := hT_sep (eT i).1 (eT i).2 (eT j).1 (eT j).2 hne_w
          dsimp [closeHr] at hnot_cl
          exact le_of_not_gt hnot_cl
        · intro R y hR
          have hcard_le : (Finset.univ.filter fun i : Fin n => z i ∈ closedCube y R).card ≤
              (Z_τ.filter fun w => cellCenter r (unshiftCell d_nat w) ∈ closedCube y R).card := by
            refine Finset.card_le_card_of_injOn (fun i => (eT i).1)
              (fun i hi => Finset.mem_filter.mpr
                ⟨(Finset.mem_filter.mp (hT_sub_far (eT i).2)).1, (Finset.mem_filter.mp hi).2⟩)
              (fun i _ j _ hval => eT.injective (Subtype.ext hval))
          exact (Nat.cast_le.mpr hcard_le).trans (hsp_count R y hR)
        · -- Check `(1 / 1728 / H) * (|x| / r) - 4 ≤ n`:
          have h1 : (d_nat : ℝ) ≤ 4 * (V_τ.card : ℝ) := by exact_mod_cast hV_large
          have h2 : (V_τ.card : ℝ) ≤ (step : ℝ) * (Z_τ.card : ℝ) := by exact_mod_cast hZ_card_mul
          have h3 : (V_τ.card : ℝ) ≤ (2 * H) * (Z_τ.card : ℝ) :=
            h2.trans (mul_le_mul_of_nonneg_right hstep_le (Nat.cast_nonneg _))
          have h4 : (Z_τ.card : ℝ) ≤ 216 * (n : ℝ) + 720 := by
            have : Z_τ.card ≤ 216 * n + 720 := by omega
            exact_mod_cast this
          have hd_gt : (supNorm x : ℝ) / (r : ℝ) - 1 ≤ (d_nat : ℝ) := by
            have hdiv := Nat.div_add_mod (supNorm x) r
            have hmod := Nat.mod_lt (supNorm x) hr1
            have hr_eq : (r : ℝ) * (d_nat : ℝ) + ((supNorm x % r : ℕ) : ℝ) = (supNorm x : ℝ) := by
              dsimp [d_nat]; exact_mod_cast hdiv
            have hm_lt : ((supNorm x % r : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hmod.le
            have hmul_le : (supNorm x : ℝ) - (r : ℝ) ≤ (r : ℝ) * (d_nat : ℝ) := by
              linarith only [hr_eq, hm_lt]
            have hdiv_le := (div_le_iff₀ hr_pos).mpr (by linarith only [hmul_le] : (supNorm x : ℝ) - (r : ℝ) ≤ (d_nat : ℝ) * (r : ℝ))
            have hsub_div : ((supNorm x : ℝ) - (r : ℝ)) / (r : ℝ) = (supNorm x : ℝ) / (r : ℝ) - 1 := by
              field_simp [hr_pos.ne']
            linarith only [hdiv_le, hsub_div]
          have h5 : (d_nat : ℝ) ≤ (8 * H) * (216 * (n : ℝ) + 720) := by
            have h3' : 4 * (V_τ.card : ℝ) ≤ (8 * H) * (Z_τ.card : ℝ) := by linarith only [h3]
            have h4' : (8 * H) * (Z_τ.card : ℝ) ≤ (8 * H) * (216 * (n : ℝ) + 720) :=
              mul_le_mul_of_nonneg_left h4 (by positivity)
            linarith only [h1, h3', h4']
          have h6 : (supNorm x : ℝ) / (r : ℝ) ≤ 1728 * H * (n : ℝ) + 5760 * H + 1 := by
            linarith only [hd_gt, h5]
          have h7 : (1 / 1728 / H) * ((supNorm x : ℝ) / (r : ℝ)) ≤
              (1 / 1728 / H) * (1728 * H * (n : ℝ) + 5760 * H + 1) :=
            mul_le_mul_of_nonneg_left h6 (by positivity)
          have h8 : (1 / 1728 / H) * (1728 * H * (n : ℝ) + 5760 * H + 1) =
              (n : ℝ) + 5760 / 1728 + 1 / (1728 * H) := by
            field_simp [hH_pos.ne']
          have h9 : 1 / (1728 * H) ≤ 1 / 1728 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hH])
          linarith only [h7, h8, h9]
        · -- Check each `z i` lies in `closedCube 0 (supNorm x)` and has capacity `≥ c_def / A_r`:
          intro i
          have hw_far : (eT i).1 ∈ Z_far := hT_sub_far (eT i).2
          obtain ⟨hw_Z, hnot_near⟩ := Finset.mem_filter.mp hw_far
          have hw_Wτ : (eT i).1 ∈ W_τ := hV_sub (hZ_sub_V hw_Z)
          obtain ⟨q, hqW, hq_eq⟩ := Finset.mem_map.mp hw_Wτ
          change shiftCell d_nat q = (eT i).1 at hq_eq
          have hunsh : unshiftCell d_nat (eT i).1 = q := by
            rw [← hq_eq, unshift_shiftCell]
          have hzi : z i = cellCenter r q := by dsimp [z]; rw [hunsh]
          rw [hzi]
          obtain ⟨hqγ_fin, hq_Wcond⟩ := Finset.mem_filter.mp hqW
          have hqγ : q ∈ γ := List.mem_toFinset.mp hqγ_fin
          obtain ⟨hq_dist, hq_hit⟩ := hγ_cells q hqγ
          -- 1. `cellCenter r q ∈ closedCube 0 (supNorm x)`:
          have hq_in_Λ0 : cellCenter r q ∈ closedCube 0 (supNorm x) := by
            rw [mem_closedCube_iff_supDist, supDist_comm, ← cellCenter_zero r,
              supDist_cellCenter_eq]
            exact (Nat.mul_le_mul_right r hq_dist).trans (Nat.div_mul_le_self (supNorm x) r)
          -- 2. `(D ∩ closedCube (cellCenter r q) (4 * r)).Nonempty`:
          have hsub4 : D ∩ cellSet r q ⊆ D ∩ closedCube (cellCenter r q) (4 * r) := by
            intro v hv
            obtain ⟨hvD, hvq⟩ := Finset.mem_inter.mp hv
            exact Finset.mem_inter.mpr ⟨hvD,
              (mem_closedCube_iff_supDist _ _ _).mpr ((mem_cellSet_supDist hvq).trans (by omega))⟩
          have hne4 : (D ∩ closedCube (cellCenter r q) (4 * r)).Nonempty := hq_hit.mono hsub4
          -- 3. `¬ isDefCell D q` gives `π`:
          rw [hunsh] at hnot_near
          have hnot_def : ¬ isDefCell D q := by
            rcases hq_Wcond with hnd | hnr
            · exact hnd
            · exact absurd hnr hnot_near
          dsimp [isDefCell] at hnot_def
          push Not at hnot_def
          obtain ⟨π, hπ_nn, hπ_supp, hπ_sum, hπ_lt⟩ := hnot_def hq_hit
          exact ⟨hq_in_Λ0, hne4, π, hπ_nn, hπ_supp, hπ_sum,
            hπ_lt.le.trans_eq (by rw [div_eq_inv_mul, one_div])⟩
    -- Union bound over `p = (ℓ, γ', S) ∈ BadPairs` using `prop_B_2_cap_main` + `lem_B_5_small_content_union`:
    have hp_bound : ∀ p ∈ BadPairs,
        (∑ D ∈ (cube M_box).powerset.filter (fun D => ∀ q ∈ p.2.2, isDefCell D q),
          singleCurrentCompWeight β M_box h0 hx D) ≤
          Real.exp (-(7 * (p.1 : ℝ))) := by
      intro p hp
      rcases p with ⟨ℓ, γ', S⟩
      dsimp only at hp ⊢
      obtain ⟨ℓ₀, hℓ₀_Icc, h2⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨γ₀, hγ₀_mem, h3⟩ := Finset.mem_biUnion.mp h2
      obtain ⟨S₀, hS₀_filt, hpair_eq⟩ := Finset.mem_map.mp h3
      have hℓ_eq : ℓ₀ = ℓ := (Prod.mk.inj hpair_eq).1
      have hγ_eq : γ₀ = γ' := (Prod.mk.inj (Prod.mk.inj hpair_eq).2).1
      have hS_eq : S₀ = S := (Prod.mk.inj (Prod.mk.inj hpair_eq).2).2
      subst ℓ₀; subst γ₀; subst S₀
      have hℓ_ge1 : 1 ≤ ℓ := hd1.trans (Finset.mem_Icc.mp hℓ₀_Icc).1
      obtain ⟨_, _, hS_card, hS_props⟩ := Finset.mem_filter.mp hS₀_filt
      -- Greedily extract `20`-separated cells `T ⊆ S` with ball bound `39^3`:
      have hball39 : ∀ q₁ ∈ S, (S.filter fun q₂ => supDist q₁ q₂ < 20).card ≤ 39 ^ 3 := by
        intro q₁ _
        have hsub39 : (S.filter fun q₂ => supDist q₁ q₂ < 20) ⊆ closedCube q₁ 19 := by
          intro q₂ hq₂
          rw [mem_closedCube_iff_supDist, supDist_comm]
          have := (Finset.mem_filter.mp hq₂).2; omega
        have hc19 : (closedCube q₁ 19).card = 39 ^ 3 := by
          unfold closedCube
          rw [Fintype.card_piFinset, Fin.prod_univ_three]
          have hi : ∀ i : Fin 3, (Finset.Icc (q₁ i - ((19 : ℕ) : ℤ)) (q₁ i + ((19 : ℕ) : ℤ))).card = 39 := by
            intro i; rw [Int.card_Icc]; omega
          rw [hi 0, hi 1, hi 2]; norm_num
        exact (Finset.card_le_card hsub39).trans hc19.le
      obtain ⟨T, hT_sub_S, hT_sep, hT_card_mul⟩ :=
        exists_separated_subset_of_bounded_ball S (fun q₁ q₂ => supDist q₁ q₂ < 20)
          (fun q _ => by
            have h0 : supDist q q = 0 := by simp [supDist, supNorm]
            rw [h0]; norm_num)
          (fun q₁ q₂ hc => by rwa [supDist_comm])
          (39 ^ 3) hball39
      let k : ℕ := T.card
      have hS_pos : 1 ≤ S.card := by omega
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := by omega
        dsimp [k] at this; rw [this, Nat.mul_zero] at hT_card_mul; omega
      let eT : Fin k ≃ ↥T := T.equivFin.symm
      let q_arr (i : Fin k) : Site := (eT i).1
      have hq_sep : ∀ i j : Fin k, i ≠ j →
          20 * r ≤ supDist (cellCenter r (q_arr i)) (cellCenter r (q_arr j)) := by
        intro i j hij
        rw [supDist_cellCenter_eq]
        have hne : (eT i).1 ≠ (eT j).1 := fun hval => hij (eT.injective (Subtype.ext hval))
        have hge20 : 20 ≤ supDist (q_arr i) (q_arr j) :=
          le_of_not_gt (hT_sep (eT i).1 (eT i).2 (eT j).1 (eT j).2 hne)
        exact Nat.mul_le_mul_right r hge20
      have hq_0x : ∀ i : Fin k,
          4 * r ≤ supDist (cellCenter r (q_arr i)) 0 ∧
          4 * r ≤ supDist (cellCenter r (q_arr i)) x := by
        intro i
        have hnot_near := (hS_props (q_arr i) (hT_sub_S (eT i).2)).2
        dsimp [isNear0x] at hnot_near
        push Not at hnot_near
        exact hnot_near
      have hq_in : ∀ i : Fin k, closedCube (cellCenter r (q_arr i)) (2 * r) ⊆ cube M_box := by
        intro i
        have hd_qi : supDist 0 (q_arr i) ≤ d_nat := (hS_props (q_arr i) (hT_sub_S (eT i).2)).1
        have hc_dist : supDist (cellCenter r (q_arr i)) 0 ≤ supNorm x := by
          rw [supDist_comm, ← cellCenter_zero r, supDist_cellCenter_eq]
          exact (Nat.mul_le_mul_right r hd_qi).trans (Nat.div_mul_le_self (supNorm x) r)
        unfold cube at hbox_sub ⊢
        have h0_eq : (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(M_box : ℤ)) (M_box : ℤ)) =
            closedCube 0 M_box := by
          unfold closedCube; simp
        rw [h0_eq] at hbox_sub ⊢
        exact (closedCube_subset_closedCube (by omega)).trans hbox_sub
      have hB2_app := hB2_β M_box r hr_ge hr_le q_arr x h0 hx hk1 hq_sep hq_0x hq_in
        (by
          intro i y hy
          apply hadm y
          have hd_qi : supDist 0 (q_arr i) ≤ d_nat := (hS_props (q_arr i) (hT_sub_S (eT i).2)).1
          have hc_dist : supDist (cellCenter r (q_arr i)) 0 ≤ supNorm x := by
            rw [supDist_comm, ← cellCenter_zero r, supDist_cellCenter_eq]
            exact (Nat.mul_le_mul_right r hd_qi).trans (Nat.div_mul_le_self (supNorm x) r)
          exact closedCube_subset_closedCube (by omega) hy)
      have hPk_ge : 7 * (ℓ : ℝ) ≤ P_B2 * (k : ℝ) := by
        have h3ℓ : 3 * ℓ ≤ 4 * S.card := by omega
        have h1 : (3 : ℝ) * (ℓ : ℝ) ≤ 4 * (39 : ℝ) ^ 3 * (k : ℝ) := by
          have : 3 * ℓ ≤ 4 * 39 ^ 3 * k :=
            h3ℓ.trans (by calc 4 * S.card ≤ 4 * (39 ^ 3 * k) := Nat.mul_le_mul_left 4 hT_card_mul
              _ = 4 * 39 ^ 3 * k := by ring)
          exact_mod_cast this
        dsimp [P_B2]
        have hℓ_nn : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
        linarith only [h1, hℓ_nn]
      have hexp_le : Real.exp (-(P_B2 * (k : ℝ))) ≤ Real.exp (-(7 * (ℓ : ℝ))) :=
        Real.exp_le_exp.mpr (neg_le_neg hPk_ge)
      generalize (cube M_box).powerset = P_set at hB2_app ⊢
      refine ((Finset.sum_le_sum_of_subset_of_nonneg (fun D hD => ?_)
        (fun D _ _ => singleCurrentCompWeight_nonneg β M_box h0 hx D)).trans hB2_app).trans hexp_le
      obtain ⟨hDP, hallS⟩ := Finset.mem_filter.mp hD
      exact Finset.mem_filter.mpr ⟨hDP, fun i => hallS (q_arr i) (hT_sub_S (eT i).2)⟩
    -- Sum over `p ∈ BadPairs` and compare with `(54 : ℝ)^ℓ * exp(-7 ℓ)`:
    have hsum_bad :
        (∑ D ∈ (cube M_box).powerset.filter (fun D => ¬ hasGoodSparse D),
          singleCurrentCompWeight β M_box h0 hx D) ≤
        ∑ p ∈ BadPairs,
          ∑ D ∈ (cube M_box).powerset.filter (fun D => ∀ q ∈ p.2.2, isDefCell D q),
            singleCurrentCompWeight β M_box h0 hx D := by
      have hpt : ∀ D ∈ (cube M_box).powerset.filter (fun D => ¬ hasGoodSparse D),
          singleCurrentCompWeight β M_box h0 hx D ≤
            ∑ p ∈ BadPairs,
              if ∀ q ∈ p.2.2, isDefCell D q
              then singleCurrentCompWeight β M_box h0 hx D else 0 := by
        intro D hD
        rcases (singleCurrentCompWeight_nonneg β M_box h0 hx D).eq_or_lt with hzero | hpos
        · have hw0 : singleCurrentCompWeight β M_box h0 hx D = 0 := hzero.symm
          rw [hw0]
          exact Finset.sum_nonneg fun p _ => by
            by_cases hc : ∀ q ∈ p.2.2, isDefCell D q
            · rw [if_pos hc]
            · rw [if_neg hc]
        · obtain ⟨p₀, hp₀_mem, hp₀_def⟩ := hD_covered D hpos (Finset.mem_filter.mp hD).2
          calc singleCurrentCompWeight β M_box h0 hx D
              = ∑ p ∈ ({p₀} : Finset _),
                  (if ∀ q ∈ p.2.2, isDefCell D q
                   then singleCurrentCompWeight β M_box h0 hx D else 0) := by
                rw [Finset.sum_singleton, if_pos hp₀_def]
            _ ≤ ∑ p ∈ BadPairs, _ :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.singleton_subset_iff.mpr hp₀_mem)
                  fun p _ _ => by
                    by_cases hc : ∀ q ∈ p.2.2, isDefCell D q
                    · rw [if_pos hc]; exact singleCurrentCompWeight_nonneg β M_box h0 hx D
                    · rw [if_neg hc]
      generalize (cube M_box).powerset = P_set at hpt ⊢
      refine (Finset.sum_le_sum hpt).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun D hD => ?_)
        (fun D _ _ => singleCurrentCompWeight_nonneg β M_box h0 hx D)
      obtain ⟨hD1, hD2⟩ := Finset.mem_filter.mp hD
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hD1).1, hD2⟩
    have hsum_levels :
        (∑ p ∈ BadPairs, Real.exp (-(7 * (p.1 : ℝ)))) ≤
          ∑ ℓ ∈ Finset.Icc d_nat MaxLen, (54 : ℝ) ^ ℓ * Real.exp (-(7 * (ℓ : ℝ))) := by
      dsimp [BadPairs]
      refine (sum_biUnion_le_of_nonneg _ _ _ (fun _ => (Real.exp_pos _).le)).trans
        (Finset.sum_le_sum fun ℓ _ => ?_)
      refine (sum_biUnion_le_of_nonneg _ _ _ (fun _ => (Real.exp_pos _).le)).trans ?_
      have hinner : ∀ γ' ∈ cellPathsOfLen ℓ,
          (∑ p ∈ ((γ'.tail.toFinset).powerset.filter fun S =>
              γ'.Nodup ∧ ℓ + 1 - ℓ / 4 ≤ S.card ∧
              ∀ q ∈ S, supDist 0 q ≤ d_nat ∧ ¬ isNear0x q).map
              ⟨fun S => (ℓ, γ', S), fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2⟩,
            Real.exp (-(7 * (p.1 : ℝ)))) ≤
          (2 : ℝ) ^ ℓ * Real.exp (-(7 * (ℓ : ℝ))) := by
        intro γ' hγ'
        rw [Finset.sum_map]
        have hconst_eq : ∀ S ∈ (γ'.tail.toFinset).powerset.filter (fun S =>
            γ'.Nodup ∧ ℓ + 1 - ℓ / 4 ≤ S.card ∧
            ∀ q ∈ S, supDist 0 q ≤ d_nat ∧ ¬ isNear0x q),
            Real.exp (-(7 * (((⟨fun S => (ℓ, γ', S),
              fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2⟩ : Finset Site ↪ _) S).1 : ℝ))) =
            Real.exp (-(7 * (ℓ : ℝ))) := fun _ _ => rfl
        rw [Finset.sum_congr rfl hconst_eq, Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have hc1 : ((γ'.tail.toFinset).powerset.filter (fun S =>
            γ'.Nodup ∧ ℓ + 1 - ℓ / 4 ≤ S.card ∧
            ∀ q ∈ S, supDist 0 q ≤ d_nat ∧ ¬ isNear0x q)).card ≤
            (γ'.tail.toFinset).powerset.card :=
          Finset.card_filter_le _ _
        rw [Finset.card_powerset] at hc1
        -- `γ'.tail.toFinset.card ≤ γ'.tail.length ≤ ℓ`:
        have hlen_le : γ'.tail.toFinset.card ≤ ℓ := by
          refine (List.toFinset_card_le γ'.tail).trans ?_
          -- Every `γ' ∈ cellPathsOfLen ℓ` has length `ℓ + 1`:
          have hγ'_len : ∀ m : ℕ, ∀ L ∈ cellPathsOfLen m, L.length = m + 1 := by
            intro m
            induction m with
            | zero => intro L hL; simp [cellPathsOfLen] at hL; subst hL; rfl
            | succ m' ihm =>
              intro L hL
              unfold cellPathsOfLen at hL
              obtain ⟨⟨L₀, s⟩, hmem, rfl⟩ := Finset.mem_image.mp hL
              rw [List.length_append, ihm L₀ (Finset.mem_product.mp hmem).1, List.length_singleton]
          rw [List.length_tail, hγ'_len ℓ γ' hγ']
          omega
        have hc2 : ((γ'.tail.toFinset).powerset.filter _).card ≤ 2 ^ ℓ :=
          hc1.trans (Nat.pow_le_pow_right (by norm_num) hlen_le)
        exact_mod_cast hc2
      calc (∑ γ' ∈ cellPathsOfLen ℓ, _)
          ≤ ∑ _γ' ∈ cellPathsOfLen ℓ, (2 : ℝ) ^ ℓ * Real.exp (-(7 * (ℓ : ℝ))) :=
            Finset.sum_le_sum hinner
        _ = ((cellPathsOfLen ℓ).card : ℝ) * ((2 : ℝ) ^ ℓ * Real.exp (-(7 * (ℓ : ℝ)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (27 : ℝ) ^ ℓ * ((2 : ℝ) ^ ℓ * Real.exp (-(7 * (ℓ : ℝ)))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast cellPathsOfLen_card_le ℓ) (by positivity)
        _ = (54 : ℝ) ^ ℓ * Real.exp (-(7 * (ℓ : ℝ))) := by
            rw [← mul_assoc, ← mul_pow]; norm_num
    -- Bound the finite sum over `Finset.Icc d_nat MaxLen` by `htail_sum d_nat hd1`:
    let f_tail (ℓ : ℕ) : ℝ :=
      if d_nat - 1 ≤ ℓ then (54 : ℝ) ^ ℓ * Real.exp (-(7 * (ℓ : ℝ))) else 0
    have hf_summ : Summable f_tail := by
      refine Summable.of_nonneg_of_le (fun ℓ => by dsimp [f_tail]; split_ifs <;> positivity)
        (fun ℓ => ?_)
        (summable_geometric_of_lt_one (by positivity : 0 ≤ (54 : ℝ) * Real.exp (-7)) ?_)
      · dsimp [f_tail]
        split_ifs
        · rw [mul_pow, show -(7 * (ℓ : ℝ)) = (ℓ : ℝ) * (-7) by ring, Real.exp_nat_mul]
        · positivity
      · have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by
          have := Real.add_one_le_exp 1; linarith
        have h54 : (54 : ℝ) ≤ Real.exp 6 := by
          calc (54 : ℝ) ≤ 2 ^ 6 := by norm_num
            _ ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) h2_le_e 6
            _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
        calc (54 : ℝ) * Real.exp (-7)
            ≤ Real.exp 6 * Real.exp (-7) := mul_le_mul_of_nonneg_right h54 (Real.exp_pos _).le
          _ = Real.exp (-1) := by rw [← Real.exp_add]; norm_num
          _ < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
          _ = 1 := Real.exp_zero
    have hfin_le_tsum :
        (∑ ℓ ∈ Finset.Icc d_nat MaxLen, (54 : ℝ) ^ ℓ * Real.exp (-(7 * (ℓ : ℝ)))) ≤
          ∑' ℓ : ℕ, f_tail ℓ := by
      have heq_on : ∀ ℓ ∈ Finset.Icc d_nat MaxLen,
          (54 : ℝ) ^ ℓ * Real.exp (-(7 * (ℓ : ℝ))) = f_tail ℓ := by
        intro ℓ hℓ
        have hge : d_nat - 1 ≤ ℓ := by have := (Finset.mem_Icc.mp hℓ).1; omega
        exact (if_pos hge).symm
      rw [Finset.sum_congr rfl heq_on]
      exact hf_summ.sum_le_tsum (Finset.Icc d_nat MaxLen)
        (fun ℓ _ => by
          by_cases hge : d_nat - 1 ≤ ℓ
          · change 0 ≤ if d_nat - 1 ≤ ℓ then (54 : ℝ) ^ ℓ * Real.exp (-(7 * (ℓ : ℝ))) else 0
            rw [if_pos hge]; positivity
          · change 0 ≤ if d_nat - 1 ≤ ℓ then (54 : ℝ) ^ ℓ * Real.exp (-(7 * (ℓ : ℝ))) else 0
            rw [if_neg hge])
    have hd_gt : (supNorm x : ℝ) / (r : ℝ) - 1 ≤ (d_nat : ℝ) := by
      have hdiv := Nat.div_add_mod (supNorm x) r
      have hmod := Nat.mod_lt (supNorm x) hr1
      have hr_eq : (r : ℝ) * (d_nat : ℝ) + ((supNorm x % r : ℕ) : ℝ) = (supNorm x : ℝ) := by
        dsimp [d_nat]; exact_mod_cast hdiv
      have hm_lt : ((supNorm x % r : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hmod.le
      have hdiv_le := (div_le_iff₀ hr_pos).mpr
        (by linarith only [hr_eq, hm_lt] : (supNorm x : ℝ) - (r : ℝ) ≤ (d_nat : ℝ) * (r : ℝ))
      have hsub_div : ((supNorm x : ℝ) - (r : ℝ)) / (r : ℝ) = (supNorm x : ℝ) / (r : ℝ) - 1 := by
        field_simp [hr_pos.ne']
      linarith only [hdiv_le, hsub_div]
    have hexp_d : Real.exp (-(d_nat : ℝ)) ≤
        Real.exp 1 * Real.exp (-((supNorm x : ℝ) / (r : ℝ))) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hd_gt])
    calc (∑ D ∈ (cube M_box).powerset.filter (fun D => ¬ hasGoodSparse D),
            singleCurrentCompWeight β M_box h0 hx D)
        ≤ ∑ p ∈ BadPairs,
            ∑ D ∈ (cube M_box).powerset.filter (fun D => ∀ q ∈ p.2.2, isDefCell D q),
              singleCurrentCompWeight β M_box h0 hx D := hsum_bad
      _ ≤ ∑ p ∈ BadPairs, Real.exp (-(7 * (p.1 : ℝ))) := Finset.sum_le_sum hp_bound
      _ ≤ ∑ ℓ ∈ Finset.Icc d_nat MaxLen, (54 : ℝ) ^ ℓ * Real.exp (-(7 * (ℓ : ℝ))) := hsum_levels
      _ ≤ ∑' ℓ : ℕ, f_tail ℓ := hfin_le_tsum
      _ ≤ C_tail * Real.exp (-(d_nat : ℝ)) := htail_sum d_nat hd1
      _ ≤ C_tail * (Real.exp 1 * Real.exp (-((supNorm x : ℝ) / (r : ℝ)))) :=
          mul_le_mul_of_nonneg_left hexp_d hC_tail.le
      _ = (C_tail * Real.exp 1) * Real.exp (-(1 * ((supNorm x : ℝ) / (r : ℝ)))) := by
          rw [one_mul, mul_assoc]

/-! #### Helpers for Proposition B.6 (`cap:gap`): Finite-Box Integrals & Compact Simplex Minimizers -/

private lemma integral_boxLaw_eq (β : ℝ) (Λ : Finset Site) (g : Site → ℝ)
    (G : (Site → Bool) → ℝ) :
    (∫ σ, G σ ∂(boxLaw β Λ g : Measure (Site → Bool))) = boxExpect β Λ g G := by
  change ∫ σ, G σ ∂(∑ τ : Λ → Bool,
    ENNReal.ofReal (weight (fun u v : Λ => coupling β u v) (fun u : Λ => g u) τ /
      partitionFn (fun u v : Λ => coupling β u v) (fun u : Λ => g u)) •
    Measure.dirac (extend Λ τ)) = _
  have hZ := partitionFn_pos (fun u v : Λ => coupling β u v) (fun u : Λ => g u)
  rw [integral_finsetSum_measure]
  · simp_rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal
      (div_nonneg (weight_pos _ _ _).le hZ.le), smul_eq_mul, div_mul_eq_mul_div,
      ← Finset.sum_div]
    rfl
  · intro τ _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private lemma integral_plusBoxLaw_eq (β : ℝ) (Λ : Finset Site) (G : (Site → Bool) → ℝ) :
    (∫ σ, G σ ∂(plusBoxLaw β Λ 0 : Measure (Site → Bool))) = plusBoxExpect β Λ G := by
  unfold plusBoxLaw plusBoxExpect
  rw [integral_boxLaw_eq]
  have h0 : (fun v : Site => (0 : Site → ℝ) v + boundaryField β Λ (fun _ => 1) v) =
      boundaryField β Λ (fun _ => 1) := funext fun v => zero_add _
  rw [h0]

private lemma plusBoxExpect_const (β : ℝ) (Λ : Finset Site) (c : ℝ) :
    plusBoxExpect β Λ (fun _ => c) = c :=
  gibbsMean_const _ _ c

private lemma sum_coe_finset (Λ : Finset Site) (f : Site → ℝ) :
    (∑ u : Λ, f u.1) = ∑ y ∈ Λ, f y :=
  Finset.sum_coe_sort Λ f

private lemma continuous_spin_at (y : Site) : Continuous (fun σ : Site → Bool => spin (σ y)) :=
  (continuous_of_discreteTopology (f := spin)).comp (continuous_apply y)

private lemma abs_spin_eq_one (b : Bool) : |spin b| = 1 := by
  cases b <;> norm_num [spin]

private lemma plusExpect_spin_eq_spontMag {β : ℝ}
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

private lemma boxSubFiniteGraph_J_eq_coupling {β : ℝ} (hβ : 0 ≤ β) (M_box : ℕ)
    (a b : cube M_box) :
    (boxSubFiniteGraph M_box (fun _ => max β 0) (fun _ => le_max_right _ _)).J a b =
      coupling β a.1 b.1 := by
  unfold boxSubFiniteGraph coupling
  dsimp only
  rw [max_eq_left hβ]
  by_cases hadj : Adjacent a.1 b.1
  · rw [if_pos hadj]
    rcases (adjacent_iff_exists_dir a.1 b.1).mp hadj with ⟨d₀, hdir | hdir⟩
    · have hp : (a.1 + (Pi.single d₀ (1 : ℤ) : Site)) ∈ cube M_box := by
        rw [← hdir]; exact b.2
      let e₀ : BoxEdge M_box := ⟨(a, d₀), hp⟩
      have he₀_cond : ((boxEdgeGraph 0 M_box).u e₀ = a ∧ (boxEdgeGraph 0 M_box).v e₀ = b) ∨
          ((boxEdgeGraph 0 M_box).u e₀ = b ∧ (boxEdgeGraph 0 M_box).v e₀ = a) :=
        Or.inl ⟨rfl, Subtype.ext hdir.symm⟩
      rw [Finset.sum_eq_single e₀]
      · exact ite_true_any he₀_cond _ _
      · intro e _ he_ne
        refine ite_false_any (fun hcond => he_ne ?_) _ _
        rcases hcond with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · apply Subtype.ext; apply Prod.ext
          · exact hu
          · have h1 : a.1 + (Pi.single e.1.2 (1 : ℤ) : Site) = b.1 := by
              rw [← hu]; exact congrArg Subtype.val hv
            rw [hdir] at h1
            by_contra hne_d
            have hne_d0 : e.1.2 ≠ d₀ := hne_d
            have hval := congrFun h1 e.1.2
            simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne_d0] at hval
            omega
        · exfalso
          have h1 : b.1 + (Pi.single e.1.2 (1 : ℤ) : Site) = a.1 := by
            rw [← hu]; exact congrArg Subtype.val hv
          have hs1 : ∑ i : Fin 3, (b.1 i - a.1 i) = 1 := by
            rw [hdir]; fin_cases d₀ <;> simp
          have hs2 : ∑ i : Fin 3, (b.1 i - a.1 i) = -1 := by
            generalize e.1.2 = d₁ at h1
            rw [← h1]; fin_cases d₁ <;> simp
          omega
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · have hp : (b.1 + (Pi.single d₀ (1 : ℤ) : Site)) ∈ cube M_box := by
        rw [← hdir]; exact a.2
      let e₀ : BoxEdge M_box := ⟨(b, d₀), hp⟩
      have he₀_cond : ((boxEdgeGraph 0 M_box).u e₀ = a ∧ (boxEdgeGraph 0 M_box).v e₀ = b) ∨
          ((boxEdgeGraph 0 M_box).u e₀ = b ∧ (boxEdgeGraph 0 M_box).v e₀ = a) :=
        Or.inr ⟨rfl, Subtype.ext hdir.symm⟩
      rw [Finset.sum_eq_single e₀]
      · exact ite_true_any he₀_cond _ _
      · intro e _ he_ne
        refine ite_false_any (fun hcond => he_ne ?_) _ _
        rcases hcond with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exfalso
          have h1 : a.1 + (Pi.single e.1.2 (1 : ℤ) : Site) = b.1 := by
            rw [← hu]; exact congrArg Subtype.val hv
          have hs1 : ∑ i : Fin 3, (a.1 i - b.1 i) = 1 := by
            rw [hdir]; fin_cases d₀ <;> simp
          have hs2 : ∑ i : Fin 3, (a.1 i - b.1 i) = -1 := by
            generalize e.1.2 = d₁ at h1
            rw [← h1]; fin_cases d₁ <;> simp
          omega
        · apply Subtype.ext; apply Prod.ext
          · exact hu
          · have h1 : b.1 + (Pi.single e.1.2 (1 : ℤ) : Site) = a.1 := by
              rw [← hu]; exact congrArg Subtype.val hv
            rw [hdir] at h1
            by_contra hne_d
            have hne_d0 : e.1.2 ≠ d₀ := hne_d
            have hval := congrFun h1 e.1.2
            simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne_d0] at hval
            omega
      · intro habs; exact absurd (Finset.mem_univ _) habs
  · rw [if_neg hadj]
    refine Finset.sum_eq_zero fun e _ => ite_false_any ?_ _ _
    rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · have := adjacent_of_boxEdge M_box e
      rw [hu, hv] at this; exact hadj this
    · have := adjacent_of_boxEdge M_box e
      rw [hu, hv] at this
      have hsym : Adjacent a.1 b.1 := by
        unfold Adjacent at this ⊢
        exact Eq.trans (Finset.sum_congr rfl fun i _ => abs_sub_comm _ _) this
      exact hadj hsym

private lemma abstract_pair_eq_boxExpect {β : ℝ} (Λ : Finset Site) (F : FiniteGraph Λ)
    (hJ : ∀ u v : Λ, F.J u v = coupling β u.1 v.1) (y w : Λ) :
    F.pair y w = boxExpect β Λ 0 (fun σ => spin (σ y.1) * spin (σ w.1)) := by
  rw [boxExpect_zero_eq_div]
  unfold FiniteGraph.pair FiniteGraph.expect gibbsMean partitionFn weight
  have hFJ : F.J = (fun u v : Λ => coupling β u.1 v.1) := funext fun u => funext fun v => hJ u v
  rw [hFJ]
  congr 1
  refine sum_univ_congr_fintype _ _ fun σ => ?_
  congr 1
  have hy : extend Λ σ y.1 = σ y := by unfold extend; exact dite_true_any y.2 _ _
  have hw : extend Λ σ w.1 = σ w := by unfold extend; exact dite_true_any w.2 _ _
  rw [hy, hw]

/-- Compact simplex energy minimization: on any nonempty finite `T : Finset Site`, there exists
a probability weight `π_T` supported on `T` minimizing `∑_{y, w ∈ T} π y * π w * plusPair β y w`. -/
private lemma exists_min_energy_prob (β : ℝ) (T : Finset Site) (hT : T.Nonempty) :
    ∃ π_T : Site → ℝ,
      (∀ y, 0 ≤ π_T y) ∧
      (∀ y, y ∉ T → π_T y = 0) ∧
      (∑ y ∈ T, π_T y = 1) ∧
      ∀ π : Site → ℝ,
        (∀ y, 0 ≤ π y) →
        (∀ y, y ∉ T → π y = 0) →
        (∑ y ∈ T, π y = 1) →
        (∑ y ∈ T, ∑ w ∈ T, π_T y * π_T w * plusPair β y w) ≤
          (∑ y ∈ T, ∑ w ∈ T, π y * π w * plusPair β y w) := by
  let K_T : Set (↥T → ℝ) :=
    (Set.univ.pi fun _ : ↥T => Set.Icc (0 : ℝ) 1) ∩ {p : ↥T → ℝ | ∑ y : ↥T, p y = 1}
  have hK_compact : IsCompact K_T := by
    refine (isCompact_univ_pi fun _ : ↥T => isCompact_Icc).inter_right ?_
    exact isClosed_singleton.preimage (continuous_finset_sum _ fun y _ => continuous_apply y)
  obtain ⟨y₀, hy₀⟩ := hT
  let p₀ : ↥T → ℝ := fun y => if y.1 = y₀ then 1 else 0
  have hp₀_mem : p₀ ∈ K_T := by
    refine ⟨fun y _ => ?_, ?_⟩
    · dsimp [p₀]; split_ifs <;> norm_num
    · dsimp [p₀]
      rw [Finset.sum_eq_single ⟨y₀, hy₀⟩]
      · simp
      · intro y _ hy; exact if_neg fun hval => hy (Subtype.ext hval)
      · intro habs; exact absurd (Finset.mem_univ _) habs
  let Q_T (p : ↥T → ℝ) : ℝ := ∑ y : ↥T, ∑ w : ↥T, p y * p w * plusPair β y.1 w.1
  have hQ_cont : Continuous Q_T :=
    continuous_finset_sum _ fun y _ =>
      continuous_finset_sum _ fun w _ =>
        ((continuous_apply y).mul (continuous_apply w)).mul continuous_const
  obtain ⟨p_min, hp_mem, hp_min⟩ := hK_compact.exists_isMinOn ⟨p₀, hp₀_mem⟩ hQ_cont.continuousOn
  let π_T : Site → ℝ := fun y => if hy : y ∈ T then p_min ⟨y, hy⟩ else 0
  have hsum_coe : ∀ (f : Site → ℝ),
      (∑ y : ↥T, f y.1) = ∑ y ∈ T, f y := fun f => Finset.sum_coe_sort T f
  refine ⟨π_T, fun y => ?_, fun y hy => dif_neg hy, ?_, fun π hπ_nn _ hπ_sum => ?_⟩
  · dsimp [π_T]
    by_cases hy : y ∈ T
    · rw [dif_pos hy]; exact (hp_mem.1 ⟨y, hy⟩ (Set.mem_univ _)).1
    · rw [dif_neg hy]
  · rw [← hsum_coe]
    have heq : (fun y : ↥T => π_T y.1) = p_min := funext fun y => dif_pos y.2
    rw [heq]; exact hp_mem.2
  · let p : ↥T → ℝ := fun y => π y.1
    have hp_in_K : p ∈ K_T := by
      refine ⟨fun y _ => ⟨hπ_nn y.1, ?_⟩, ?_⟩
      · have hle : π y.1 ≤ ∑ w ∈ T, π w :=
          Finset.single_le_sum (fun w _ => hπ_nn w) y.2
        linarith only [hle, hπ_sum]
      · change ∑ y : ↥T, π y.1 = 1
        rw [hsum_coe]; exact hπ_sum
    have hmin_le : Q_T p_min ≤ Q_T p := hp_min hp_in_K
    have hQ_pmin : Q_T p_min = ∑ y ∈ T, ∑ w ∈ T, π_T y * π_T w * plusPair β y w := by
      dsimp only [Q_T]
      have hp_eq : ∀ y : ↥T, p_min y = π_T y.1 := fun y =>
        (dite_true_any y.2 (fun hy => p_min ⟨y.1, hy⟩) (fun _ => 0)).symm
      simp_rw [hp_eq]
      have houter := hsum_coe (fun y => ∑ w : ↥T, π_T y * π_T w.1 * plusPair β y w.1)
      rw [houter]
      exact Finset.sum_congr rfl fun y _ => hsum_coe (fun w => π_T y * π_T w * plusPair β y w)
    have hQ_p : Q_T p = ∑ y ∈ T, ∑ w ∈ T, π y * π w * plusPair β y w := by
      dsimp only [Q_T, p]
      have houter := hsum_coe (fun y => ∑ w : ↥T, π y * π w.1 * plusPair β y w.1)
      rw [houter]
      exact Finset.sum_congr rfl fun y _ => hsum_coe (fun w => π y * π w * plusPair β y w)
    linarith only [hmin_le, hQ_pmin, hQ_p]

set_option maxHeartbeats 1200000 in
/-- **Target 1 — Proposition B.6 (`cap:gap`, public v3):**
Uses the extra hypotheses in CapacityInputs as well as Stage1PublishedInputs
and Lemma B.1. -/
theorem prop_B_6_cap_gap {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hLemB1 : LemB1MeetSeveral)
    (hColl : OrderedA3Therm56Collapsed δ)
    (hB2 : CapacityInputs δ) :
    ∃ c₁ C₀ c₂ C_gap c_gap : ℝ, ∃ r₀ : ℕ,
      0 < c₁ ∧ 0 < C₀ ∧ 0 < c₂ ∧ 0 < C_gap ∧ 0 < c_gap ∧ 1 ≤ r₀ ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        ∀ (r : ℕ), r₀ ≤ r → (r : ℝ) ≤ c₁ * (firstExcessScale β δ : ℝ) →
        ∀ (H u c₅ C' : ℝ), 1 ≤ H → 0 ≤ u → 0 < c₅ → c₅ ≤ 1 → 1 ≤ C' →
          TiltGapAssembly.HasSparseTiltDecay β r H C₀ c₂ u c₅ C' →
          ∀ x : Site,
            0 ≤ truncPair β 0 x ∧
            truncPair β 0 x ≤
              C_gap * C' * Real.exp (-(c_gap * c₅ / H * ((supNorm x : ℝ) / (r : ℝ)))) := by
  obtain ⟨c₁, C₀, c₂, C₀_err, c₀_err, c_sp, C_sp, r₀,
    hc₁, hC₀, hc₂, hC₀_err, hc₀_err, hc_sp, hC_sp, hr₀, hB5_ev⟩ :=
    lem_B_5_cap_many h hLemB1 hColl hB2
  obtain ⟨C_gap, c_gap, hC_gap, hc_gap, hcov_decay⟩ :=
    AppBCapacityChain.prop_B_6_cov_decay hC₀_err hc₀_err hc_sp hC_sp
  refine ⟨c₁, C₀, c₂, C_gap, c_gap, r₀,
    hc₁, hC₀, hc₂, hC_gap, hc_gap, (by omega : 1 ≤ r₀), ?_⟩
  filter_upwards [hB5_ev, hB2.huang_14_1_9_2_bhattacharyya,
    h.upstream.plus_state_exists, h.upstream.free_state_exists,
    h.upstream.pair_eq_free, h.upstream.plus_state_trans_inv,
    h.upstream.truncPair_nonneg] with
    β ⟨hβ_nn, hB5_β⟩ hHuangBhatt hplus_lim hfree_lim hpair_free hplus_trans htrunc_nn
  intro r hr_ge hr_le H u c₅ C' hH hu hc₅_pos hc₅_le1 hC' hTilt x
  refine ⟨htrunc_nn 0 x, ?_⟩
  have hr1 : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hAr_pos : 0 < criticalA r := h.critical.criticalA_pos r
  -- Fixed finite spatial regions `Λ₀` and `U₀` depending ONLY on `x` and `r`:
  let Λ₀ : Finset Site := closedCube 0 (supNorm x)
  let U₀ : Finset Site := closedCube 0 (supNorm x + 4 * r)
  -- For every nonempty `T ⊆ U₀`, choose an optimal probability `π_opt T` independent of `M_box`:
  let π_opt (T : Finset Site) : Site → ℝ :=
    if hT : T.Nonempty then (exists_min_energy_prob β T hT).choose else fun _ => 0
  have hπ_opt_spec : ∀ (T : Finset Site) (hT : T.Nonempty),
      (∀ y, 0 ≤ π_opt T y) ∧
      (∀ y, y ∉ T → π_opt T y = 0) ∧
      (∑ y ∈ T, π_opt T y = 1) ∧
      (∀ π : Site → ℝ,
        (∀ y, 0 ≤ π y) → (∀ y, y ∉ T → π y = 0) → (∑ y ∈ T, π y = 1) →
        (∑ y ∈ T, ∑ w ∈ T, π_opt T y * π_opt T w * plusPair β y w) ≤
          (∑ y ∈ T, ∑ w ∈ T, π y * π w * plusPair β y w)) := by
    intro T hT
    have heq : π_opt T = (exists_min_energy_prob β T hT).choose := dif_pos hT
    rw [heq]
    exact (exists_min_energy_prob β T hT).choose_spec
  -- 1. Uniform convergence of `boxExpect β (cube M_box) 0 (spin y * spin w) → plusPair β y w` on `U₀ × U₀`:
  let ε_pair : ℝ := (1 / (2 * c₂)) * criticalA r
  have hε_pair_pos : 0 < ε_pair := by dsimp [ε_pair]; positivity
  have hpair_tendsto : ∀ yw : Site × Site,
      Tendsto (fun M_box : ℕ =>
        boxExpect β (cube M_box) 0 (fun σ => spin (σ yw.1) * spin (σ yw.2)))
        atTop (𝓝 (plusPair β yw.1 yw.2)) := by
    intro yw
    have hcont : Continuous (fun σ : Site → Bool => spin (σ yw.1) * spin (σ yw.2)) :=
      (continuous_spin_at yw.1).mul (continuous_spin_at yw.2)
    have hbdd : ∀ σ : Site → Bool, |spin (σ yw.1) * spin (σ yw.2)| ≤ 1 := fun σ => by
      rw [abs_mul, abs_spin_eq_one, abs_spin_eq_one, mul_one]
    have ht := tendsto_integral_of_bounded hfree_lim hcont hbdd
    simp_rw [integral_boxLaw_eq] at ht
    have hprod2 : (fun σ : Site → Bool => ∏ i : Fin 2, spin (σ (![yw.1, yw.2] i))) =
        (fun σ : Site → Bool => spin (σ yw.1) * spin (σ yw.2)) := by
      funext σ; simp [Fin.prod_univ_two]
    have hlim_eq : stateCorr β 2 ![yw.1, yw.2] =
        ∫ σ, spin (σ yw.1) * spin (σ yw.2) ∂(fieldState β 0 : Measure (Site → Bool)) := by
      unfold stateCorr
      simp_rw [hprod2]
      exact ht.limUnder_eq
    rw [hpair_free yw.1 yw.2, hlim_eq]
    exact ht
  have hev_pair : ∀ᶠ M_box : ℕ in atTop,
      ∀ y ∈ U₀, ∀ w ∈ U₀,
        |plusPair β y w -
          boxExpect β (cube M_box) 0 (fun σ => spin (σ y) * spin (σ w))| ≤ ε_pair := by
    have hall : ∀ yw ∈ U₀ ×ˢ U₀, ∀ᶠ M_box : ℕ in atTop,
        |plusPair β yw.1 yw.2 -
          boxExpect β (cube M_box) 0 (fun σ => spin (σ yw.1) * spin (σ yw.2))| ≤ ε_pair := by
      intro yw hyw
      have ht := Metric.tendsto_nhds.mp (hpair_tendsto yw) ε_pair hε_pair_pos
      filter_upwards [ht] with M_box hM
      rw [Real.dist_eq, abs_sub_comm] at hM
      exact hM.le
    rw [← Filter.eventually_all_finset (U₀ ×ˢ U₀)] at hall
    filter_upwards [hall] with M_box hM y hy w hw
    exact hM (y, w) (Finset.mem_product.mpr ⟨hy, hw⟩)
  -- 2. Finite catalog of candidate sparse configurations `(Z_set, T_map)` on `Λ₀`:
  -- Every sparse family `z : Fin n → Site` in `Λ₀` is injective (`H * r ≥ 1`), so its image `Z_set`
  -- is a subset of `Λ₀` of cardinality `n`, and for each `w ∈ Z_set`, `T_map w ⊆ closedCube w (4 * r) ⊆ U₀`!
  let Catalog : Finset (Finset Site × (↥Λ₀ → Finset Site)) :=
    Λ₀.powerset ×ˢ (Fintype.piFinset fun _ : ↥Λ₀ => U₀.powerset)
  let isValidCat (cat : Finset Site × (↥Λ₀ → Finset Site)) : Prop :=
    let n := cat.1.card
    let eZ : Fin n ≃ ↥cat.1 := cat.1.equivFin.symm
    let z (i : Fin n) : Site := (eZ i).1
    cat.1 ⊆ Λ₀ ∧
    IsSparseFamily r H C₀ z ∧
    ((c_sp / H) * ((supNorm x : ℝ) / (r : ℝ)) - C_sp ≤ (n : ℝ)) ∧
    ∀ (i : Fin n) (hz : z i ∈ Λ₀),
      let T_i := cat.2 ⟨z i, hz⟩
      T_i.Nonempty ∧
      T_i ⊆ closedCube (z i) (4 * r) ∧
      (∑ y ∈ closedCube (z i) (4 * r), ∑ w ∈ closedCube (z i) (4 * r),
        π_opt T_i y * π_opt T_i w * plusPair β y w ≤ (2 / c₂) * criticalA r)
  let obsOfCat (cat : Finset Site × (↥Λ₀ → Finset Site)) : (Site → Bool) → ℝ := fun σ =>
    Real.exp (-(u * ∑ w ∈ cat.1.attach,
      if hw : w.1 ∈ Λ₀ then
        ∑ y ∈ closedCube w.1 (4 * r), π_opt (cat.2 ⟨w.1, hw⟩) y * spin (σ y)
      else 0))
  have hcat_plus_le : ∀ cat ∈ Catalog, isValidCat cat →
      plusExpect β (obsOfCat cat) ≤ C' * Real.exp (-(c₅ * (cat.1.card : ℝ))) := by
    intro cat _ ⟨hsub_Λ, hsp_z, _, hT_i_ok⟩
    let n := cat.1.card
    let eZ : Fin n ≃ ↥cat.1 := cat.1.equivFin.symm
    let z (i : Fin n) : Site := (eZ i).1
    let π_fam (i : Fin n) : Site → ℝ := π_opt (cat.2 ⟨z i, hsub_Λ (eZ i).2⟩)
    have hπ_adm : ∀ i : Fin n,
        (∀ y : Site, 0 ≤ π_fam i y) ∧
        (∀ y : Site, y ∉ closedCube (z i) (4 * r) → π_fam i y = 0) ∧
        (∑ y ∈ closedCube (z i) (4 * r), π_fam i y = 1) ∧
        (∑ y ∈ closedCube (z i) (4 * r), ∑ w ∈ closedCube (z i) (4 * r),
          π_fam i y * π_fam i w * plusPair β y w ≤ (2 / c₂) * criticalA r) := by
      intro i
      obtain ⟨hTi_ne, hTi_sub, hTi_en⟩ := hT_i_ok i (hsub_Λ (eZ i).2)
      obtain ⟨hnn, hsupp, hsum1, _⟩ := hπ_opt_spec _ hTi_ne
      refine ⟨hnn, fun y hy => hsupp y (fun hmem => hy (hTi_sub hmem)), ?_, hTi_en⟩
      rw [← Finset.sum_subset hTi_sub (fun y _ hy => hsupp y hy)]
      exact hsum1
    have htilt_app := hTilt n z π_fam hsp_z hπ_adm
    have hobs_eq : obsOfCat cat = (fun σ =>
        Real.exp (-(u * ∑ i : Fin n, ∑ y ∈ closedCube (z i) (4 * r),
          π_fam i y * spin (σ y)))) := by
      funext σ
      dsimp only [obsOfCat, π_fam, z]
      congr 2
      congr 1
      symm
      refine Fintype.sum_equiv eZ _ _ fun i => ?_
      have hw : (eZ i).1 ∈ Λ₀ := hsub_Λ (eZ i).2
      simp only [dif_pos hw]
    rwa [hobs_eq]
  have hev_cat : ∀ᶠ M_box : ℕ in atTop,
      ∀ cat ∈ Catalog, isValidCat cat →
        plusBoxExpect β (cube M_box) (obsOfCat cat) ≤
          2 * C' * Real.exp (-(c₅ * ((c_sp / H) * ((supNorm x : ℝ) / (r : ℝ)) - C_sp))) := by
    have hall : ∀ cat ∈ Catalog, ∀ᶠ M_box : ℕ in atTop,
        isValidCat cat →
          plusBoxExpect β (cube M_box) (obsOfCat cat) ≤
            2 * C' * Real.exp (-(c₅ * ((c_sp / H) * ((supNorm x : ℝ) / (r : ℝ)) - C_sp))) := by
      intro cat _
      by_cases hval : isValidCat cat
      · have hcont : Continuous (obsOfCat cat) := by
          dsimp [obsOfCat]
          refine Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul ?_))
          refine continuous_finset_sum _ fun w _ => ?_
          by_cases hw : w.1 ∈ Λ₀
          · simp only [dif_pos hw]
            exact continuous_finset_sum _ fun y _ =>
              continuous_const.mul (continuous_spin_at y)
          · simp only [dif_neg hw]; exact continuous_const
        let B_bound : ℝ := Real.exp (u * (cat.1.attach.card : ℝ) * (U₀.card + (closedCube 0 (4 * r)).card : ℝ))
        have hbdd : ∀ σ : Site → Bool, |obsOfCat cat σ| ≤
            Real.exp (u * ∑ w ∈ cat.1.attach,
              if hw : w.1 ∈ Λ₀ then ∑ y ∈ closedCube w.1 (4 * r), |π_opt (cat.2 ⟨w.1, hw⟩) y| else 0) := by
          intro σ
          dsimp [obsOfCat]
          rw [abs_of_pos (Real.exp_pos _)]
          refine Real.exp_le_exp.mpr ?_
          have h1 : -(u * ∑ w ∈ cat.1.attach,
              if hw : w.1 ∈ Λ₀ then ∑ y ∈ closedCube w.1 (4 * r), π_opt (cat.2 ⟨w.1, hw⟩) y * spin (σ y) else 0) ≤
              |u * ∑ w ∈ cat.1.attach,
                if hw : w.1 ∈ Λ₀ then ∑ y ∈ closedCube w.1 (4 * r), π_opt (cat.2 ⟨w.1, hw⟩) y * spin (σ y) else 0| :=
            neg_le_abs _
          refine h1.trans ?_
          rw [abs_mul, abs_of_nonneg hu]
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun w _ => ?_)) hu
          by_cases hw : w.1 ∈ Λ₀
          · simp only [dif_pos hw]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
            rw [abs_mul, abs_spin_eq_one, mul_one]
          · simp [dif_neg hw]
        have ht := tendsto_integral_of_bounded hplus_lim hcont hbdd
        simp_rw [integral_plusBoxLaw_eq] at ht
        have hlim_le := hcat_plus_le cat (by assumption) hval
        have hn_ge := hval.2.2.1
        have hexp_n : Real.exp (-(c₅ * (cat.1.card : ℝ))) ≤
            Real.exp (-(c₅ * ((c_sp / H) * ((supNorm x : ℝ) / (r : ℝ)) - C_sp))) :=
          Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hn_ge hc₅_pos.le))
        have htarget_pos : 0 < C' * Real.exp (-(c₅ * ((c_sp / H) * ((supNorm x : ℝ) / (r : ℝ)) - C_sp))) :=
          mul_pos (lt_of_lt_of_le zero_lt_one hC') (Real.exp_pos _)
        have hlt_2 : plusExpect β (obsOfCat cat) <
            2 * C' * Real.exp (-(c₅ * ((c_sp / H) * ((supNorm x : ℝ) / (r : ℝ)) - C_sp))) := by
          have h1 : C' * Real.exp (-(c₅ * (cat.1.card : ℝ))) ≤
              C' * Real.exp (-(c₅ * ((c_sp / H) * ((supNorm x : ℝ) / (r : ℝ)) - C_sp))) :=
            mul_le_mul_of_nonneg_left hexp_n (zero_le_one.trans hC')
          linarith only [hlim_le, h1, htarget_pos]
        filter_upwards [ht.eventually (gt_mem_nhds hlt_2)] with M_box hM _
        exact hM.le
      · exact Eventually.of_forall fun _ h => absurd h hval
    rw [← Filter.eventually_all_finset Catalog] at hall
    exact hall
  -- 3. `plusBoxCov β (cube M_box) 0 x → truncPair β 0 x` as `M_box → ∞`:
  have hcov_tendsto :
      Tendsto (fun M_box : ℕ => plusBoxCov β (cube M_box) 0 x)
        atTop (𝓝 (truncPair β 0 x)) := by
    have ht0x : Tendsto (fun M_box : ℕ =>
        plusBoxExpect β (cube M_box) (fun σ => spin (σ 0) * spin (σ x)))
        atTop (𝓝 (plusPair β 0 x)) := by
      have ht := tendsto_integral_of_bounded hplus_lim
        ((continuous_spin_at 0).mul (continuous_spin_at x))
        (fun σ => by dsimp only [Pi.mul_apply]; rw [abs_mul, abs_spin_eq_one, abs_spin_eq_one, mul_one])
      simp_rw [integral_plusBoxLaw_eq] at ht
      exact ht
    have ht0 : Tendsto (fun M_box : ℕ =>
        plusBoxExpect β (cube M_box) (fun σ => spin (σ 0)))
        atTop (𝓝 (spontMag β)) := by
      have ht := tendsto_integral_of_bounded hplus_lim (continuous_spin_at 0)
        (fun σ => (abs_spin_eq_one _).le)
      simp_rw [integral_plusBoxLaw_eq] at ht
      exact ht
    have htx : Tendsto (fun M_box : ℕ =>
        plusBoxExpect β (cube M_box) (fun σ => spin (σ x)))
        atTop (𝓝 (spontMag β)) := by
      have ht := tendsto_integral_of_bounded hplus_lim (continuous_spin_at x)
        (fun σ => (abs_spin_eq_one _).le)
      simp_rw [integral_plusBoxLaw_eq] at ht
      have hmx : ∫ σ, spin (σ x) ∂(plusState β : Measure (Site → Bool)) = spontMag β :=
        plusExpect_spin_eq_spontMag hplus_trans x
      rwa [hmx] at ht
    unfold plusBoxCov truncPair
    rw [sq]
    exact ht0x.sub (ht0.mul htx)
  -- 4. Combine for all `M_box ≥ supNorm x + 4 * r`, then pass `M_box → ∞` via `le_of_tendsto`:
  have hev_box : ∀ᶠ M_box : ℕ in atTop, supNorm x + 4 * r ≤ M_box :=
    Filter.eventually_atTop.mpr ⟨supNorm x + 4 * r, fun _ h => h⟩
  refine le_of_tendsto hcov_tendsto ?_
  have hev_adm := AppBB10.eventually_admissible β (AppBB10.ordFirstExcessScale β (δ / 8))
    (closedCube 0 (supNorm x + 20 * r)) hpair_tendsto
  filter_upwards [hev_box, hev_pair, hev_cat, hev_adm] with M_box hM_ge hpair_M hcat_M hadm
  have hU0_sub : U₀ ⊆ cube M_box := by
    have h0_eq : cube M_box = closedCube 0 M_box := by unfold cube closedCube; simp
    have h00 : supDist (0 : Site) 0 = 0 := by simp [supDist, supNorm]
    rw [h0_eq]
    exact closedCube_subset_closedCube (by rw [h00]; omega)
  have h0_in : (0 : Site) ∈ cube M_box :=
    hU0_sub ((mem_closedCube_iff_supDist 0 0 _).mpr (by simp [supDist, supNorm]))
  have hx_in : x ∈ cube M_box :=
    hU0_sub ((mem_closedCube_iff_supDist 0 x _).mpr (by
      have : supDist x 0 = supNorm x := by simp [supDist]
      omega))
  let F_box := boxSubFiniteGraph M_box (fun _ => max β 0) (fun _ => le_max_right _ _)
  let hasGoodSparse (D : Finset Site) : Prop :=
    ∃ (n : ℕ) (z : Fin n → Site),
      IsSparseFamily r H C₀ z ∧
      ((c_sp / H) * ((supNorm x : ℝ) / (r : ℝ)) - C_sp ≤ (n : ℝ)) ∧
      (∀ i : Fin n, z i ∈ closedCube 0 (supNorm x) ∧
        (D ∩ closedCube (z i) (4 * r)).Nonempty ∧
        ∃ π : Site → ℝ,
          (∀ w, 0 ≤ π w) ∧
          (∀ w, w ∉ D ∩ closedCube (z i) (4 * r) → π w = 0) ∧
          (∑ w ∈ D ∩ closedCube (z i) (4 * r), π w = 1) ∧
          F_box.pairMeasure (fun w => π w.1) (fun w => π w.1) ≤ (1 / c₂) * criticalA r)
  have hB5_app : (∑ D ∈ (cube M_box).powerset.filter (fun D => ¬ hasGoodSparse D),
      singleCurrentCompWeight β M_box h0_in hx_in D) ≤
      C₀_err * Real.exp (-(c₀_err * ((supNorm x : ℝ) / (r : ℝ)))) :=
    hB5_β M_box r H x h0_in hx_in hr_ge hr_le hH hU0_sub hadm
  -- Construct `b_D` for `hHuang_M`:
  let catOfGood (D : Finset Site) (hgood : hasGoodSparse D) :
      Finset Site × (↥Λ₀ → Finset Site) :=
    let n := hgood.choose
    let z := hgood.choose_spec.choose
    (Finset.univ.image z, fun w => D ∩ closedCube w.1 (4 * r))
  let b_D (D : Finset Site) (v : Site) : ℝ :=
    if hgood : hasGoodSparse D then
      let cat := catOfGood D hgood
      u * ∑ w ∈ cat.1.attach,
        if hw : w.1 ∈ Λ₀ then
          if v ∈ closedCube w.1 (4 * r) then π_opt (cat.2 ⟨w.1, hw⟩) v else 0
        else 0
    else 0
  have hb_nn : ∀ D v, 0 ≤ b_D D v := by
    intro D v
    dsimp only [b_D]
    by_cases hgood : hasGoodSparse D
    · rw [dite_true_any hgood]
      refine mul_nonneg hu (Finset.sum_nonneg fun w _ => ?_)
      by_cases hw : w.1 ∈ Λ₀
      · rw [dite_true_any hw]
        by_cases hvc : v ∈ closedCube w.1 (4 * r)
        · rw [ite_true_any hvc]
          exact (lt_or_eq_of_le (by
            by_cases hne : ((catOfGood D hgood).2 ⟨w.1, hw⟩).Nonempty
            · exact (hπ_opt_spec _ hne).1 v
            · dsimp only [π_opt]; rw [dite_false_any hne])).elim le_of_lt le_of_eq
        · rw [ite_false_any hvc]
      · rw [dite_false_any hw]
    · rw [dite_false_any hgood]
  have hb_supp : ∀ D v, v ∉ D → b_D D v = 0 := by
    intro D v hvD
    dsimp only [b_D]
    by_cases hgood : hasGoodSparse D
    · rw [dite_true_any hgood]
      suffices h0 : (∑ w ∈ (catOfGood D hgood).1.attach,
          if hw : w.1 ∈ Λ₀ then
            if v ∈ closedCube w.1 (4 * r) then
              π_opt ((catOfGood D hgood).2 ⟨w.1, hw⟩) v
            else 0
          else 0) = 0 by rw [h0, mul_zero]
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases hw : w.1 ∈ Λ₀
      · rw [dite_true_any hw]
        by_cases hvc : v ∈ closedCube w.1 (4 * r)
        · rw [ite_true_any hvc]
          by_cases hne : ((catOfGood D hgood).2 ⟨w.1, hw⟩).Nonempty
          · exact (hπ_opt_spec _ hne).2.1 v (fun hmem => hvD (Finset.mem_inter.mp hmem).1)
          · dsimp only [π_opt]; rw [dite_false_any hne]
        · exact ite_false_any hvc _ _
      · exact dite_false_any hw _ _
    · exact dite_false_any hgood _ _
  have hHuang_app : plusBoxCov β (cube M_box) 0 x ≤
      ∑ D ∈ (cube M_box).powerset,
        singleCurrentCompWeight β M_box h0_in hx_in D *
          plusBoxExpect β (cube M_box)
            (fun σ => Real.exp (-(∑ v ∈ D, b_D D v * spin (σ v)))) :=
    (hHuangBhatt x M_box h0_in hx_in).trans
      (Finset.sum_le_sum fun D hD =>
        mul_le_mul_of_nonneg_left
          (bhattacharyya_le_plusBoxExpect_exp β (cube M_box) D (Finset.mem_powerset.mp hD) (b_D D))
          (singleCurrentCompWeight_nonneg β M_box h0_in hx_in D))
  -- Verify `catOfGood D hgood` is in `Catalog` and satisfies `isValidCat`:
  have hcat_valid : ∀ (D : Finset Site) (hgood : hasGoodSparse D),
      catOfGood D hgood ∈ Catalog ∧ isValidCat (catOfGood D hgood) ∧
      (∀ σ : Site → Bool,
        Real.exp (-(∑ v ∈ D, b_D D v * spin (σ v))) = obsOfCat (catOfGood D hgood) σ) := by
    intro D hgood
    let n := hgood.choose
    let z := hgood.choose_spec.choose
    have hspec : IsSparseFamily r H C₀ z ∧
        ((c_sp / H) * ((supNorm x : ℝ) / (r : ℝ)) - C_sp ≤ (n : ℝ)) ∧
        (∀ i : Fin n, z i ∈ closedCube 0 (supNorm x) ∧
          (D ∩ closedCube (z i) (4 * r)).Nonempty ∧
          ∃ π : Site → ℝ,
            (∀ w, 0 ≤ π w) ∧
            (∀ w, w ∉ D ∩ closedCube (z i) (4 * r) → π w = 0) ∧
            (∑ w ∈ D ∩ closedCube (z i) (4 * r), π w = 1) ∧
            F_box.pairMeasure (fun w => π w.1) (fun w => π w.1) ≤ (1 / c₂) * criticalA r) :=
      hgood.choose_spec.choose_spec
    obtain ⟨hsp_z, hn_lb, hz_props⟩ := hspec
    have hz_inj : Function.Injective z := by
      intro i j hij
      by_contra hne
      have hsep := hsp_z.1 i j hne
      rw [hij] at hsep
      have h0 : supDist (z j) (z j) = 0 := by simp [supDist, supNorm]
      rw [h0, Nat.cast_zero] at hsep
      have hHr_pos : 0 < H * (r : ℝ) := mul_pos (lt_of_lt_of_le zero_lt_one hH) hr_pos
      linarith only [hsep, hHr_pos]
    let cat := catOfGood D hgood
    have hcat1_sub : cat.1 ⊆ Λ₀ := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact (hz_props i).1
    have hcat1_card : cat.1.card = n := by
      dsimp only [cat, catOfGood]
      rw [Finset.card_image_of_injective _ hz_inj, Finset.card_fin]
    have hcat_in_Cat : cat ∈ Catalog := by
      dsimp only [Catalog]
      refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hcat1_sub, ?_⟩
      rw [Fintype.mem_piFinset]
      intro w
      rw [Finset.mem_powerset]
      intro v hv
      have hvc := (Finset.mem_inter.mp hv).2
      have hw0 := (mem_closedCube_iff_supDist 0 w.1 _).mp w.2
      exact closedCube_subset_closedCube (by omega) hvc
    let eZ : Fin cat.1.card ≃ ↥cat.1 := cat.1.equivFin.symm
    let z' (i : Fin cat.1.card) : Site := (eZ i).1
    -- Map `i : Fin cat.1.card` back to `idx i : Fin n` with `z (idx i) = z' i`:
    have hex_idx : ∀ i : Fin cat.1.card, ∃ j : Fin n, z j = z' i := by
      intro i
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (eZ i).2
      exact ⟨j, hj⟩
    choose idx hidx using hex_idx
    have hidx_inj : Function.Injective idx := by
      intro i₁ i₂ heq
      have h1 : z' i₁ = z' i₂ := by rw [← hidx i₁, ← hidx i₂, heq]
      exact eZ.injective (Subtype.ext h1)
    have hsp_z' : IsSparseFamily r H C₀ z' := by
      refine ⟨fun i₁ i₂ hne => ?_, fun R y hR => ?_⟩
      · rw [← hidx i₁, ← hidx i₂]
        exact hsp_z.1 _ _ (fun heq => hne (hidx_inj heq))
      · have hle_c : (Finset.univ.filter fun i : Fin cat.1.card => z' i ∈ closedCube y R).card ≤
            (Finset.univ.filter fun j : Fin n => z j ∈ closedCube y R).card := by
          refine Finset.card_le_card_of_injOn idx
            (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [hidx i]; exact (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ _ _ h => hidx_inj h)
        exact (Nat.cast_le.mpr hle_c).trans (hsp_z.2 R y hR)
    have hvalid : isValidCat cat := by
      refine ⟨hcat1_sub, hsp_z', by rw [hcat1_card]; exact hn_lb, fun i hzi => ?_⟩
      let j := idx i
      have hzj : z j = z' i := hidx i
      obtain ⟨_, hne_j, π_j, hπ_nn, hπ_supp, hπ_sum, hπ_Fbox⟩ := hz_props j
      have hTi_eq : cat.2 ⟨z' i, hzi⟩ = D ∩ closedCube (z j) (4 * r) := by
        dsimp only [cat, catOfGood]; rw [hzj]
      have hTi_ne : (cat.2 ⟨z' i, hzi⟩).Nonempty := by rw [hTi_eq]; exact hne_j
      have hTi_sub : cat.2 ⟨z' i, hzi⟩ ⊆ closedCube (z' i) (4 * r) :=
        Finset.inter_subset_right
      obtain ⟨_, hopt_supp, _, hopt_min⟩ := hπ_opt_spec (cat.2 ⟨z' i, hzi⟩) hTi_ne
      -- Compare `plusPair` quadratic form of `π_j` with `F_box.pairMeasure` of `π_j`:
      have hTi_sub_U0 : D ∩ closedCube (z j) (4 * r) ⊆ U₀ := by
        intro v hv
        have hvc := (Finset.mem_inter.mp hv).2
        have hzj0 := (mem_closedCube_iff_supDist 0 (z j) _).mp (hz_props j).1
        exact closedCube_subset_closedCube (by omega) hvc
      have hFbox_eq : F_box.pairMeasure (fun w => π_j w.1) (fun w => π_j w.1) =
          ∑ y ∈ D ∩ closedCube (z j) (4 * r), ∑ w ∈ D ∩ closedCube (z j) (4 * r),
            π_j y * π_j w *
              boxExpect β (cube M_box) 0 (fun σ => spin (σ y) * spin (σ w)) := by
        have hpair_fn : ∀ u w : cube M_box,
            F_box.pair u w = boxExpect β (cube M_box) 0 (fun σ => spin (σ u.1) * spin (σ w.1)) :=
          abstract_pair_eq_boxExpect (cube M_box) F_box (boxSubFiniteGraph_J_eq_coupling hβ_nn M_box)
        unfold FiniteGraph.pairMeasure
        simp_rw [hpair_fn]
        have h1d : ∀ (g : Site → ℝ),
            (∑ u : cube M_box, π_j u.1 * g u.1) =
              ∑ y ∈ D ∩ closedCube (z j) (4 * r), π_j y * g y := by
          intro g
          rw [sum_coe_finset (cube M_box) (fun y => π_j y * g y)]
          have hsub_box : D ∩ closedCube (z j) (4 * r) ⊆ cube M_box := hTi_sub_U0.trans hU0_sub
          exact Finset.sum_subset hsub_box (fun y _ hy => by rw [hπ_supp y hy, zero_mul]) |>.symm
        calc (∑ u : cube M_box, ∑ w : cube M_box,
              π_j u.1 * π_j w.1 * boxExpect β (cube M_box) 0 (fun σ => spin (σ u.1) * spin (σ w.1)))
            = ∑ u : cube M_box, π_j u.1 *
                (∑ w : cube M_box, π_j w.1 *
                  boxExpect β (cube M_box) 0 (fun σ => spin (σ u.1) * spin (σ w.1))) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun w _ => by ring
          _ = ∑ y ∈ D ∩ closedCube (z j) (4 * r), ∑ w ∈ D ∩ closedCube (z j) (4 * r),
                π_j y * π_j w *
                  boxExpect β (cube M_box) 0 (fun σ => spin (σ y) * spin (σ w)) := by
              rw [h1d (fun y => ∑ w : cube M_box, π_j w.1 *
                boxExpect β (cube M_box) 0 (fun σ => spin (σ y) * spin (σ w.1)))]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [h1d (fun w => boxExpect β (cube M_box) 0 (fun σ => spin (σ y) * spin (σ w))),
                Finset.mul_sum]
              exact Finset.sum_congr rfl fun w _ => by ring
      have hplus_πj :
          (∑ y ∈ D ∩ closedCube (z j) (4 * r), ∑ w ∈ D ∩ closedCube (z j) (4 * r),
            π_j y * π_j w * plusPair β y w) ≤
          F_box.pairMeasure (fun w => π_j w.1) (fun w => π_j w.1) + ε_pair := by
        rw [hFbox_eq]
        have hdiff_le : ∀ y ∈ D ∩ closedCube (z j) (4 * r), ∀ w ∈ D ∩ closedCube (z j) (4 * r),
            π_j y * π_j w * plusPair β y w ≤
              π_j y * π_j w * boxExpect β (cube M_box) 0 (fun σ => spin (σ y) * spin (σ w)) +
              π_j y * π_j w * ε_pair := by
          intro y hy w hw
          have herr := (abs_le.mp (hpair_M y (hTi_sub_U0 hy) w (hTi_sub_U0 hw))).2
          have hnn : 0 ≤ π_j y * π_j w := mul_nonneg (hπ_nn y) (hπ_nn w)
          calc π_j y * π_j w * plusPair β y w
              ≤ π_j y * π_j w * (boxExpect β (cube M_box) 0 (fun σ => spin (σ y) * spin (σ w)) + ε_pair) :=
                mul_le_mul_of_nonneg_left (by linarith only [herr]) hnn
            _ = _ := by ring
        have hsum_sq1 :
            (∑ y ∈ D ∩ closedCube (z j) (4 * r), ∑ w ∈ D ∩ closedCube (z j) (4 * r),
              π_j y * π_j w * ε_pair) = ε_pair := by
          have h1 : (∑ y ∈ D ∩ closedCube (z j) (4 * r), ∑ w ∈ D ∩ closedCube (z j) (4 * r),
              π_j y * π_j w * ε_pair) =
              (∑ y ∈ D ∩ closedCube (z j) (4 * r), π_j y) *
              (∑ w ∈ D ∩ closedCube (z j) (4 * r), π_j w) * ε_pair := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
          rw [h1, hπ_sum, one_mul, one_mul]
        calc (∑ y ∈ D ∩ closedCube (z j) (4 * r), ∑ w ∈ D ∩ closedCube (z j) (4 * r),
              π_j y * π_j w * plusPair β y w)
            ≤ ∑ y ∈ D ∩ closedCube (z j) (4 * r), ∑ w ∈ D ∩ closedCube (z j) (4 * r),
                (π_j y * π_j w * boxExpect β (cube M_box) 0 (fun σ => spin (σ y) * spin (σ w)) +
                 π_j y * π_j w * ε_pair) :=
              Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun w hw => hdiff_le y hy w hw
          _ = (∑ y ∈ D ∩ closedCube (z j) (4 * r), ∑ w ∈ D ∩ closedCube (z j) (4 * r),
                π_j y * π_j w * boxExpect β (cube M_box) 0 (fun σ => spin (σ y) * spin (σ w))) +
              ε_pair := by
              simp_rw [Finset.sum_add_distrib]
              rw [hsum_sq1]
      have hopt_le_2 :
          (∑ y ∈ closedCube (z' i) (4 * r), ∑ w ∈ closedCube (z' i) (4 * r),
            π_opt (cat.2 ⟨z' i, hzi⟩) y * π_opt (cat.2 ⟨z' i, hzi⟩) w * plusPair β y w) ≤
          (2 / c₂) * criticalA r := by
        have hrestr :
            (∑ y ∈ closedCube (z' i) (4 * r), ∑ w ∈ closedCube (z' i) (4 * r),
              π_opt (cat.2 ⟨z' i, hzi⟩) y * π_opt (cat.2 ⟨z' i, hzi⟩) w * plusPair β y w) =
            (∑ y ∈ cat.2 ⟨z' i, hzi⟩, ∑ w ∈ cat.2 ⟨z' i, hzi⟩,
              π_opt (cat.2 ⟨z' i, hzi⟩) y * π_opt (cat.2 ⟨z' i, hzi⟩) w * plusPair β y w) := by
          rw [← Finset.sum_subset hTi_sub (fun y _ hy => by
            rw [hopt_supp y hy]
            exact Finset.sum_eq_zero fun _ _ => by ring)]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_subset hTi_sub (fun w _ hw => by
            rw [hopt_supp w hw]; ring)]
        rw [hrestr]
        have hmin_app := hopt_min π_j hπ_nn
          (fun y hy => hπ_supp y (by rwa [← hTi_eq]))
          (by rw [hTi_eq]; exact hπ_sum)
        rw [hTi_eq] at hmin_app
        have htot : (1 / c₂) * criticalA r + ε_pair ≤ (2 / c₂) * criticalA r := by
          dsimp only [ε_pair]
          have hcoef_le : 1 / c₂ + 1 / (2 * c₂) ≤ 2 / c₂ := by
            have h2c : 0 < 2 * c₂ := by positivity
            have h1 : 1 / c₂ + 1 / (2 * c₂) = 3 / (2 * c₂) := by field_simp [hc₂.ne']; ring
            have h2 : 2 / c₂ = 4 / (2 * c₂) := by field_simp [hc₂.ne']; ring
            rw [h1, h2]
            exact div_le_div_of_nonneg_right (by norm_num) h2c.le
          calc (1 / c₂) * criticalA r + (1 / (2 * c₂)) * criticalA r
              = (1 / c₂ + 1 / (2 * c₂)) * criticalA r := by ring
            _ ≤ (2 / c₂) * criticalA r := mul_le_mul_of_nonneg_right hcoef_le hAr_pos.le
        rw [hTi_eq]
        exact (hmin_app.trans (hplus_πj.trans (add_le_add hπ_Fbox le_rfl))).trans htot
      exact ⟨hTi_ne, hTi_sub, hopt_le_2⟩
    refine ⟨hcat_in_Cat, hvalid, fun σ => ?_⟩
    dsimp only [b_D, obsOfCat]
    have hbd_eq : ∀ v ∈ D,
        (if h : hasGoodSparse D then
          u * ∑ w ∈ (catOfGood D h).1.attach,
            if hw : w.1 ∈ Λ₀ then
              if v ∈ closedCube w.1 (4 * r) then π_opt ((catOfGood D h).2 ⟨w.1, hw⟩) v else 0
            else 0
        else 0) * spin (σ v) =
        (u * ∑ w ∈ cat.1.attach,
          if hw : w.1 ∈ Λ₀ then
            if v ∈ closedCube w.1 (4 * r) then π_opt (cat.2 ⟨w.1, hw⟩) v else 0
          else 0) * spin (σ v) := fun v _ => by
      rw [dite_true_any hgood]
    rw [Finset.sum_congr rfl hbd_eq]
    congr 2
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : w.1 ∈ Λ₀
    · simp_rw [dite_true_any hw]
      have hTi_ne : (cat.2 ⟨w.1, hw⟩).Nonempty := by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp w.2
        dsimp only [cat, catOfGood]; rw [← hj]; exact (hz_props j).2.1
      obtain ⟨_, hopt_supp, _, _⟩ := hπ_opt_spec (cat.2 ⟨w.1, hw⟩) hTi_ne
      -- Both `∑ v ∈ D` and `∑ y ∈ closedCube w.1 (4 * r)` reduce to `∑ v ∈ D ∩ closedCube w.1 (4 * r)`:
      have hsumD : (∑ v ∈ D,
          u * ((if v ∈ closedCube w.1 (4 * r) then π_opt (cat.2 ⟨w.1, hw⟩) v else 0) * spin (σ v))) =
          ∑ v ∈ D ∩ closedCube w.1 (4 * r), u * (π_opt (cat.2 ⟨w.1, hw⟩) v * spin (σ v)) := by
        rw [← Finset.sum_subset Finset.inter_subset_left]
        · refine Finset.sum_congr rfl fun v hv => ?_
          rw [ite_true_any (Finset.mem_inter.mp hv).2]
        · intro v hvD hv_not
          have hnot_c : v ∉ closedCube w.1 (4 * r) := fun hc => hv_not (Finset.mem_inter.mpr ⟨hvD, hc⟩)
          rw [ite_false_any hnot_c, zero_mul, mul_zero]
      have hsumC : (∑ y ∈ closedCube w.1 (4 * r),
          u * (π_opt (cat.2 ⟨w.1, hw⟩) y * spin (σ y))) =
          ∑ y ∈ D ∩ closedCube w.1 (4 * r), u * (π_opt (cat.2 ⟨w.1, hw⟩) y * spin (σ y)) := by
        rw [← Finset.sum_subset Finset.inter_subset_right]
        intro y _ hy_not
        have hcat2_eq : cat.2 ⟨w.1, hw⟩ = D ∩ closedCube w.1 (4 * r) := rfl
        rw [← hcat2_eq] at hy_not
        rw [hopt_supp y hy_not, zero_mul, mul_zero]
      rw [hsumD, Finset.mul_sum]
      exact hsumC.symm
    · simp_rw [dite_false_any hw, zero_mul, mul_zero, Finset.sum_const_zero]
  -- Split `∑ D ∈ (cube M_box).powerset` in `hHuang_app` into `¬ hasGoodSparse D` and `hasGoodSparse D`:
  have hboxPair_le1 :
      ∑ D ∈ (cube M_box).powerset, singleCurrentCompWeight β M_box h0_in hx_in D ≤ 1 :=
    sum_singleCurrentCompWeight_le_one β M_box h0_in hx_in
  have hpt_split : ∀ D ∈ (cube M_box).powerset,
      singleCurrentCompWeight β M_box h0_in hx_in D *
        plusBoxExpect β (cube M_box) (fun σ => Real.exp (-(∑ v ∈ D, b_D D v * spin (σ v)))) ≤
      (if ¬ hasGoodSparse D then singleCurrentCompWeight β M_box h0_in hx_in D else 0) +
      singleCurrentCompWeight β M_box h0_in hx_in D *
        (2 * C' * Real.exp (-(c₅ * ((c_sp / H) * ((supNorm x : ℝ) / (r : ℝ)) - C_sp)))) := by
    intro D _
    have hw_nn := singleCurrentCompWeight_nonneg β M_box h0_in hx_in D
    by_cases hgood : hasGoodSparse D
    · rw [ite_false_any (not_not.mpr hgood), zero_add]
      obtain ⟨hcat_mem, hcat_val, hobs_eq⟩ := hcat_valid D hgood
      have hexp_eq : (fun σ => Real.exp (-(∑ v ∈ D, b_D D v * spin (σ v)))) =
          obsOfCat (catOfGood D hgood) := funext hobs_eq
      rw [hexp_eq]
      exact mul_le_mul_of_nonneg_left (hcat_M _ hcat_mem hcat_val) hw_nn
    · rw [ite_true_any hgood]
      have hb0 : ∀ v, b_D D v = 0 := fun v => dite_false_any hgood _ _
      have hexp1 : (fun σ : Site → Bool => Real.exp (-(∑ v ∈ D, b_D D v * spin (σ v)))) =
          fun _ => 1 := by
        funext σ
        have hs0 : (∑ v ∈ D, b_D D v * spin (σ v)) = 0 :=
          Finset.sum_eq_zero fun v _ => by rw [hb0 v, zero_mul]
        rw [hs0, neg_zero, Real.exp_zero]
      have hpe1 : plusBoxExpect β (cube M_box) (fun _ => 1) = 1 :=
        plusBoxExpect_const β (cube M_box) 1
      rw [hexp1, hpe1, mul_one]
      have hrhs_nn : 0 ≤ 2 * C' * Real.exp (-(c₅ * ((c_sp / H) * ((supNorm x : ℝ) / (r : ℝ)) - C_sp))) :=
        mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hC')) (Real.exp_pos _).le
      exact le_add_of_nonneg_right (mul_nonneg hw_nn hrhs_nn)
  have hsum_huang_le :
      plusBoxCov β (cube M_box) 0 x ≤
        C₀_err * Real.exp (-(c₀_err * ((supNorm x : ℝ) / (r : ℝ)))) +
        2 * C' * Real.exp (-(c₅ * ((c_sp / H) * ((supNorm x : ℝ) / (r : ℝ)) - C_sp))) := by
    have h1 : (∑ D ∈ (cube M_box).powerset,
        singleCurrentCompWeight β M_box h0_in hx_in D *
          plusBoxExpect β (cube M_box) (fun σ => Real.exp (-(∑ v ∈ D, b_D D v * spin (σ v))))) ≤
        (∑ D ∈ (cube M_box).powerset.filter (fun D => ¬ hasGoodSparse D),
          singleCurrentCompWeight β M_box h0_in hx_in D) +
        (∑ D ∈ (cube M_box).powerset, singleCurrentCompWeight β M_box h0_in hx_in D) *
          (2 * C' * Real.exp (-(c₅ * ((c_sp / H) * ((supNorm x : ℝ) / (r : ℝ)) - C_sp)))) := by
      generalize (cube M_box).powerset = P_set at hpt_split ⊢
      refine (Finset.sum_le_sum hpt_split).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_mul]
    have h2 : (∑ D ∈ (cube M_box).powerset, singleCurrentCompWeight β M_box h0_in hx_in D) *
        (2 * C' * Real.exp (-(c₅ * ((c_sp / H) * ((supNorm x : ℝ) / (r : ℝ)) - C_sp)))) ≤
        1 * (2 * C' * Real.exp (-(c₅ * ((c_sp / H) * ((supNorm x : ℝ) / (r : ℝ)) - C_sp)))) :=
      mul_le_mul_of_nonneg_right hboxPair_le1 (by positivity)
    rw [one_mul] at h2
    exact (hHuang_app.trans h1).trans (add_le_add hB5_app h2)
  exact hsum_huang_le.trans
    (hcov_decay H c₅ C' ((supNorm x : ℝ) / (r : ℝ))
      ((c_sp / H) * ((supNorm x : ℝ) / (r : ℝ)) - C_sp)
      hH hc₅_pos hc₅_le1 hC' (by positivity) le_rfl)

end IsingOrderedGap.AppBFull

