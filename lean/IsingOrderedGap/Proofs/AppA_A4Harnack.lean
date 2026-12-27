-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.AppA_LossMatrix
import all IsingOrderedGap.Proofs.AppA_Identities
import all IsingOrderedGap.Proofs.AppA_LossMatrix

/-!
# Discharge of Arbitrary-Exterior Reflection Harnack (`Therm` Lemma 8.4 / Lemmas A.3–A.4)

Version 3 Lemmas A.3–A.4 (`paper.tex:570–596`) extend the reflection Harnack comparison
`F.pair vx a ≤ C_harn * F.pair vy a` to any finite zero-field ferromagnetic graph `F` homogeneous
in `Q_{2 s}(w)` at coupling `β > β_c` up to `2 s ≤ cstar * N(β, δ)` with arbitrary exterior
(including ghosts) and exterior vertex `a` outside `Q_{2 s}(w)`.

This module derives the Harnack comparison using two finite-graph inequalities.
1. `HuangFoldAverage` (LowTemp v4, lines 2008–2037, and Ordered v5, source l. 1014):
   local reflection-folding shell average inside an intact cube `Q_{200 l}(u)` avoiding `z`.
2. `HuangTwoVisit` (`Huang` eq. `(2.8)` / `LowTemp` eq. `(A.4)`):
   finite-graph two-visit random-current Cauchy–Schwarz inequality.

The ordered-phase / arbitrary-exterior steps are proved locally here:
- `criticalCoupling_pos`: `0 < criticalCoupling` from `critical_pair_bounds`;
- Griffiths II triangle inequality `F.pair u a * F.pair u v ≤ F.pair v a` and intact-edge lower
  bound `F.pair u v ≥ tanh β` handling all bounded radii `1 ≤ s < 2 * K_sc`;
- Two-sided `(J1)` pair comparison `c_lo A_l ≤ F.pair vv vq ≤ C_hi A_l` and shell row-sum bound
  `∑_{q' ∈ S_u} F.pair vq vq' ≤ C_row l^3 A_l` on any intact subcube `Q_s(u) ⊆ Q_{2 s}(w)` for
  `s ≥ 2 * K_sc`;
- One-step Harnack bound `F.pair vu a ≤ C_step F.pair vv a` for `supDist u v ≤ ⌊s / K_sc⌋₊` and
  bounded-step (`4 * K_sc`) coordinate chaining across `closedCube w s`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators ENNReal

namespace IsingOrderedGap.AppAFull

/-! ### 1. Finite-graph inequalities -/

/-- **LowTemp v4, lines 2008–2037 (local folding), and Ordered v5, source l. 1014.**
Local reflection-folding average on any finite zero-field ferromagnetic graph `F` homogeneous at
coupling `β > 0` inside `Q_{200 l}(u)` (`l ≥ 1`) for any vertex `z` outside `Q_{200 l}(u)`. -/
def HuangFoldAverage : Prop :=
  ∃ C_fold : ℝ, 1 ≤ C_fold ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V) (ι : Site → Option V)
      (β : ℝ) (u : Site) (l : ℕ) (vu z : V),
      0 < β → 1 ≤ l →
      IsHomogeneousInCube F ι β u (200 * l) →
      ι u = some vu →
      (∀ q ∈ closedCube u (200 * l), ι q ≠ some z) →
      F.pair z vu ≤ C_fold * ((l : ℝ) ^ 3)⁻¹ *
        ∑ q ∈ closedCube u (138 * l) \ closedCube u (22 * l - 1),
          match ι q with
          | some vq => F.pair z vq
          | none => 0

/-- **`Huang` eq. `(2.8)` (`Therm` two-visit / `LowTemp` eq. `(A.4)`):**
Finite-graph two-visit random-current Cauchy–Schwarz inequality on any finite zero-field
ferromagnetic graph `F`. -/
def HuangTwoVisit : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V)
    (i j : V) (S : Finset V) (π : V → ℝ),
    (∀ q ∈ S, 0 ≤ π q) →
    (∑ q ∈ S, π q * F.pair i q * F.pair q j) ^ 2 ≤
      2 * F.pair i j *
        ∑ q ∈ S, ∑ q' ∈ S, π q * π q' * F.pair i q * F.pair q q' * F.pair q' j

/-! ### 2. Basic Lattice, Graph, and Griffiths II Helpers -/

private lemma supDist_symm_a4 (x y : Site) : supDist x y = supDist y x := by
  unfold supDist supNorm
  refine Finset.sup_congr rfl fun i _ => ?_
  have h : (x - y) i = -((y - x) i) := by simp [Pi.sub_apply]
  rw [h, Int.natAbs_neg]

private lemma supDist_triangle_a4 (x y z : Site) : supDist x z ≤ supDist x y + supDist y z := by
  unfold supDist supNorm
  refine Finset.sup_le fun i _ => ?_
  have h1 : ((x - y) i).natAbs ≤ Finset.univ.sup fun j : Fin 3 => ((x - y) j).natAbs :=
    Finset.le_sup (f := fun j : Fin 3 => ((x - y) j).natAbs) (Finset.mem_univ i)
  have h2 : ((y - z) i).natAbs ≤ Finset.univ.sup fun j : Fin 3 => ((y - z) j).natAbs :=
    Finset.le_sup (f := fun j : Fin 3 => ((y - z) j).natAbs) (Finset.mem_univ i)
  have hadd : (x - z) i = (x - y) i + (y - z) i := by simp [Pi.sub_apply]
  have h3 : ((x - z) i).natAbs ≤ ((x - y) i).natAbs + ((y - z) i).natAbs := by
    rw [hadd]; exact Int.natAbs_add_le _ _
  omega

private lemma supDist_pos_of_ne_a4 {x y : Site} (hxy : x ≠ y) : 1 ≤ supDist x y := by
  by_contra h0; push Not at h0
  apply hxy; funext i
  have hi : ((x - y) i).natAbs ≤ 0 :=
    (Finset.le_sup (f := fun j : Fin 3 => ((x - y) j).natAbs) (Finset.mem_univ i)).trans
      (Nat.le_of_lt_succ h0)
  have hsub : x i - y i = 0 := Int.natAbs_eq_zero.mp (Nat.le_zero.mp hi)
  omega

private lemma finiteGraph_pair_symm_a4 {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (u w : V) : F.pair u w = F.pair w u := by
  unfold FiniteGraph.pair FiniteGraph.expect gibbsMean
  congr 1; exact Finset.sum_congr rfl fun σ _ => by ring

private lemma finiteGraph_pair_nonneg_a4 {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (u w : V) : 0 ≤ F.pair u w := by
  have hsp : (spinProd (Pi.single u 1 + Pi.single w 1) : (V → Bool) → ℝ) =
      (fun σ => spin (σ u) * spin (σ w)) := by
    funext σ; rw [spinProd_add, spinProd_single, spinProd_single]
  unfold FiniteGraph.pair FiniteGraph.expect
  rw [← hsp]
  exact gibbsMean_spinProd_nonneg F.J F.nonneg (fun _ => 0) (fun _ => le_rfl) _

private lemma finiteGraph_pair_self_a4 {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (u : V) : F.pair u u = 1 := by
  unfold FiniteGraph.pair FiniteGraph.expect
  have h1 : (fun σ : V → Bool => spin (σ u) * spin (σ u)) = fun _ => 1 := by
    funext σ; exact spin_mul_self _
  rw [h1, gibbsMean_const]

/-- **Griffiths' second inequality for pair correlations:** `F.pair u a * F.pair u v ≤ F.pair v a`. -/
private lemma finiteGraph_pair_mul_le_pair {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (u v a : V) :
    F.pair u a * F.pair u v ≤ F.pair v a := by
  let e₁ : V → ℕ := Pi.single u 1 + Pi.single a 1
  let e₂ : V → ℕ := Pi.single u 1 + Pi.single v 1
  have hsp1 : ∀ σ : V → Bool, spinProd e₁ σ = spin (σ u) * spin (σ a) := fun σ => by
    dsimp [e₁]; rw [spinProd_add, spinProd_single, spinProd_single]
  have hsp2 : ∀ σ : V → Bool, spinProd e₂ σ = spin (σ u) * spin (σ v) := fun σ => by
    dsimp [e₂]; rw [spinProd_add, spinProd_single, spinProd_single]
  have hsp12 : ∀ σ : V → Bool, spinProd (e₁ + e₂) σ = spin (σ v) * spin (σ a) := fun σ => by
    rw [spinProd_add, hsp1, hsp2]
    have hsq : spin (σ u) * spin (σ u) = 1 := spin_mul_self _
    calc (spin (σ u) * spin (σ a)) * (spin (σ u) * spin (σ v))
        = (spin (σ u) * spin (σ u)) * (spin (σ v) * spin (σ a)) := by ring
      _ = spin (σ v) * spin (σ a) := by rw [hsq, one_mul]
  have hinv : ∀ σ : V → Bool, Function.Involutive fun (τ : V → Bool) w => σ w == τ w := by
    intro σ τ; funext w; change (σ w == (σ w == τ w)) = τ w
    cases σ w <;> cases τ w <;> rfl
  have hkey : 0 ≤ ∑ σ : V → Bool, ∑ ρ : V → Bool,
      weight F.J (fun _ => 0) σ * weight F.J (fun _ => 0) ρ *
        (spinProd (e₁ + e₂) σ - spinProd e₁ σ * spinProd e₂ ρ) := by
    have hchange : ∀ σ : V → Bool,
        ∑ ρ : V → Bool, weight F.J (fun _ => 0) σ * weight F.J (fun _ => 0) ρ *
          (spinProd (e₁ + e₂) σ - spinProd e₁ σ * spinProd e₂ ρ) =
        ∑ τ : V → Bool, (1 - spinProd e₂ τ) *
          (weight (fun x y => F.J x y + F.J x y * (spin (τ x) * spin (τ y)))
            (fun _ => 0) σ * spinProd (e₁ + e₂) σ) := by
      intro σ
      rw [← Equiv.sum_comp (hinv σ).toPerm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      change weight F.J (fun _ => 0) σ * weight F.J (fun _ => 0) (fun w => σ w == τ w) *
        (spinProd (e₁ + e₂) σ - spinProd e₁ σ * spinProd e₂ (fun w => σ w == τ w)) = _
      rw [weight_mul_weight_beq, spinProd_beq]
      have h0 : (fun w : V => (0 : ℝ) + 0 * spin (τ w)) = fun _ => 0 := by funext w; ring
      rw [h0, spinProd_add]
      ring
    simp_rw [hchange]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun τ _ => ?_
    rw [← Finset.mul_sum]
    refine mul_nonneg (sub_nonneg.mpr (spinProd_le_one e₂ τ))
      (sum_weight_mul_spinProd_nonneg _ (fun x y => ?_) _ (fun _ => le_rfl) (e₁ + e₂))
    have hprod : -1 ≤ spin (τ x) * spin (τ y) := by
      cases τ x <;> cases τ y <;> norm_num [spin]
    nlinarith [F.nonneg x y]
  have hexp : ∑ σ : V → Bool, ∑ ρ : V → Bool,
      weight F.J (fun _ => 0) σ * weight F.J (fun _ => 0) ρ *
        (spinProd (e₁ + e₂) σ - spinProd e₁ σ * spinProd e₂ ρ) =
      (∑ σ : V → Bool, weight F.J (fun _ => 0) σ * spinProd (e₁ + e₂) σ) * partitionFn F.J (fun _ => 0) -
      (∑ σ : V → Bool, weight F.J (fun _ => 0) σ * spinProd e₁ σ) *
        (∑ ρ : V → Bool, weight F.J (fun _ => 0) ρ * spinProd e₂ ρ) := by
    have h1 : (∑ σ, weight F.J (fun _ => 0) σ * spinProd (e₁ + e₂) σ) * partitionFn F.J (fun _ => 0) =
        ∑ σ, ∑ ρ, weight F.J (fun _ => 0) σ * spinProd (e₁ + e₂) σ * weight F.J (fun _ => 0) ρ := by
      rw [partitionFn, Finset.sum_mul_sum]
    have h2 : (∑ σ, weight F.J (fun _ => 0) σ * spinProd e₁ σ) *
        (∑ ρ, weight F.J (fun _ => 0) ρ * spinProd e₂ ρ) =
        ∑ σ, ∑ ρ, (weight F.J (fun _ => 0) σ * spinProd e₁ σ) * (weight F.J (fun _ => 0) ρ * spinProd e₂ ρ) := by
      rw [Finset.sum_mul_sum]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  rw [hexp] at hkey
  have hZ : 0 < partitionFn F.J (fun _ => 0) := partitionFn_pos F.J (fun _ => 0)
  unfold FiniteGraph.pair FiniteGraph.expect gibbsMean
  dsimp only
  have hrew1 : (∑ σ : V → Bool, weight F.J (fun _ => 0) σ * (spin (σ u) * spin (σ a))) =
      ∑ σ : V → Bool, weight F.J (fun _ => 0) σ * spinProd e₁ σ :=
    Finset.sum_congr rfl fun σ _ => by rw [hsp1]
  have hrew2 : (∑ σ : V → Bool, weight F.J (fun _ => 0) σ * (spin (σ u) * spin (σ v))) =
      ∑ σ : V → Bool, weight F.J (fun _ => 0) σ * spinProd e₂ σ :=
    Finset.sum_congr rfl fun σ _ => by rw [hsp2]
  have hrew12 : (∑ σ : V → Bool, weight F.J (fun _ => 0) σ * (spin (σ v) * spin (σ a))) =
      ∑ σ : V → Bool, weight F.J (fun _ => 0) σ * spinProd (e₁ + e₂) σ :=
    Finset.sum_congr rfl fun σ _ => by rw [hsp12]
  rw [hrew1, hrew2, hrew12, div_mul_div_comm, div_le_div_iff₀ (mul_pos hZ hZ) hZ]
  nlinarith [hkey, hZ]

/-- Single-edge lower bound: if `u ≠ v` and `β ≤ F.J u v` and `β ≤ F.J v u` with `0 ≤ β`, then
`(exp β - exp (-β)) / (exp β + exp (-β)) ≤ F.pair u v`. -/
private lemma finiteGraph_pair_edge_lower {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) {u v : V} (huv : u ≠ v) {β : ℝ} (hβ : 0 ≤ β)
    (hJuv : β ≤ F.J u v) (hJvu : β ≤ F.J v u) :
    (Real.exp β - Real.exp (-β)) / (Real.exp β + Real.exp (-β)) ≤ F.pair u v := by
  let J₁ : V → V → ℝ := fun x y => if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then β else 0
  have hJ₁_nn : ∀ x y, 0 ≤ J₁ x y := fun x y => by dsimp [J₁]; split_ifs <;> linarith
  have hJ₁_le : ∀ x y, J₁ x y ≤ F.J x y := fun x y => by
    dsimp [J₁]; split_ifs with h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hJuv
      · exact hJvu
    · exact F.nonneg x y
  let e : V → ℕ := Pi.single u 1 + Pi.single v 1
  have hsp : (spinProd e : (V → Bool) → ℝ) = fun σ => spin (σ u) * spin (σ v) := by
    funext σ; dsimp [e]; rw [spinProd_add, spinProd_single, spinProd_single]
  have hmono := gibbsMean_spinProd_mono J₁ F.J hJ₁_nn hJ₁_le 0 0 (fun _ => le_rfl) (fun _ => le_rfl) e
  have hH : ∀ σ : V → Bool, interaction J₁ 0 σ = β * (spin (σ u) * spin (σ v)) := by
    intro σ; unfold interaction
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    have hsum' : (∑ x : V, ∑ y : V, J₁ x y * (spin (σ x) * spin (σ y))) =
        2 * β * (spin (σ u) * spin (σ v)) := by
      have hinner : ∀ x : V, (∑ y : V, J₁ x y * (spin (σ x) * spin (σ y))) =
          if x = u then β * (spin (σ u) * spin (σ v))
          else if x = v then β * (spin (σ v) * spin (σ u))
          else 0 := by
        intro x
        by_cases hxu : x = u
        · subst hxu
          rw [if_pos rfl, Finset.sum_eq_single v
            (fun y _ hyv => by dsimp [J₁]; rw [if_neg (by tauto)]; ring)
            (fun h => absurd (Finset.mem_univ v) h)]
          dsimp [J₁]; rw [if_pos (Or.inl ⟨rfl, rfl⟩)]
        · rw [if_neg hxu]
          by_cases hxv : x = v
          · subst hxv
            rw [if_pos rfl, Finset.sum_eq_single u
              (fun y _ hyu => by dsimp [J₁]; rw [if_neg (by tauto)]; ring)
              (fun h => absurd (Finset.mem_univ u) h)]
            dsimp [J₁]; rw [if_pos (Or.inr ⟨rfl, rfl⟩)]
          · rw [if_neg hxv]
            exact Finset.sum_eq_zero fun y _ => by dsimp [J₁]; rw [if_neg (by tauto)]; ring
      simp_rw [hinner]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      simp only [↓reduceIte]
      have h2 : (∑ x ∈ Finset.univ.erase u,
          if x = u then β * (spin (σ u) * spin (σ v))
          else if x = v then β * (spin (σ v) * spin (σ u)) else 0) =
          β * (spin (σ v) * spin (σ u)) := by
        have h3 : (∑ x ∈ Finset.univ.erase u,
            if x = u then β * (spin (σ u) * spin (σ v))
            else if x = v then β * (spin (σ v) * spin (σ u)) else 0) =
          ∑ x ∈ Finset.univ.erase u, if x = v then β * (spin (σ v) * spin (σ u)) else 0 :=
          Finset.sum_congr rfl fun x hx => by rw [if_neg (Finset.mem_erase.mp hx).1]
        rw [h3, Finset.sum_ite_eq']
        simp [Finset.mem_erase, huv.symm]
      rw [h2]; ring
    rw [hsum']; ring
  -- Evaluate `gibbsMean J₁ 0 (spinProd e)` by pairing `σ` with `Function.update σ u (!σ u)`
  let flipU : (V → Bool) → (V → Bool) := fun σ => Function.update σ u (!σ u)
  have hflip_inv : Function.Involutive flipU := fun σ => by
    funext w; dsimp [flipU]
    by_cases hw : w = u
    · subst hw; simp
    · simp [hw]
  have hflip_spin : ∀ σ : V → Bool, spin (flipU σ u) * spin (flipU σ v) = -(spin (σ u) * spin (σ v)) := by
    intro σ; dsimp [flipU]; rw [Function.update_self, Function.update_of_ne huv.symm]
    cases σ u <;> cases σ v <;> norm_num [spin]
  have hpair_Z : ∀ σ : V → Bool,
      weight J₁ 0 σ + weight J₁ 0 (flipU σ) = Real.exp β + Real.exp (-β) := by
    intro σ; unfold weight; rw [hH σ, hH (flipU σ), hflip_spin σ]
    cases σ u <;> cases σ v <;> simp [spin, add_comm]
  have hpair_N : ∀ σ : V → Bool,
      weight J₁ 0 σ * (spin (σ u) * spin (σ v)) +
        weight J₁ 0 (flipU σ) * (spin (flipU σ u) * spin (flipU σ v)) =
      Real.exp β - Real.exp (-β) := by
    intro σ; unfold weight; rw [hH σ, hH (flipU σ), hflip_spin σ]
    cases σ u <;> cases σ v <;> simp [spin] <;> ring
  have hZ_eq : 2 * partitionFn J₁ 0 =
      (Fintype.card (V → Bool) : ℝ) * (Real.exp β + Real.exp (-β)) := by
    unfold partitionFn
    have h1 : (∑ σ : V → Bool, weight J₁ 0 σ) = ∑ σ : V → Bool, weight J₁ 0 (flipU σ) :=
      (Equiv.sum_comp hflip_inv.toPerm (fun σ => weight J₁ 0 σ)).symm
    calc 2 * ∑ σ : V → Bool, weight J₁ 0 σ
        = (∑ σ : V → Bool, weight J₁ 0 σ) + (∑ σ : V → Bool, weight J₁ 0 (flipU σ)) := by linarith
      _ = ∑ σ : V → Bool, (weight J₁ 0 σ + weight J₁ 0 (flipU σ)) := (Finset.sum_add_distrib).symm
      _ = ∑ _σ : V → Bool, (Real.exp β + Real.exp (-β)) := Finset.sum_congr rfl fun σ _ => hpair_Z σ
      _ = (Fintype.card (V → Bool) : ℝ) * (Real.exp β + Real.exp (-β)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN_eq : 2 * (∑ σ : V → Bool, weight J₁ 0 σ * (spin (σ u) * spin (σ v))) =
      (Fintype.card (V → Bool) : ℝ) * (Real.exp β - Real.exp (-β)) := by
    have h1 : (∑ σ : V → Bool, weight J₁ 0 σ * (spin (σ u) * spin (σ v))) =
        ∑ σ : V → Bool, weight J₁ 0 (flipU σ) * (spin (flipU σ u) * spin (flipU σ v)) :=
      (Equiv.sum_comp hflip_inv.toPerm (fun σ => weight J₁ 0 σ * (spin (σ u) * spin (σ v)))).symm
    calc 2 * ∑ σ : V → Bool, weight J₁ 0 σ * (spin (σ u) * spin (σ v))
        = (∑ σ : V → Bool, weight J₁ 0 σ * (spin (σ u) * spin (σ v))) +
          (∑ σ : V → Bool, weight J₁ 0 (flipU σ) * (spin (flipU σ u) * spin (flipU σ v))) := by linarith
      _ = ∑ σ : V → Bool, (weight J₁ 0 σ * (spin (σ u) * spin (σ v)) +
            weight J₁ 0 (flipU σ) * (spin (flipU σ u) * spin (flipU σ v))) := (Finset.sum_add_distrib).symm
      _ = ∑ _σ : V → Bool, (Real.exp β - Real.exp (-β)) := Finset.sum_congr rfl fun σ _ => hpair_N σ
      _ = (Fintype.card (V → Bool) : ℝ) * (Real.exp β - Real.exp (-β)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_pos : (0 : ℝ) < (Fintype.card (V → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := V → Bool)
  have hden_pos : 0 < Real.exp β + Real.exp (-β) := add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hJ₁_mean : gibbsMean J₁ 0 (spinProd e) =
      (Real.exp β - Real.exp (-β)) / (Real.exp β + Real.exp (-β)) := by
    rw [hsp]; unfold gibbsMean
    have hZ_pos : 0 < partitionFn J₁ 0 := partitionFn_pos J₁ 0
    rw [div_eq_div_iff hZ_pos.ne' hden_pos.ne']
    have hmul : 2 * ((∑ σ : V → Bool, weight J₁ 0 σ * (spin (σ u) * spin (σ v))) *
          (Real.exp β + Real.exp (-β))) =
        2 * ((Real.exp β - Real.exp (-β)) * partitionFn J₁ 0) := by
      calc 2 * ((∑ σ : V → Bool, weight J₁ 0 σ * (spin (σ u) * spin (σ v))) *
              (Real.exp β + Real.exp (-β)))
          = (2 * ∑ σ : V → Bool, weight J₁ 0 σ * (spin (σ u) * spin (σ v))) *
              (Real.exp β + Real.exp (-β)) := by ring
        _ = ((Fintype.card (V → Bool) : ℝ) * (Real.exp β - Real.exp (-β))) *
              (Real.exp β + Real.exp (-β)) := by rw [hN_eq]
        _ = (Real.exp β - Real.exp (-β)) *
              ((Fintype.card (V → Bool) : ℝ) * (Real.exp β + Real.exp (-β))) := by ring
        _ = (Real.exp β - Real.exp (-β)) * (2 * partitionFn J₁ 0) := by rw [← hZ_eq]
        _ = 2 * ((Real.exp β - Real.exp (-β)) * partitionFn J₁ 0) := by ring
    linarith
  have hF_eq : gibbsMean F.J 0 (spinProd e) = F.pair u v := by
    rw [hsp]; rfl
  linarith

/-- `0 < criticalCoupling` deduced from `critical_pair_bounds` (`criticalPair 0 e₁ > 0`). -/
private lemma criticalCoupling_pos {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) :
    0 < criticalCoupling := by
  have hnn : 0 ≤ criticalCoupling := criticalCoupling_nonneg
  refine lt_of_le_of_ne hnn fun hzero => ?_
  have hβc0 : criticalCoupling = 0 := hzero.symm
  let pMinus : ℝ := (1 + 2 * Δ) / 2
  let pPlus : ℝ := (2 * Δ + 3 / 2) / 2
  obtain ⟨c_A, _, hc_A, _, hpair_crit, _⟩ :=
    h.critical.critical_pair_bounds pMinus pPlus
      (by dsimp [pMinus]; linarith [h.critical.delta_gt])
      (by dsimp [pMinus]; linarith [h.critical.delta_gt])
      (by dsimp [pPlus]; linarith [h.critical.delta_lt])
      (by dsimp [pPlus]; linarith [h.critical.delta_lt])
  let e₁ : Site := Pi.single 0 1
  have he₁_ne : e₁ ≠ 0 := by
    intro h0
    have := congrFun h0 (0 : Fin 3)
    simp [e₁] at this
  have hpos : 0 < criticalPair 0 e₁ :=
    lt_of_lt_of_le (mul_pos hc_A (h.critical.criticalA_pos (supNorm e₁))) (hpair_crit e₁ he₁_ne).1
  have hbox0 : ∀ n : ℕ, 1 ≤ n →
      boxExpect 0 (cube n) 0 (fun σ => spin (σ 0) * spin (σ e₁)) = 0 := by
    intro n hn
    unfold boxExpect gibbsMean
    have h0in : (0 : Site) ∈ cube n := by
      simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc]; intro i; simp
    have he1in : e₁ ∈ cube n := by
      simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc]; intro i
      fin_cases i <;> simp [e₁] <;> omega
    have hne : (⟨0, h0in⟩ : cube n) ≠ ⟨e₁, he1in⟩ := fun h => he₁_ne (Subtype.mk.inj h).symm
    have hw1 : ∀ τ : cube n → Bool, weight (fun u v : cube n => coupling 0 u.1 v.1) (fun _ => 0) τ = 1 := by
      intro τ; unfold weight interaction coupling
      simp
    have hnum0 : (∑ τ : cube n → Bool,
        weight (fun u v : cube n => coupling 0 u.1 v.1) (fun _ => 0) τ *
          (spin (extend (cube n) τ 0) * spin (extend (cube n) τ e₁))) = 0 := by
      let flip0 : (cube n → Bool) → (cube n → Bool) :=
        fun τ => Function.update τ ⟨0, h0in⟩ (!τ ⟨0, h0in⟩)
      have hinv : Function.Involutive flip0 := fun τ => by
        funext w; dsimp [flip0]; by_cases hw : w = ⟨0, h0in⟩
        · subst hw; simp
        · simp [hw]
      have hneg : ∀ τ : cube n → Bool,
          spin (extend (cube n) (flip0 τ) 0) * spin (extend (cube n) (flip0 τ) e₁) =
          -(spin (extend (cube n) τ 0) * spin (extend (cube n) τ e₁)) := by
        intro τ; simp only [extend, h0in, he1in, ↓reduceDIte, flip0]
        rw [Function.update_self, Function.update_of_ne hne.symm]
        cases τ ⟨0, h0in⟩ <;> cases τ ⟨e₁, he1in⟩ <;> norm_num [spin]
      have h1 : (∑ τ : cube n → Bool,
          spin (extend (cube n) τ 0) * spin (extend (cube n) τ e₁)) =
        ∑ τ : cube n → Bool,
          spin (extend (cube n) (flip0 τ) 0) * spin (extend (cube n) (flip0 τ) e₁) :=
        (Equiv.sum_comp hinv.toPerm _).symm
      simp_rw [hw1, one_mul]
      have h2 : (∑ τ : cube n → Bool,
          spin (extend (cube n) (flip0 τ) 0) * spin (extend (cube n) (flip0 τ) e₁)) =
        -(∑ τ : cube n → Bool,
          spin (extend (cube n) τ 0) * spin (extend (cube n) τ e₁)) := by
        simp_rw [hneg, Finset.sum_neg_distrib]
      linarith
    dsimp only
    have h0f : (fun u : cube n => (0 : Site → ℝ) u.1) = (fun _ => 0) := rfl
    rw [h0f, hnum0, zero_div]
  have hlim0 : Tendsto (fun n : ℕ => boxExpect 0 (cube n) 0 (fun σ => ∏ i : Fin 2, spin (σ (![0, e₁] i))))
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hprod : (fun σ : Site → Bool => ∏ i : Fin 2, spin (σ (![0, e₁] i))) =
        fun σ => spin (σ 0) * spin (σ e₁) := by
      funext σ; simp [Fin.prod_univ_two]
    rw [hprod, hbox0 n hn]
  have hcp0 : criticalPair 0 e₁ = 0 := by
    unfold criticalPair criticalCorr stateCorr
    rw [hβc0]
    exact hlim0.limUnder_eq
  linarith

/-! ### 3. Bounded-Scale Harnack via Intact Nearest-Neighbor Paths -/

private lemma tanh_ratio_mono {a b : ℝ} (hab : a ≤ b) :
    (Real.exp a - Real.exp (-a)) / (Real.exp a + Real.exp (-a)) ≤
      (Real.exp b - Real.exp (-b)) / (Real.exp b + Real.exp (-b)) := by
  have ha_pos : 0 < Real.exp a + Real.exp (-a) := add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hb_pos : 0 < Real.exp b + Real.exp (-b) := add_pos (Real.exp_pos _) (Real.exp_pos _)
  rw [div_le_div_iff₀ ha_pos hb_pos]
  have h1 : Real.exp a * Real.exp (-b) = Real.exp (a - b) := by rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-a) * Real.exp b = Real.exp (b - a) := by rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (a - b) ≤ Real.exp (b - a) := Real.exp_le_exp.mpr (by linarith)
  have hmul : (Real.exp a - Real.exp (-a)) * (Real.exp b + Real.exp (-b)) =
      Real.exp a * Real.exp b + Real.exp (a - b) - Real.exp (b - a) - Real.exp (-a) * Real.exp (-b) := by
    linarith [h1, h2]
  have hmul2 : (Real.exp b - Real.exp (-b)) * (Real.exp a + Real.exp (-a)) =
      Real.exp a * Real.exp b + Real.exp (b - a) - Real.exp (a - b) - Real.exp (-a) * Real.exp (-b) := by
    linarith [h1, h2]
  linarith

private lemma tanh_ratio_pos {a : ℝ} (ha : 0 < a) :
    0 < (Real.exp a - Real.exp (-a)) / (Real.exp a + Real.exp (-a)) := by
  refine div_pos ?_ (add_pos (Real.exp_pos _) (Real.exp_pos _))
  have : Real.exp (-a) < Real.exp a := Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- One coordinate step from `x` toward `y` of step size `1` (or `0` if already equal). -/
private def unitStepToward (x y : Site) : Site :=
  if x 0 ≠ y 0 then
    Function.update x 0 (if x 0 < y 0 then x 0 + 1 else x 0 - 1)
  else if x 1 ≠ y 1 then
    Function.update x 1 (if x 1 < y 1 then x 1 + 1 else x 1 - 1)
  else if x 2 ≠ y 2 then
    Function.update x 2 (if x 2 < y 2 then x 2 + 1 else x 2 - 1)
  else x

private def l1Dist (x y : Site) : ℕ :=
  ∑ i : Fin 3, (x i - y i).natAbs

private lemma unitStepToward_props {w x y : Site} {s : ℕ}
    (hx : x ∈ closedCube w s) (hy : y ∈ closedCube w s) (hne : x ≠ y) :
    unitStepToward x y ∈ closedCube w s ∧
    Adjacent x (unitStepToward x y) ∧
    l1Dist (unitStepToward x y) y + 1 = l1Dist x y := by
  have hx' := Fintype.mem_piFinset.mp hx
  have hy' := Fintype.mem_piFinset.mp hy
  have hmem_coord : ∀ (k : Fin 3), x k ≠ y k →
      let x' := Function.update x k (if x k < y k then x k + 1 else x k - 1)
      x' ∈ closedCube w s ∧ Adjacent x x' ∧ l1Dist x' y + 1 = l1Dist x y := by
    intro k hk
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · refine Fintype.mem_piFinset.mpr fun i => ?_
      by_cases hi : i = k
      · subst hi
        simp only [Function.update_self, Finset.mem_Icc]
        have h1 := Finset.mem_Icc.mp (hx' i)
        have h2 := Finset.mem_Icc.mp (hy' i)
        split_ifs <;> omega
      · rw [Function.update_of_ne hi]; exact hx' i
    · unfold Adjacent
      rw [Fin.sum_univ_three]
      fin_cases k
      · simp only [Fin.zero_eta, Fin.isValue, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
          Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0), sub_self, abs_zero, add_zero]
        split_ifs
        · have : x 0 - (x 0 + 1) = -1 := by ring
          rw [this]; norm_num
        · have : x 0 - (x 0 - 1) = 1 := by ring
          rw [this]; norm_num
      · simp only [Fin.mk_one, Fin.isValue, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
          Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1), sub_self, abs_zero, zero_add, add_zero]
        split_ifs
        · have : x 1 - (x 1 + 1) = -1 := by ring
          rw [this]; norm_num
        · have : x 1 - (x 1 - 1) = 1 := by ring
          rw [this]; norm_num
      · simp only [Fin.reduceFinMk, Fin.isValue, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
          Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), sub_self, abs_zero, zero_add]
        split_ifs
        · have : x 2 - (x 2 + 1) = -1 := by ring
          rw [this]; norm_num
        · have : x 2 - (x 2 - 1) = 1 := by ring
          rw [this]; norm_num
    · unfold l1Dist
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      fin_cases k
      · simp only [Fin.zero_eta, Fin.isValue] at hk ⊢
        simp only [Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
          Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
        split_ifs <;> omega
      · simp only [Fin.mk_one, Fin.isValue] at hk ⊢
        simp only [Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
          Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
        split_ifs <;> omega
      · simp only [Fin.reduceFinMk, Fin.isValue] at hk ⊢
        simp only [Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
          Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
        split_ifs <;> omega
  unfold unitStepToward
  by_cases h0 : x 0 ≠ y 0
  · rw [if_pos h0]; exact hmem_coord 0 h0
  · rw [if_neg h0]
    by_cases h1 : x 1 ≠ y 1
    · rw [if_pos h1]; exact hmem_coord 1 h1
    · rw [if_neg h1]
      have h2 : x 2 ≠ y 2 := by
        intro h2eq; apply hne; funext i; fin_cases i
        · exact not_not.mp h0
        · exact not_not.mp h1
        · exact h2eq
      rw [if_pos h2]; exact hmem_coord 2 h2

private lemma bounded_scale_harnack {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (ι : Site → Option V) {β : ℝ} (hβ : 0 < β)
    (w : Site) {s : ℕ} (hs1 : 1 ≤ s) (hHom : IsHomogeneousInCube F ι β w (2 * s))
    {x y : Site} (hx : x ∈ closedCube w s) (hy : y ∈ closedCube w s)
    {vx vy a : V} (hιx : ι x = some vx) (hιy : ι y = some vy) :
    ((Real.exp β - Real.exp (-β)) / (Real.exp β + Real.exp (-β))) ^ (6 * s) * F.pair vx a ≤
      F.pair vy a := by
  let τ : ℝ := (Real.exp β - Real.exp (-β)) / (Real.exp β + Real.exp (-β))
  have hτ_pos : 0 < τ := tanh_ratio_pos hβ
  have hτ_le1 : τ ≤ 1 := by
    dsimp [τ]
    rw [div_le_one (add_pos (Real.exp_pos _) (Real.exp_pos _))]
    linarith [Real.exp_pos (-β)]
  have hind : ∀ (d : ℕ) (x : Site) (vx : V),
      x ∈ closedCube w s → ι x = some vx → l1Dist x y ≤ d →
      τ ^ d * F.pair vx a ≤ F.pair vy a := by
    intro d
    induction d with
    | zero =>
        intro x vx _ hιx hd
        have hxy : x = y := by
          funext i
          have hi : (x i - y i).natAbs ≤ 0 := by
            have := Finset.single_le_sum (f := fun j : Fin 3 => (x j - y j).natAbs)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            unfold l1Dist at hd; omega
          have := Int.natAbs_eq_zero.mp (Nat.le_zero.mp hi)
          omega
        subst hxy
        have hveq : vx = vy := Option.some.inj (hιx.symm.trans hιy)
        subst hveq; simp
    | succ d ih =>
        intro x vx hx hιx hd
        by_cases hxy : x = y
        · subst hxy
          have hveq : vx = vy := Option.some.inj (hιx.symm.trans hιy)
          subst hveq
          calc τ ^ (d + 1) * F.pair vx a
              ≤ 1 * F.pair vx a :=
                mul_le_mul_of_nonneg_right (pow_le_one₀ hτ_pos.le hτ_le1)
                  (finiteGraph_pair_nonneg_a4 F vx a)
            _ = F.pair vx a := one_mul _
        · obtain ⟨hx'_mem, hadj, hl1⟩ := unitStepToward_props hx hy hxy
          let x' := unitStepToward x y
          have hx_2s : x ∈ closedCube w (2 * s) :=
            AppA1Local261GProof.closedCube_mono w (by omega) hx
          have hx'_2s : x' ∈ closedCube w (2 * s) :=
            AppA1Local261GProof.closedCube_mono w (by omega) hx'_mem
          let vx' : V := (ι x').get (hHom.emb_some x' hx'_2s)
          have hιx' : ι x' = some vx' := (Option.some_get (hHom.emb_some x' hx'_2s)).symm
          have hlt_x : supDist x w < 2 * s := by
            have := (mem_closedCube_iff_supDist w x s).mp hx
            omega
          have hlt_x' : supDist x' w < 2 * s := by
            have := (mem_closedCube_iff_supDist w x' s).mp hx'_mem
            omega
          have hne_v : vx ≠ vx' := by
            intro hv
            have hxe : x = x' := hHom.emb_inj x hx_2s x' hx'_2s
              (hιx.trans ((congrArg some hv).trans hιx'.symm))
            have hl1' : l1Dist x' y + 1 = l1Dist x y := hl1
            rw [← hxe] at hl1'
            omega
          have hJ_xx' : F.J vx vx' = β := by
            rw [hHom.interior_bonds x hlt_x vx hιx vx']
            rw [if_pos ⟨x', hx'_2s, hιx', hadj⟩]
          have hJ_x'x : F.J vx' vx = β := by
            rw [hHom.interior_bonds x' hlt_x' vx' hιx' vx]
            have hadj' : Adjacent x' x := by
              unfold Adjacent at hadj ⊢
              simpa only [abs_sub_comm] using hadj
            rw [if_pos ⟨x, hx_2s, hιx, hadj'⟩]
          have hedge : τ ≤ F.pair vx vx' :=
            finiteGraph_pair_edge_lower F hne_v hβ.le hJ_xx'.ge hJ_x'x.ge
          have hstep : τ * F.pair vx a ≤ F.pair vx' a := by
            calc τ * F.pair vx a
                ≤ F.pair vx vx' * F.pair vx a :=
                  mul_le_mul_of_nonneg_right hedge (finiteGraph_pair_nonneg_a4 F vx a)
              _ = F.pair vx a * F.pair vx vx' := mul_comm _ _
              _ ≤ F.pair vx' a := finiteGraph_pair_mul_le_pair F vx vx' a
          have hl1' : l1Dist x' y + 1 = l1Dist x y := hl1
          have hih := ih x' vx' hx'_mem hιx' (by omega)
          calc τ ^ (d + 1) * F.pair vx a
              = τ ^ d * (τ * F.pair vx a) := by rw [pow_succ]; ring
            _ ≤ τ ^ d * F.pair vx' a := mul_le_mul_of_nonneg_left hstep (pow_nonneg hτ_pos.le d)
            _ ≤ F.pair vy a := hih
  have hl1_le : l1Dist x y ≤ 6 * s := by
    have hxy : supDist x y ≤ 2 * s := by
      have h1 := (mem_closedCube_iff_supDist w x s).mp hx
      have h2 := (mem_closedCube_iff_supDist w y s).mp hy
      have htri := supDist_triangle_a4 x w y
      rw [supDist_symm_a4 w y] at htri; omega
    unfold l1Dist
    rw [Fin.sum_univ_three]
    have hcoord : ∀ i : Fin 3, (x i - y i).natAbs ≤ 2 * s := fun i =>
      (Finset.le_sup (f := fun j : Fin 3 => ((x - y) j).natAbs) (Finset.mem_univ i)).trans hxy
    have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2
    omega
  exact hind (6 * s) x vx hx hιx hl1_le

/-! ### 4. Two-Sided `(J1)` Comparison & Shell Row-Sum Bound on Intact Subcubes -/

private lemma freeBox_pair_mono_a4 {β : ℝ} (hβ : 0 ≤ β) {Λ₁ Λ₂ : Finset Site}
    (hsub : Λ₁ ⊆ Λ₂) {x y : Site} (hx : x ∈ Λ₁) (hy : y ∈ Λ₁) :
    boxExpect β Λ₁ 0 (fun σ => spin (σ x) * spin (σ y)) ≤
      boxExpect β Λ₂ 0 (fun σ => spin (σ x) * spin (σ y)) := by
  classical
  let J₁ : Λ₂ → Λ₂ → ℝ := fun u v =>
    if u.1 ∈ Λ₁ ∧ v.1 ∈ Λ₁ then coupling β u.1 v.1 else 0
  let J₂ : Λ₂ → Λ₂ → ℝ := fun u v => coupling β u.1 v.1
  have hmono := gibbsMean_spinProd_mono J₁ J₂
    (fun u v => by dsimp [J₁]; split_ifs; unfold coupling; split_ifs; exact hβ; exact le_rfl; exact le_rfl)
    (fun u v => by dsimp [J₁, J₂]; split_ifs; exact le_rfl; unfold coupling; split_ifs; exact hβ; exact le_rfl)
    (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl)
    (Pi.single ⟨x, hsub hx⟩ 1 + Pi.single ⟨y, hsub hy⟩ 1)
  let rest : Finset Site := Λ₂ \ Λ₁
  let eqv : (Λ₂ → Bool) ≃ (Λ₁ → Bool) × (rest → Bool) :=
    { toFun := fun σ => (fun u => σ ⟨u.1, hsub u.2⟩, fun u => σ ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩)
      invFun := fun p u =>
        if h : u.1 ∈ Λ₁ then p.1 ⟨u.1, h⟩ else p.2 ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, h⟩⟩
      left_inv := fun σ => by funext u; by_cases h : u.1 ∈ Λ₁ <;> simp [h]
      right_inv := fun ⟨σ₁, σ₂⟩ => by
        ext u
        · simp [u.2]
        · have hu : u.1 ∉ Λ₁ := (Finset.mem_sdiff.mp u.2).2; simp [hu] }
  have hw1 : ∀ σ : Λ₂ → Bool,
      weight J₁ (fun _ => 0) σ = weight (fun u v : Λ₁ => coupling β u.1 v.1) (fun _ => 0) (eqv σ).1 := by
    intro σ; unfold weight interaction; congr 1
    simp only [zero_mul, Finset.sum_const_zero, add_zero]; congr 1
    have hi : ∀ u : Λ₂,
        (∑ v : Λ₂, J₁ u v * (spin (σ u) * spin (σ v))) =
        if u.1 ∈ Λ₁ then ∑ v : Λ₁, coupling β u.1 v.1 * (spin (σ u) * spin (σ ⟨v.1, hsub v.2⟩)) else 0 := by
      intro u; by_cases hu : u.1 ∈ Λ₁
      · rw [if_pos hu]
        rw [show (∑ v : Λ₂, J₁ u v * (spin (σ u) * spin (σ v))) =
            ∑ v ∈ Finset.univ.filter (fun v : Λ₂ => v.1 ∈ Λ₁), J₁ u v * (spin (σ u) * spin (σ v)) from by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv => by
            have hv' : v.1 ∉ Λ₁ := by simpa using hv
            simp [J₁, hu, hv']]
        refine Finset.sum_bij (fun v hv => (⟨v.1, (Finset.mem_filter.mp hv).2⟩ : Λ₁))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
          (fun v _ => ⟨⟨v.1, hsub v.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩, rfl⟩)
          (fun v hv => by simp [J₁, hu, (Finset.mem_filter.mp hv).2])
      · rw [if_neg hu]; exact Finset.sum_eq_zero fun v _ => by simp [J₁, hu]
    simp_rw [hi]
    rw [← Finset.sum_filter (p := fun u : Λ₂ => u.1 ∈ Λ₁)]
    refine Finset.sum_bij (fun u hu => (⟨u.1, (Finset.mem_filter.mp hu).2⟩ : Λ₁))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
      (fun u _ => ⟨⟨u.1, hsub u.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩, rfl⟩)
      (fun u hu => by simp [eqv, (Finset.mem_filter.mp hu).2])
  have hZ1 : partitionFn J₁ (fun _ => 0) =
      (Fintype.card (rest → Bool) : ℝ) * partitionFn (fun u v : Λ₁ => coupling β u.1 v.1) (fun _ => 0) := by
    unfold partitionFn; rw [← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type]
    have hrew : ∀ p₁ p₂, weight J₁ (fun _ => 0) (eqv.symm (p₁, p₂)) =
        weight (fun u v : Λ₁ => coupling β u.1 v.1) (fun _ => 0) p₁ := fun p₁ p₂ => by
      simpa using hw1 (eqv.symm (p₁, p₂))
    simp_rw [hrew, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hN1 : (∑ σ : Λ₂ → Bool, weight J₁ (fun _ => 0) σ *
        spinProd (Pi.single ⟨x, hsub hx⟩ 1 + Pi.single ⟨y, hsub hy⟩ 1) σ) =
      (Fintype.card (rest → Bool) : ℝ) *
        (∑ σ₁ : Λ₁ → Bool, weight (fun u v : Λ₁ => coupling β u.1 v.1) (fun _ => 0) σ₁ *
          (spin (σ₁ ⟨x, hx⟩) * spin (σ₁ ⟨y, hy⟩))) := by
    rw [← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type]
    have hrew : ∀ p₁ p₂,
        weight J₁ (fun _ => 0) (eqv.symm (p₁, p₂)) *
          spinProd (Pi.single ⟨x, hsub hx⟩ 1 + Pi.single ⟨y, hsub hy⟩ 1) (eqv.symm (p₁, p₂)) =
        weight (fun u v : Λ₁ => coupling β u.1 v.1) (fun _ => 0) p₁ *
          (spin (p₁ ⟨x, hx⟩) * spin (p₁ ⟨y, hy⟩)) := by
      intro p₁ p₂
      have hw' : weight J₁ (fun _ => 0) (eqv.symm (p₁, p₂)) =
          weight (fun u v : Λ₁ => coupling β u.1 v.1) (fun _ => 0) p₁ := by
        simpa using hw1 (eqv.symm (p₁, p₂))
      rw [hw', spinProd_add, spinProd_single, spinProd_single]
      simp [eqv, hx, hy]
    simp_rw [hrew, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hcard_pos : (0 : ℝ) < (Fintype.card (rest → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := rest → Bool)
  have hlhs : gibbsMean J₁ (fun _ => 0) (spinProd (Pi.single ⟨x, hsub hx⟩ 1 + Pi.single ⟨y, hsub hy⟩ 1)) =
      boxExpect β Λ₁ 0 (fun σ => spin (σ x) * spin (σ y)) := by
    unfold gibbsMean boxExpect; rw [hN1, hZ1, mul_div_mul_left _ _ hcard_pos.ne']
    congr 1; refine Finset.sum_congr rfl fun σ₁ _ => by simp [extend, hx, hy]
  have hrhs : gibbsMean J₂ (fun _ => 0) (spinProd (Pi.single ⟨x, hsub hx⟩ 1 + Pi.single ⟨y, hsub hy⟩ 1)) =
      boxExpect β Λ₂ 0 (fun σ => spin (σ x) * spin (σ y)) := by
    unfold gibbsMean boxExpect; congr 1
    refine Finset.sum_congr rfl fun σ₂ _ => ?_
    rw [spinProd_add, spinProd_single, spinProd_single]
    simp [J₂, extend, hsub hx, hsub hy]
  linarith

private lemma adjacent_supDist_le_one {q q' : Site} (hadj : Adjacent q q') :
    supDist q' q ≤ 1 := by
  unfold supDist supNorm
  refine Finset.sup_le fun i _ => ?_
  have hsum1 : ∑ j : Fin 3, |q j - q' j| = 1 := hadj
  have hle1 : |q i - q' i| ≤ 1 := by
    have := Finset.single_le_sum (f := fun j : Fin 3 => |q j - q' j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    omega
  have habs : ((q' - q) i).natAbs = (q i - q' i).natAbs := by
    have : (q' - q) i = -(q i - q' i) := by simp [Pi.sub_apply]
    rw [this, Int.natAbs_neg]
  rw [habs]
  exact Int.ofNat_le.mp ((Int.abs_eq_natAbs _).symm.trans_le hle1)

/-- Elementary row-sum bound on the shell `S_u = closedCube u (138 * l) \ closedCube u (22 * l - 1)`
using `F.pair vq vq' ≤ C_J1 * criticalA (max (supDist q q') 1)` and `pPlus < 3 / 2 < 2`. -/
private lemma shell_row_sum_le {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (ι : Site → Option V) (u : Site) {l : ℕ}
    {pPlus c_A C_A C_J1 : ℝ}
    (hpP_gt1 : 1 < pPlus) (hpP_lt2 : pPlus < 2)
    (hc_A : 0 < c_A) (hC_A : 0 < C_A) (hC_J1 : 0 < C_J1)
    (hA_pos : ∀ r : ℕ, 0 < criticalA r)
    (hA_ratio : ∀ r r' : ℕ, 1 ≤ r → r ≤ r' →
      c_A * ((r' : ℝ) / (r : ℝ)) ^ (1 : ℝ) ≤ criticalA r / criticalA r' ∧
      criticalA r / criticalA r' ≤ C_A * ((r' : ℝ) / (r : ℝ)) ^ pPlus)
    (hl1 : 1 ≤ l)
    (hJ1 : ∀ (p q : Site) (vp vq : V),
      p ∈ closedCube u (140 * l) → q ∈ closedCube u (140 * l) →
      ι p = some vp → ι q = some vq →
      F.pair vp vq ≤ C_J1 * criticalA (max (supDist p q) 1))
    (q : Site) (hq : q ∈ closedCube u (138 * l) \ closedCube u (22 * l - 1))
    (vq : V) (hιq : ι q = some vq) :
    (∑ q' ∈ closedCube u (138 * l) \ closedCube u (22 * l - 1),
      match ι q' with
      | some vq' => F.pair vq vq'
      | none => 0) ≤
      (C_J1 * C_A + 96 * C_J1 * C_A + 96 * 276 ^ 3 * C_J1 * c_A⁻¹) *
        (l : ℝ) ^ 3 * criticalA l := by
  classical
  let S_u := closedCube u (138 * l) \ closedCube u (22 * l - 1)
  have hq140 : q ∈ closedCube u (140 * l) :=
    AppA1Local261GProof.closedCube_mono u (by omega) (Finset.mem_sdiff.mp hq).1
  have hterm : ∀ q' ∈ S_u,
      (match ι q' with | some vq' => F.pair vq vq' | none => 0) ≤
        C_J1 * criticalA (max (supDist q q') 1) := by
    intro q' hq'
    have hq'140 : q' ∈ closedCube u (140 * l) :=
      AppA1Local261GProof.closedCube_mono u (by omega) (Finset.mem_sdiff.mp hq').1
    cases hιq' : ι q' with
    | none => exact mul_nonneg hC_J1.le (hA_pos _).le
    | some vq' => exact hJ1 q q' vq vq' hq140 hq'140 hιq hιq'
  have hS_sub : S_u ⊆ closedCube q (276 * l) := by
    intro q' hq'
    have h1 := (mem_closedCube_iff_supDist u q (138 * l)).mp (Finset.mem_sdiff.mp hq).1
    have h2 := (mem_closedCube_iff_supDist u q' (138 * l)).mp (Finset.mem_sdiff.mp hq').1
    have htri := supDist_triangle_a4 q' u q
    rw [supDist_symm_a4 u q] at htri
    exact (mem_closedCube_iff_supDist q q' (276 * l)).mpr (by omega)
  have hle_cube : (∑ q' ∈ S_u, match ι q' with | some vq' => F.pair vq vq' | none => 0) ≤
      ∑ q' ∈ closedCube q (276 * l), C_J1 * criticalA (max (supDist q q') 1) :=
    (Finset.sum_le_sum hterm).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ => mul_nonneg hC_J1.le (hA_pos _).le)
  -- Group `closedCube q (276 * l)` by `k = supDist q q' ∈ range (276 * l + 1)`
  have hgrp : (∑ q' ∈ closedCube q (276 * l), C_J1 * criticalA (max (supDist q q') 1)) =
      ∑ k ∈ Finset.range (276 * l + 1),
        (((closedCube q (276 * l)).filter (fun q' => supDist q q' = k)).card : ℝ) *
          (C_J1 * criticalA (max k 1)) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun q' => supDist q q')
      (t := Finset.range (276 * l + 1))
      (fun q' hq' => Finset.mem_range.mpr (by
        have := (mem_closedCube_iff_supDist q q' (276 * l)).mp hq'; rw [supDist_symm_a4]; omega))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcongr : (∑ x ∈ (closedCube q (276 * l)).filter (fun q' => supDist q q' = k),
        C_J1 * criticalA (max (supDist q x) 1)) =
      ∑ _x ∈ (closedCube q (276 * l)).filter (fun q' => supDist q q' = k),
        C_J1 * criticalA (max k 1) :=
      Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl1
  have hl_ge1 : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr hl1
  have hA1_le : criticalA 1 ≤ C_A * (l : ℝ) ^ 3 * criticalA l := by
    have hhi := (hA_ratio 1 l le_rfl hl1).2
    rw [Nat.cast_one, div_one] at hhi
    have h1 : criticalA 1 ≤ C_A * (l : ℝ) ^ pPlus * criticalA l :=
      (div_le_iff₀ (hA_pos l)).mp hhi
    have hpow : (l : ℝ) ^ pPlus ≤ (l : ℝ) ^ (3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hl_ge1 (by linarith)
    have h3 : (l : ℝ) ^ (3 : ℝ) = (l : ℝ) ^ 3 := by norm_cast
    rw [h3] at hpow
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC_A.le) (hA_pos l).le)
  have hcard_k : ∀ k : ℕ, 1 ≤ k →
      (((closedCube q (276 * l)).filter (fun q' => supDist q q' = k)).card : ℝ) ≤ 96 * (k : ℝ) ^ 2 := by
    intro k hk
    have hsub_sh : (closedCube q (276 * l)).filter (fun q' => supDist q q' = k) ⊆
        (closedCube q k).filter (fun q' => supDist q' q = k) := by
      intro q' hq'
      have heq : supDist q' q = k := by rw [supDist_symm_a4]; exact (Finset.mem_filter.mp hq').2
      exact Finset.mem_filter.mpr ⟨(mem_closedCube_iff_supDist q q' k).mpr heq.le, heq⟩
    have hcast : (((closedCube q (276 * l)).filter (fun q' => supDist q q' = k)).card : ℝ) ≤
        26 * (k : ℝ) ^ 2 :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub_sh)).trans (card_shell_supDist_le q hk)
    nlinarith [sq_nonneg (k : ℝ)]
  have hcard0 : (((closedCube q (276 * l)).filter (fun q' => supDist q q' = 0)).card : ℝ) ≤ 1 := by
    have hsub0 : (closedCube q (276 * l)).filter (fun q' => supDist q q' = 0) ⊆ {q} := by
      intro q' hq'
      rw [Finset.mem_singleton]
      by_contra hne
      have := supDist_pos_of_ne_a4 (Ne.symm hne)
      have := (Finset.mem_filter.mp hq').2
      omega
    exact_mod_cast (Finset.card_le_card hsub0).trans (by simp)
  -- Split `range (276 * l + 1)` into `{0}`, `Icc 1 l`, and `Icc (l + 1) (276 * l)`
  have hsplit1 : Finset.range (276 * l + 1) =
      insert 0 (Finset.Icc 1 l ∪ Finset.Icc (l + 1) (276 * l)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj1 : (0 : ℕ) ∉ Finset.Icc 1 l ∪ Finset.Icc (l + 1) (276 * l) := by simp
  have hdisj2 : Disjoint (Finset.Icc 1 l) (Finset.Icc (l + 1) (276 * l)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2; omega
  rw [hgrp, hsplit1, Finset.sum_insert hdisj1, Finset.sum_union hdisj2] at hle_cube
  have hpart0 : (((closedCube q (276 * l)).filter (fun q' => supDist q q' = 0)).card : ℝ) *
      (C_J1 * criticalA (max 0 1)) ≤ C_J1 * C_A * (l : ℝ) ^ 3 * criticalA l := by
    calc _ ≤ 1 * (C_J1 * criticalA 1) :=
          mul_le_mul_of_nonneg_right hcard0 (mul_nonneg hC_J1.le (hA_pos 1).le)
      _ = C_J1 * criticalA 1 := one_mul _
      _ ≤ C_J1 * (C_A * (l : ℝ) ^ 3 * criticalA l) := mul_le_mul_of_nonneg_left hA1_le hC_J1.le
      _ = C_J1 * C_A * (l : ℝ) ^ 3 * criticalA l := by ring
  have hpart1 : (∑ k ∈ Finset.Icc 1 l,
      (((closedCube q (276 * l)).filter (fun q' => supDist q q' = k)).card : ℝ) *
        (C_J1 * criticalA (max k 1))) ≤ 96 * C_J1 * C_A * (l : ℝ) ^ 3 * criticalA l := by
    have hterm1 : ∀ k ∈ Finset.Icc 1 l,
        (((closedCube q (276 * l)).filter (fun q' => supDist q q' = k)).card : ℝ) *
          (C_J1 * criticalA (max k 1)) ≤ 96 * C_J1 * C_A * (l : ℝ) ^ 2 * criticalA l := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkl : k ≤ l := (Finset.mem_Icc.mp hk).2
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      rw [max_eq_left hk1]
      have hAk : criticalA k ≤ C_A * ((l : ℝ) / (k : ℝ)) ^ pPlus * criticalA l :=
        (div_le_iff₀ (hA_pos l)).mp (hA_ratio k l hk1 hkl).2
      have hk_pow : (k : ℝ) ^ 2 * ((l : ℝ) / (k : ℝ)) ^ pPlus ≤ (l : ℝ) ^ 2 := by
        rw [Real.div_rpow hl_pos.le hk_pos.le, show (k : ℝ) ^ 2 = (k : ℝ) ^ (2 : ℝ) by norm_cast]
        have hrew : (k : ℝ) ^ (2 : ℝ) * ((l : ℝ) ^ pPlus / (k : ℝ) ^ pPlus) =
            (l : ℝ) ^ pPlus * (k : ℝ) ^ (2 - pPlus) := by
          rw [Real.rpow_sub hk_pos]; ring
        rw [hrew]
        have hkl_r : (k : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hkl
        have h1 : (k : ℝ) ^ (2 - pPlus) ≤ (l : ℝ) ^ (2 - pPlus) :=
          Real.rpow_le_rpow hk_pos.le hkl_r (by linarith)
        calc (l : ℝ) ^ pPlus * (k : ℝ) ^ (2 - pPlus)
            ≤ (l : ℝ) ^ pPlus * (l : ℝ) ^ (2 - pPlus) :=
              mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hl_pos.le _)
          _ = (l : ℝ) ^ (pPlus + (2 - pPlus)) := (Real.rpow_add hl_pos _ _).symm
          _ = (l : ℝ) ^ (2 : ℝ) := by congr 1; ring
          _ = (l : ℝ) ^ 2 := by norm_cast
      calc (((closedCube q (276 * l)).filter (fun q' => supDist q q' = k)).card : ℝ) *
              (C_J1 * criticalA k)
          ≤ (96 * (k : ℝ) ^ 2) * (C_J1 * (C_A * ((l : ℝ) / (k : ℝ)) ^ pPlus * criticalA l)) :=
            mul_le_mul (hcard_k k hk1) (mul_le_mul_of_nonneg_left hAk hC_J1.le)
              (mul_nonneg hC_J1.le (hA_pos k).le) (by positivity)
        _ = 96 * C_J1 * C_A * ((k : ℝ) ^ 2 * ((l : ℝ) / (k : ℝ)) ^ pPlus) * criticalA l := by ring
        _ ≤ 96 * C_J1 * C_A * (l : ℝ) ^ 2 * criticalA l :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_pow (by positivity)) (hA_pos l).le
    calc _ ≤ ∑ _k ∈ Finset.Icc 1 l, (96 * C_J1 * C_A * (l : ℝ) ^ 2 * criticalA l) :=
          Finset.sum_le_sum hterm1
      _ = ((Finset.Icc 1 l).card : ℝ) * (96 * C_J1 * C_A * (l : ℝ) ^ 2 * criticalA l) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = 96 * C_J1 * C_A * (l : ℝ) ^ 3 * criticalA l := by
          rw [Nat.card_Icc, Nat.add_sub_cancel]; ring
  have hpart2 : (∑ k ∈ Finset.Icc (l + 1) (276 * l),
      (((closedCube q (276 * l)).filter (fun q' => supDist q q' = k)).card : ℝ) *
        (C_J1 * criticalA (max k 1))) ≤ 96 * 276 ^ 3 * C_J1 * c_A⁻¹ * (l : ℝ) ^ 3 * criticalA l := by
    have hterm2 : ∀ k ∈ Finset.Icc (l + 1) (276 * l),
        (((closedCube q (276 * l)).filter (fun q' => supDist q q' = k)).card : ℝ) *
          (C_J1 * criticalA (max k 1)) ≤ 96 * 276 ^ 2 * C_J1 * c_A⁻¹ * (l : ℝ) ^ 2 * criticalA l := by
      intro k hk
      have hlk : l ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
      have hk1 : 1 ≤ k := hl1.trans hlk
      have hk_hi : k ≤ 276 * l := (Finset.mem_Icc.mp hk).2
      rw [max_eq_left hk1]
      have hAk : criticalA k ≤ c_A⁻¹ * criticalA l := by
        have hlo := (hA_ratio l k hl1 hlk).1
        rw [Real.rpow_one] at hlo
        have hrat1 : (1 : ℝ) ≤ (k : ℝ) / (l : ℝ) := by
          rw [one_le_div hl_pos]; exact_mod_cast hlk
        have hc : c_A ≤ criticalA l / criticalA k :=
          (by linarith [mul_le_mul_of_nonneg_left hrat1 hc_A.le] : c_A ≤ c_A * ((k : ℝ) / (l : ℝ))).trans hlo
        have h2 : c_A * criticalA k ≤ criticalA l := (le_div_iff₀ (hA_pos k)).mp hc
        have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc_A.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hc_A.ne', one_mul] at h3
      have hk_sq : (k : ℝ) ^ 2 ≤ (276 * (l : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast hk_hi) 2
      have hAl_pos : 0 < criticalA l := hA_pos l
      calc (((closedCube q (276 * l)).filter (fun q' => supDist q q' = k)).card : ℝ) *
              (C_J1 * criticalA k)
          ≤ (96 * (k : ℝ) ^ 2) * (C_J1 * (c_A⁻¹ * criticalA l)) :=
            mul_le_mul (hcard_k k hk1) (mul_le_mul_of_nonneg_left hAk hC_J1.le)
              (mul_nonneg hC_J1.le (hA_pos k).le) (by positivity)
        _ ≤ (96 * (276 * (l : ℝ)) ^ 2) * (C_J1 * (c_A⁻¹ * criticalA l)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_sq (by norm_num)) (by positivity)
        _ = 96 * 276 ^ 2 * C_J1 * c_A⁻¹ * (l : ℝ) ^ 2 * criticalA l := by ring
    have hAl_pos : 0 < criticalA l := hA_pos l
    calc _ ≤ ∑ _k ∈ Finset.Icc (l + 1) (276 * l),
            (96 * 276 ^ 2 * C_J1 * c_A⁻¹ * (l : ℝ) ^ 2 * criticalA l) :=
          Finset.sum_le_sum hterm2
      _ = ((Finset.Icc (l + 1) (276 * l)).card : ℝ) *
            (96 * 276 ^ 2 * C_J1 * c_A⁻¹ * (l : ℝ) ^ 2 * criticalA l) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (276 * (l : ℝ)) * (96 * 276 ^ 2 * C_J1 * c_A⁻¹ * (l : ℝ) ^ 2 * criticalA l) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [Nat.card_Icc]; exact_mod_cast (by omega : 276 * l + 1 - (l + 1) ≤ 276 * l)
      _ = 96 * 276 ^ 3 * C_J1 * c_A⁻¹ * (l : ℝ) ^ 3 * criticalA l := by ring
  linarith

/-! ### 5. Coordinate-Wise Chaining of Step Size `l` Inside `closedCube w s` -/

private def bigStepToward (l : ℕ) (y p : Site) : Site :=
  fun i => if p i ≤ y i then min (y i) (p i + (l : ℤ)) else max (y i) (p i - (l : ℤ))

private lemma bigStepToward_mem {w y p : Site} {s l : ℕ}
    (hp : p ∈ closedCube w s) (hy : y ∈ closedCube w s) :
    bigStepToward l y p ∈ closedCube w s := by
  refine Fintype.mem_piFinset.mpr fun i => ?_
  have h1 := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hp i)
  have h2 := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hy i)
  simp only [bigStepToward, Finset.mem_Icc]
  split_ifs <;> omega

private lemma bigStepToward_supDist {l : ℕ} (y p : Site) :
    supDist p (bigStepToward l y p) ≤ l := by
  unfold supDist supNorm
  refine Finset.sup_le fun i _ => ?_
  simp only [Pi.sub_apply, bigStepToward]
  split_ifs <;> omega

private lemma bigStepToward_iter_dist {l : ℕ} (y p : Site) (n : ℕ) (i : Fin 3) :
    ((bigStepToward l y)^[n] p i - y i).natAbs ≤ (p i - y i).natAbs - n * l := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', Nat.succ_mul]
      set q := (bigStepToward l y)^[n] p
      have h1 : (bigStepToward l y q i - y i).natAbs ≤ (q i - y i).natAbs - l := by
        simp only [bigStepToward]; split_ifs <;> omega
      omega

private lemma bigStepToward_reaches {w x y : Site} {s l n : ℕ}
    (hx : x ∈ closedCube w s) (hy : y ∈ closedCube w s) (hn : 2 * s ≤ n * l) :
    (bigStepToward l y)^[n] x = y := by
  funext i
  have h1 := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
  have h2 := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hy i)
  have h0 := bigStepToward_iter_dist (l := l) y x n i
  have hdist : (x i - y i).natAbs ≤ 2 * s := by omega
  have hzero : ((bigStepToward l y)^[n] x i - y i).natAbs = 0 := by omega
  have := Int.natAbs_eq_zero.mp hzero
  omega

/-! ### 6. Main Theorem: Discharge of `therm_lem_8_4_harnack` (`Therm` Lemma 8.4 / Lemmas A.3–A.4) -/

set_option maxHeartbeats 1200000 in
/-- **Discharge of `therm_lem_8_4_harnack` (`Therm` Lemma 8.4 / Lemmas A.3–A.4):**
arbitrary-exterior reflection Harnack comparison inside `Q_s(w)` for `F` homogeneous in
`Q_{2 s}(w)` (`2 s ≤ cstar * N`), proved from `Stage1PublishedInputs Δ E δ`, `HuangFoldAverage`
(`Huang` Lemma 10.1), and `HuangTwoVisit` (`Huang` eq. `(2.8)`). -/
theorem therm_lem_8_4_harnack_of_huang {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hFold : HuangFoldAverage)
    (hVisit : HuangTwoVisit) :
    ∃ cstar C_harn : ℝ, 0 < cstar ∧ 1 ≤ C_harn ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        let N := firstExcessScale β δ
        ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V) (ι : Site → Option V)
          (w x y : Site) (s : ℕ) (vx vy a : V),
          1 ≤ s → ((2 * s : ℕ) : ℝ) ≤ cstar * (N : ℝ) →
          IsHomogeneousInCube F ι β w (2 * s) →
          x ∈ closedCube w s → y ∈ closedCube w s →
          ι x = some vx → ι y = some vy →
          (∀ q ∈ closedCube w (2 * s), ι q ≠ some a) →
          F.pair vx a ≤ C_harn * F.pair vy a := by
  classical
  have hβc_pos : 0 < criticalCoupling := criticalCoupling_pos h
  obtain ⟨C_fold, hC_fold1, hFold_all⟩ := hFold
  let pMinus : ℝ := (1 + 2 * Δ) / 2
  let pPlus : ℝ := (2 * Δ + 3 / 2) / 2
  have hpM1 : 1 < pMinus := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpM2 : pMinus < 2 * Δ := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpP1 : 2 * Δ < pPlus := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  have hpP2 : pPlus < 3 / 2 := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  obtain ⟨c_A, C_A, hc_A, hC_A, -, hA_ratio⟩ :=
    h.critical.critical_pair_bounds pMinus pPlus hpM1 hpM2 hpP1 hpP2
  obtain ⟨c_G, C_G, hc_G, hC_G, hG_near⟩ := h.upstream.pair_near_critical
  obtain ⟨cstar_loc, _, C_loc, hcstar_loc, _, hC_loc, hloc_ev⟩ := h.upstream.local_est.exists_cstar
  have hA1_pos : 0 < criticalA 1 := h.critical.criticalA_pos 1
  -- Choose `K_sc ≥ 600` large enough that `C_loc^2 * A_{s/2} ≤ (c_G / 2) * A_{|v - q|}` for `|v - q| ≤ 140 l`
  let thresh_K : ℝ := 420 * (2 * C_loc ^ 2 / (c_A * c_G)) ^ (pMinus⁻¹)
  let K_sc : ℕ := max 600 (⌈thresh_K⌉₊ + 1)
  have hK_600 : 600 ≤ K_sc := le_max_left _ _
  have hK_gt : thresh_K < (K_sc : ℝ) := by
    have h1 : thresh_K ≤ (⌈thresh_K⌉₊ : ℝ) := Nat.le_ceil thresh_K
    have h2 : (⌈thresh_K⌉₊ + 1 : ℕ) ≤ K_sc := le_max_right _ _
    have h3 : ((⌈thresh_K⌉₊ : ℝ) + 1) ≤ (K_sc : ℝ) := by exact_mod_cast h2
    linarith
  have hK_pos : (0 : ℝ) < (K_sc : ℝ) := by positivity
  -- Constants for large-`s` one-step Harnack
  let C_J1 : ℝ := max (1 / criticalA 1) (C_G + C_loc ^ 2 * c_A⁻¹)
  have hC_J1_pos : 0 < C_J1 := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let c_lo : ℝ := (c_G / 2) / (C_A * (139 : ℝ) ^ pPlus)
  have hc_lo_pos : 0 < c_lo := by dsimp [c_lo]; positivity
  let C_hi : ℝ := C_J1 * c_A⁻¹
  have hC_hi_pos : 0 < C_hi := by dsimp [C_hi]; positivity
  let C_row : ℝ := C_J1 * C_A + 96 * C_J1 * C_A + 96 * 276 ^ 3 * C_J1 * c_A⁻¹
  have hC_row_pos : 0 < C_row := by dsimp [C_row]; positivity
  let C_step : ℝ := max 1 (C_fold * (2 * C_hi * C_row / c_lo ^ 2))
  have hC_step1 : 1 ≤ C_step := le_max_left _ _
  -- Constant for bounded `s < 2 * K_sc`
  let τ_c : ℝ := (Real.exp criticalCoupling - Real.exp (-criticalCoupling)) /
      (Real.exp criticalCoupling + Real.exp (-criticalCoupling))
  have hτc_pos : 0 < τ_c := tanh_ratio_pos hβc_pos
  let C_bdd : ℝ := (τ_c ^ (6 * (2 * K_sc)))⁻¹
  let C_harn : ℝ := max 1 (max C_bdd (C_step ^ (4 * K_sc)))
  have hC_harn1 : 1 ≤ C_harn := le_max_left _ _
  refine ⟨min 1 cstar_loc, C_harn, lt_min zero_lt_one hcstar_loc, hC_harn1, ?_⟩
  have hβ_gt_ev : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, criticalCoupling < β :=
    eventually_mem_nhdsWithin
  filter_upwards [hβ_gt_ev, hG_near, hloc_ev, h.upstream.free_state_exists,
    h.upstream.plus_state_exists, h.upstream.pair_eq_free, h.upstream.plus_trans_inv] with
    β hβ_gt hGβ hlocβ hfree_lim hplus_lim hpair_free htrans
  intro N V _ _ F ι w x y s vx vy a hs1 h2s_N hHom hx hy hιx hιy ha_out
  have hβ_pos : 0 < β := hβc_pos.trans hβ_gt
  have hβ_nn : 0 ≤ β := hβ_pos.le
  -- Case 1: Bounded `s < 2 * K_sc`
  by_cases hs_small : s < 2 * K_sc
  · have hτ_ge : τ_c ≤ (Real.exp β - Real.exp (-β)) / (Real.exp β + Real.exp (-β)) :=
      tanh_ratio_mono hβ_gt.le
    have hτ_le1 : τ_c ≤ 1 := by
      dsimp [τ_c]; rw [div_le_one (add_pos (Real.exp_pos _) (Real.exp_pos _))]
      linarith [Real.exp_pos (-criticalCoupling)]
    have hpow_le : τ_c ^ (6 * (2 * K_sc)) ≤
        ((Real.exp β - Real.exp (-β)) / (Real.exp β + Real.exp (-β))) ^ (6 * s) := by
      calc τ_c ^ (6 * (2 * K_sc))
          ≤ τ_c ^ (6 * s) := pow_le_pow_of_le_one hτc_pos.le hτ_le1 (by omega)
        _ ≤ ((Real.exp β - Real.exp (-β)) / (Real.exp β + Real.exp (-β))) ^ (6 * s) :=
            pow_le_pow_left₀ hτc_pos.le hτ_ge (6 * s)
    have hbdd := bounded_scale_harnack (a := a) F ι hβ_pos w hs1 hHom hx hy hιx hιy
    have hmul : τ_c ^ (6 * (2 * K_sc)) * F.pair vx a ≤ F.pair vy a :=
      (mul_le_mul_of_nonneg_right hpow_le (finiteGraph_pair_nonneg_a4 F vx a)).trans hbdd
    have hinv_pos : 0 < τ_c ^ (6 * (2 * K_sc)) := pow_pos hτc_pos _
    have h1 : F.pair vx a ≤ C_bdd * F.pair vy a := by
      dsimp [C_bdd]
      have := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hinv_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hinv_pos.ne', one_mul] at this
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right 1 _)) (finiteGraph_pair_nonneg_a4 F vy a))
  -- Case 2: Large `s ≥ 2 * K_sc`
  push Not at hs_small
  let l : ℕ := s / K_sc
  have hl2 : 2 ≤ l := by dsimp [l]; exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hl1 : 1 ≤ l := by omega
  have hKl_le_s : K_sc * l ≤ s := Nat.mul_div_le s K_sc
  have h600l_le_s : 600 * l ≤ s := (Nat.mul_le_mul_right l hK_600).trans hKl_le_s
  have hs_lt_Kl : s < K_sc * (l + 1) := by
    have hlt := Nat.lt_mul_div_succ s (by omega : 0 < K_sc)
    simpa [l, Nat.mul_comm] using hlt
  have hs_le_2Kl : s ≤ 2 * K_sc * l := by
    have : K_sc * (l + 1) ≤ 2 * K_sc * l := by nlinarith
    omega
  have h2s_nat_N : 2 * s ≤ N := by
    have h1 : ((2 * s : ℕ) : ℝ) ≤ (N : ℝ) := by
      have := h2s_N.trans (mul_le_mul_of_nonneg_right (min_le_left 1 cstar_loc) (Nat.cast_nonneg N))
      simpa using this
    exact Nat.cast_le.mp h1
  -- Helper: infinite-volume free & plus pair bounds for `closedCube u (s - 1)`
  have hA_ratio_1 : ∀ r r' : ℕ, 1 ≤ r → r ≤ r' →
      c_A * ((r' : ℝ) / (r : ℝ)) ^ (1 : ℝ) ≤ criticalA r / criticalA r' ∧
      criticalA r / criticalA r' ≤ C_A * ((r' : ℝ) / (r : ℝ)) ^ pPlus := by
    intro r r' hr hrr'
    obtain ⟨hlo, hhi⟩ := hA_ratio r r' hr hrr'
    refine ⟨?_, hhi⟩
    have hrat1 : (1 : ℝ) ≤ (r' : ℝ) / (r : ℝ) := by
      rw [one_le_div (Nat.cast_pos.mpr hr)]; exact_mod_cast hrr'
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hrat1 hpM1.le) hc_A.le).trans hlo
  -- Core one-step Harnack: for `u, v ∈ closedCube w s` with `supDist u v ≤ l`,
  -- `F.pair vu a ≤ C_step * F.pair vv a`.
  have hone_step : ∀ (u v : Site) (vu vv : V),
      u ∈ closedCube w s → v ∈ closedCube w s →
      supDist u v ≤ l → ι u = some vu → ι v = some vv →
      F.pair vu a ≤ C_step * F.pair vv a := by
    intro u v vu vv hu hv huv hιu hιv
    have hQu_sub : closedCube u s ⊆ closedCube w (2 * s) := by
      intro q hq
      have h1 := (mem_closedCube_iff_supDist u q s).mp hq
      have h2 := (mem_closedCube_iff_supDist w u s).mp hu
      have htri := supDist_triangle_a4 q u w
      exact (mem_closedCube_iff_supDist w q (2 * s)).mpr (by omega)
    have hHom_u : IsHomogeneousInCube F ι β u s :=
      isHomogeneousInCube_mono (by omega) hQu_sub hHom
    have hHom_200l : IsHomogeneousInCube F ι β u (200 * l) :=
      isHomogeneousInCube_mono (by omega)
        (AppA1Local261GProof.closedCube_mono u (by omega)) hHom_u
    have ha_out_200l : ∀ q ∈ closedCube u (200 * l), ι q ≠ some a := fun q hq =>
      ha_out q (hQu_sub (AppA1Local261GProof.closedCube_mono u (by omega) hq))
    -- 1. Two-sided `(J1)` on `closedCube u (140 * l)` inside `U_box = closedCube u (s - 1)`
    let U_box := closedCube u (s - 1)
    have h140_le_U : 140 * l ≤ s - 1 := by omega
    have hm_ub_U : ∀ p : Site, p ∈ closedCube u (140 * l) →
        0 ≤ boxMean β U_box (boundaryField β U_box (fun _ => 1)) p ∧
        boxMean β U_box (boundaryField β U_box (fun _ => 1)) p ≤ C_loc * √(criticalA (s / 2)) := by
      intro p hp
      have hsub_h : closedCube p (s / 2) ⊆ U_box := by
        intro q hq
        have h1 := (mem_closedCube_iff_supDist p q (s / 2)).mp hq
        have h2 := (mem_closedCube_iff_supDist u p (140 * l)).mp hp
        have htri := supDist_triangle_a4 q p u
        exact (mem_closedCube_iff_supDist u q (s - 1)).mpr (by omega)
      have hnb_h : ∀ q ∈ closedCube p (s / 2), neighbours q ⊆ U_box := by
        intro q hq q' hq'
        have h1 := (mem_closedCube_iff_supDist p q (s / 2)).mp hq
        have h2 := (mem_closedCube_iff_supDist u p (140 * l)).mp hp
        have h3 := adjacent_supDist_le_one (Finset.mem_filter.mp hq').2
        have htri1 := supDist_triangle_a4 q' q p
        have htri2 := supDist_triangle_a4 q' p u
        exact (mem_closedCube_iff_supDist u q' (s - 1)).mpr (by omega)
      have hp_self : p ∈ closedCube p (s / 2) :=
        (mem_closedCube_iff_supDist p p (s / 2)).mpr (by simp [supDist, supNorm])
      obtain ⟨hnn, hanti⟩ := (plusBox_pair_and_mean_antitone hβ_nn hsub_h hnb_h).2 p hp_self
      have hsh_N : ((s / 2 : ℕ) : ℝ) ≤ cstar_loc * (N : ℝ) :=
        (Nat.cast_le.mpr (by omega : s / 2 ≤ 2 * s)).trans
          (h2s_N.trans (mul_le_mul_of_nonneg_right (min_le_right 1 cstar_loc) (Nat.cast_nonneg N)))
      exact ⟨hnn, hanti.trans (hlocβ.1 p (s / 2) (by omega) hsh_N).2⟩
    have hfree_le_plusPair : ∀ p q : Site, p ∈ U_box → q ∈ U_box →
        boxExpect β U_box 0 (fun τ => spin (τ p) * spin (τ q)) ≤ plusPair β p q := by
      intro p q hpU hqU
      let obs : (Site → Bool) → ℝ := fun τ => spin (τ p) * spin (τ q)
      have hs_cont : Continuous spin := continuous_of_discreteTopology
      have hobs_cont : Continuous obs :=
        (hs_cont.comp (continuous_apply p)).mul (hs_cont.comp (continuous_apply q))
      have hobs_bdd : ∀ τ : Site → Bool, |obs τ| ≤ 1 := fun τ => by
        dsimp [obs]; cases τ p <;> cases τ q <;> norm_num [spin]
      have hlim : Tendsto (fun M : ℕ => boxExpect β (cube M) 0 obs) atTop (𝓝 (plusPair β p q)) := by
        have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hfree_lim
          (BoundedContinuousFunction.ofNormedAddCommGroup obs hobs_cont 1 fun τ => by
            simpa [Real.norm_eq_abs] using hobs_bdd τ)
        have heq : (fun M : ℕ => ∫ τ, obs τ ∂(boxLaw β (cube M) 0 : Measure (Site → Bool))) =
            (fun M : ℕ => boxExpect β (cube M) 0 obs) :=
          funext fun M => integral_boxLaw_eq_boxExpect β (cube M) 0 obs hobs_cont hobs_bdd
        change Tendsto (fun M : ℕ => ∫ τ, obs τ ∂(boxLaw β (cube M) 0 : Measure (Site → Bool))) atTop
          (𝓝 (∫ τ, obs τ ∂(fieldState β 0 : Measure (Site → Bool)))) at ht
        rw [heq] at ht
        have hpp : plusPair β p q = ∫ τ, obs τ ∂(fieldState β 0 : Measure (Site → Bool)) := by
          rw [hpair_free p q]; unfold stateCorr
          have hprod : (fun σ : Site → Bool => ∏ i : Fin 2, spin (σ (![p, q] i))) = obs := by
            funext σ; simp [obs, Fin.prod_univ_two]
          simp_rw [hprod]; exact ht.limUnder_eq
        rwa [hpp]
      refine ge_of_tendsto hlim ?_
      refine Filter.eventually_atTop.mpr ⟨supNorm u + s + 2, fun M hM => ?_⟩
      have hsubM : U_box ⊆ cube M := by
        intro q' hq'
        have hdw := (mem_closedCube_iff_supDist u q' (s - 1)).mp hq'
        simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc]
        intro i
        have h1 : ((q' - u) i).natAbs ≤ s - 1 :=
          (Finset.le_sup (f := fun j : Fin 3 => ((q' - u) j).natAbs) (Finset.mem_univ i)).trans hdw
        have h2 : (u i).natAbs ≤ supNorm u :=
          Finset.le_sup (f := fun j : Fin 3 => (u j).natAbs) (Finset.mem_univ i)
        have hw_i : (q' i).natAbs ≤ ((q' - u) i).natAbs + (u i).natAbs := by
          have : q' i = (q' - u) i + u i := by simp
          rw [this]; exact Int.natAbs_add_le _ _
        exact abs_le.mp ((Int.abs_eq_natAbs _).trans_le (Int.ofNat_le.mpr (by omega)))
      exact freeBox_pair_mono_a4 hβ_nn hsubM hpU hqU
    have hplusPair_le_plusBox : ∀ p q : Site, p ∈ U_box → q ∈ U_box →
        plusPair β p q ≤ plusBoxExpect β U_box (fun τ => spin (τ p) * spin (τ q)) := by
      intro p q hpU hqU
      let obs : (Site → Bool) → ℝ := fun τ => spin (τ p) * spin (τ q)
      have hs_cont : Continuous spin := continuous_of_discreteTopology
      have hobs_cont : Continuous obs :=
        (hs_cont.comp (continuous_apply p)).mul (hs_cont.comp (continuous_apply q))
      have hobs_bdd : ∀ τ : Site → Bool, |obs τ| ≤ 1 := fun τ => by
        dsimp [obs]; cases τ p <;> cases τ q <;> norm_num [spin]
      have hlim : Tendsto (fun M : ℕ => plusBoxExpect β (cube M) obs) atTop (𝓝 (plusPair β p q)) := by
        have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hplus_lim
          (BoundedContinuousFunction.ofNormedAddCommGroup obs hobs_cont 1 fun τ => by
            simpa [Real.norm_eq_abs] using hobs_bdd τ)
        have heq : (fun M : ℕ => ∫ τ, obs τ ∂(plusBoxLaw β (cube M) 0 : Measure (Site → Bool))) =
            (fun M : ℕ => plusBoxExpect β (cube M) obs) := funext fun M => by
          unfold plusBoxLaw plusBoxExpect
          have hadd : (fun x : Site => (0 : Site → ℝ) x + boundaryField β (cube M) (fun _ => 1) x) =
              boundaryField β (cube M) (fun _ => 1) := by funext x; simp
          rw [hadd]
          exact integral_boxLaw_eq_boxExpect β (cube M) (boundaryField β (cube M) (fun _ => 1))
            obs hobs_cont hobs_bdd
        change Tendsto (fun M : ℕ => ∫ τ, obs τ ∂(plusBoxLaw β (cube M) 0 : Measure (Site → Bool))) atTop
          (𝓝 (∫ τ, obs τ ∂(plusState β : Measure (Site → Bool)))) at ht
        rw [heq] at ht
        exact ht
      refine le_of_tendsto hlim ?_
      refine Filter.eventually_atTop.mpr ⟨supNorm u + s + 3, fun M hM => ?_⟩
      have hsubM : U_box ⊆ cube M := by
        intro q' hq'
        have hdw := (mem_closedCube_iff_supDist u q' (s - 1)).mp hq'
        simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc]
        intro i
        have h1 : ((q' - u) i).natAbs ≤ s - 1 :=
          (Finset.le_sup (f := fun j : Fin 3 => ((q' - u) j).natAbs) (Finset.mem_univ i)).trans hdw
        have h2 : (u i).natAbs ≤ supNorm u :=
          Finset.le_sup (f := fun j : Fin 3 => (u j).natAbs) (Finset.mem_univ i)
        have hw_i : (q' i).natAbs ≤ ((q' - u) i).natAbs + (u i).natAbs := by
          have : q' i = (q' - u) i + u i := by simp
          rw [this]; exact Int.natAbs_add_le _ _
        exact abs_le.mp ((Int.abs_eq_natAbs _).trans_le (Int.ofNat_le.mpr (by omega)))
      have hnbM : ∀ q' ∈ U_box, neighbours q' ⊆ cube M := by
        intro q' hq' q'' hq''
        have h1 := (mem_closedCube_iff_supDist u q' (s - 1)).mp hq'
        have h2 := adjacent_supDist_le_one (Finset.mem_filter.mp hq'').2
        have htri := supDist_triangle_a4 q'' q' u
        simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc]
        intro i
        have hq''u : supDist q'' u ≤ s := by omega
        have ha : ((q'' - u) i).natAbs ≤ s :=
          (Finset.le_sup (f := fun j : Fin 3 => ((q'' - u) j).natAbs) (Finset.mem_univ i)).trans hq''u
        have hb : (u i).natAbs ≤ supNorm u :=
          Finset.le_sup (f := fun j : Fin 3 => (u j).natAbs) (Finset.mem_univ i)
        have hw_i : (q'' i).natAbs ≤ ((q'' - u) i).natAbs + (u i).natAbs := by
          have : q'' i = (q'' - u) i + u i := by simp
          rw [this]; exact Int.natAbs_add_le _ _
        exact abs_le.mp ((Int.abs_eq_natAbs _).trans_le (Int.ofNat_le.mpr (by omega)))
      exact (plusBox_pair_and_mean_antitone hβ_nn hsubM hnbM).1 p hpU q hqU
    -- Pair upper bound on `closedCube u (140 * l)`
    have hJ1_ub : ∀ (p q : Site) (vp vq : V),
        p ∈ closedCube u (140 * l) → q ∈ closedCube u (140 * l) →
        ι p = some vp → ι q = some vq →
        F.pair vp vq ≤ C_J1 * criticalA (max (supDist p q) 1) := by
      intro p q vp vq hp hq hιp hιq
      have hpU : p ∈ U_box := AppA1Local261GProof.closedCube_mono u h140_le_U hp
      have hqU : q ∈ U_box := AppA1Local261GProof.closedCube_mono u h140_le_U hq
      obtain ⟨_, hF_hi, hF_diff, _⟩ :=
        j1_homogeneous_pair_sandwich F ι β u s hβ_nn (by omega) hHom_u
          U_box Finset.Subset.rfl p q hpU hqU vp vq hιp hιq
      by_cases hpq : p = q
      · subst hpq
        have heq : vp = vq := Option.some.inj (hιp.symm.trans hιq)
        subst heq
        have hm1 : max (supDist p p) 1 = 1 := by simp [supDist, supNorm]
        rw [hm1, finiteGraph_pair_self_a4 F vp]
        calc (1 : ℝ) = (1 / criticalA 1) * criticalA 1 := by field_simp [hA1_pos.ne']
          _ ≤ C_J1 * criticalA 1 := mul_le_mul_of_nonneg_right (le_max_left _ _) hA1_pos.le
      · have hd1 : 1 ≤ supDist p q := supDist_pos_of_ne_a4 hpq
        rw [max_eq_left hd1]
        have hd_le_sh : supDist p q ≤ s / 2 := by
          have h1 := (mem_closedCube_iff_supDist u p (140 * l)).mp hp
          have h2 := (mem_closedCube_iff_supDist u q (140 * l)).mp hq
          have htri := supDist_triangle_a4 p u q
          rw [supDist_symm_a4 u q] at htri
          omega
        have hpp_ub : plusPair β p q ≤ C_G * criticalA (supDist p q) := by
          have htr : plusPair β p q = plusPair β 0 (q - p) := by
            have := (htrans p q (-p)).1
            simpa [add_neg_cancel, sub_eq_add_neg, add_comm] using this.symm
          rw [htr]
          have hne : q - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hpq)
          have hmin : min (supNorm (q - p)) N = supDist p q := by
            have hsn : supNorm (q - p) = supDist p q := by rw [supDist_symm_a4]; rfl
            rw [hsn, min_eq_left (by omega)]
          have := (hGβ (q - p) hne).2
          rwa [hmin] at this
        have hAsh_le : criticalA (s / 2) ≤ c_A⁻¹ * criticalA (supDist p q) := by
          have hlo := (hA_ratio (supDist p q) (s / 2) hd1 hd_le_sh).1
          have hrat1 : (1 : ℝ) ≤ ((s / 2 : ℕ) : ℝ) / (supDist p q : ℝ) := by
            rw [one_le_div (Nat.cast_pos.mpr hd1)]; exact_mod_cast hd_le_sh
          have hc : c_A ≤ criticalA (supDist p q) / criticalA (s / 2) :=
            (le_mul_of_one_le_right hc_A.le (Real.one_le_rpow hrat1 (by linarith))).trans hlo
          have h2 := (le_div_iff₀ (h.critical.criticalA_pos (s / 2))).mp hc
          have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc_A.le)
          rwa [← mul_assoc, inv_mul_cancel₀ hc_A.ne', one_mul] at h3
        have hprod_m :
            boxMean β U_box (boundaryField β U_box (fun _ => 1)) p *
            boxMean β U_box (boundaryField β U_box (fun _ => 1)) q ≤
            C_loc ^ 2 * c_A⁻¹ * criticalA (supDist p q) := by
          calc _ ≤ (C_loc * √(criticalA (s / 2))) * (C_loc * √(criticalA (s / 2))) :=
                mul_le_mul (hm_ub_U p hp).2 (hm_ub_U q hq).2 (hm_ub_U q hq).1 (by positivity)
            _ = C_loc ^ 2 * criticalA (s / 2) := by
                rw [mul_mul_mul_comm, Real.mul_self_sqrt (h.critical.criticalA_pos _).le]; ring
            _ ≤ C_loc ^ 2 * (c_A⁻¹ * criticalA (supDist p q)) :=
                mul_le_mul_of_nonneg_left hAsh_le (sq_nonneg _)
            _ = C_loc ^ 2 * c_A⁻¹ * criticalA (supDist p q) := by ring
        calc F.pair vp vq
            ≤ boxExpect β U_box 0 (fun τ => spin (τ p) * spin (τ q)) +
              boxMean β U_box (boundaryField β U_box (fun _ => 1)) p *
              boxMean β U_box (boundaryField β U_box (fun _ => 1)) q := by linarith
          _ ≤ C_G * criticalA (supDist p q) + C_loc ^ 2 * c_A⁻¹ * criticalA (supDist p q) :=
              add_le_add ((hfree_le_plusPair p q hpU hqU).trans hpp_ub) hprod_m
          _ = (C_G + C_loc ^ 2 * c_A⁻¹) * criticalA (supDist p q) := by ring
          _ ≤ C_J1 * criticalA (supDist p q) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (h.critical.criticalA_pos _).le
    -- Two-sided bound for `F.pair vv vq` on `q ∈ S_u = closedCube u (138 * l) \ closedCube u (22 * l - 1)`
    let S_u := closedCube u (138 * l) \ closedCube u (22 * l - 1)
    have hv140 : v ∈ closedCube u (140 * l) :=
      (mem_closedCube_iff_supDist u v (140 * l)).mpr (by rw [supDist_symm_a4]; omega)
    have hvU : v ∈ U_box := AppA1Local261GProof.closedCube_mono u h140_le_U hv140
    have hq_bounds : ∀ (q : Site) (vq : V), q ∈ S_u → ι q = some vq →
        c_lo * criticalA l ≤ F.pair vv vq ∧ F.pair vv vq ≤ C_hi * criticalA l := by
      intro q vq hq hιq
      have hq138 : supDist q u ≤ 138 * l := (mem_closedCube_iff_supDist u q (138 * l)).mp (Finset.mem_sdiff.mp hq).1
      have hq22 : 22 * l ≤ supDist q u := by
        by_contra hlt; push Not at hlt
        exact (Finset.mem_sdiff.mp hq).2 ((mem_closedCube_iff_supDist u q (22 * l - 1)).mpr (by omega))
      have hq140 : q ∈ closedCube u (140 * l) :=
        (mem_closedCube_iff_supDist u q (140 * l)).mpr (by omega)
      have hqU : q ∈ U_box := AppA1Local261GProof.closedCube_mono u h140_le_U hq140
      have hvq_lo : 21 * l ≤ supDist v q := by
        have htri := supDist_triangle_a4 q v u
        rw [supDist_symm_a4 v u, supDist_symm_a4 q v] at htri; omega
      have hvq_hi : supDist v q ≤ 139 * l := by
        have htri := supDist_triangle_a4 v u q
        rw [supDist_symm_a4 v u, supDist_symm_a4 u q] at htri; omega
      have hvq1 : 1 ≤ supDist v q := by omega
      have hvq_ne : q - v ≠ 0 := by
        intro h0; have : v = q := (sub_eq_zero.mp h0).symm
        subst this; simp [supDist, supNorm] at hvq1
      -- Upper bound
      have hub : F.pair vv vq ≤ C_hi * criticalA l := by
        have h1 := hJ1_ub v q vv vq hv140 hq140 hιv hιq
        rw [max_eq_left hvq1] at h1
        have hAl : criticalA (supDist v q) ≤ c_A⁻¹ * criticalA l := by
          have hlo := (hA_ratio l (supDist v q) hl1 (by omega)).1
          have hrat1 : (1 : ℝ) ≤ (supDist v q : ℝ) / (l : ℝ) := by
            rw [one_le_div (Nat.cast_pos.mpr hl1)]; exact_mod_cast (by omega : l ≤ supDist v q)
          have hc : c_A ≤ criticalA l / criticalA (supDist v q) :=
            (le_mul_of_one_le_right hc_A.le (Real.one_le_rpow hrat1 (by linarith))).trans hlo
          have h2 := (le_div_iff₀ (h.critical.criticalA_pos _)).mp hc
          have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc_A.le)
          rwa [← mul_assoc, inv_mul_cancel₀ hc_A.ne', one_mul] at h3
        calc F.pair vv vq ≤ C_J1 * criticalA (supDist v q) := h1
          _ ≤ C_J1 * (c_A⁻¹ * criticalA l) := mul_le_mul_of_nonneg_left hAl hC_J1_pos.le
          _ = C_hi * criticalA l := by dsimp [C_hi]; ring
      -- Lower bound
      have hlb : c_lo * criticalA l ≤ F.pair vv vq := by
        obtain ⟨hF_lo, _, hF_diff, _⟩ :=
          j1_homogeneous_pair_sandwich F ι β u s hβ_nn (by omega) hHom_u
            U_box Finset.Subset.rfl v q hvU hqU vv vq hιv hιq
        have hpp_lo : c_G * criticalA (supDist v q) ≤ plusPair β v q := by
          have htr : plusPair β v q = plusPair β 0 (q - v) := by
            have := (htrans v q (-v)).1
            simpa [add_neg_cancel, sub_eq_add_neg, add_comm] using this.symm
          rw [htr]
          have hsn : supNorm (q - v) = supDist v q := by rw [supDist_symm_a4]; rfl
          have := (hGβ (q - v) hvq_ne).1
          rwa [hsn] at this
        have hprod_le :
            boxMean β U_box (boundaryField β U_box (fun _ => 1)) v *
            boxMean β U_box (boundaryField β U_box (fun _ => 1)) q ≤
            C_loc ^ 2 * criticalA (s / 2) := by
          calc _ ≤ (C_loc * √(criticalA (s / 2))) * (C_loc * √(criticalA (s / 2))) :=
                mul_le_mul (hm_ub_U v hv140).2 (hm_ub_U q hq140).2 (hm_ub_U q hq140).1 (by positivity)
            _ = C_loc ^ 2 * criticalA (s / 2) := by
                rw [mul_mul_mul_comm, Real.mul_self_sqrt (h.critical.criticalA_pos _).le]; ring
        have hdiff_small : C_loc ^ 2 * criticalA (s / 2) ≤ (c_G / 2) * criticalA (supDist v q) := by
          have hvq_le_sh : supDist v q ≤ s / 2 := by omega
          have hlo := (hA_ratio (supDist v q) (s / 2) hvq1 hvq_le_sh).1
          have hsh_pos : (0 : ℝ) < ((s / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hrat_ge : (K_sc : ℝ) / 420 ≤ ((s / 2 : ℕ) : ℝ) / (supDist v q : ℝ) := by
            rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr hvq1)]
            have h1 : (supDist v q : ℝ) ≤ 140 * (l : ℝ) := by exact_mod_cast (by omega : supDist v q ≤ 140 * l)
            have h2 : (K_sc : ℝ) * (l : ℝ) ≤ (s : ℝ) := by exact_mod_cast hKl_le_s
            have h3 : (s : ℝ) ≤ 3 * ((s / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : s ≤ 3 * (s / 2))
            nlinarith
          have hpow_ge : 2 * C_loc ^ 2 / (c_A * c_G) ≤ (((s / 2 : ℕ) : ℝ) / (supDist v q : ℝ)) ^ pMinus := by
            have hK420 : (2 * C_loc ^ 2 / (c_A * c_G)) ^ (pMinus⁻¹) ≤ (K_sc : ℝ) / 420 := by
              rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 420)]
              dsimp [thresh_K] at hK_gt; linarith
            have hbase : 0 ≤ 2 * C_loc ^ 2 / (c_A * c_G) := by positivity
            have hp := Real.rpow_le_rpow (Real.rpow_nonneg hbase _) (hK420.trans hrat_ge) (by linarith : 0 ≤ pMinus)
            rwa [← Real.rpow_mul hbase, inv_mul_cancel₀ (by linarith : pMinus ≠ 0), Real.rpow_one] at hp
          have hmul := (mul_le_mul_of_nonneg_left hpow_ge hc_A.le).trans hlo
          have hsimp : c_A * (2 * C_loc ^ 2 / (c_A * c_G)) = 2 * C_loc ^ 2 / c_G := by
            field_simp [hc_A.ne', hc_G.ne']
          rw [hsimp, le_div_iff₀ (h.critical.criticalA_pos (s / 2))] at hmul
          have hmul2 := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ c_G / 2)
          have hsimp2 : (2 * C_loc ^ 2 / c_G) * criticalA (s / 2) * (c_G / 2) =
              C_loc ^ 2 * criticalA (s / 2) := by field_simp [hc_G.ne']
          linarith
        have hAvq_ge : (C_A * (139 : ℝ) ^ pPlus)⁻¹ * criticalA l ≤ criticalA (supDist v q) := by
          have hhi := (hA_ratio l (supDist v q) hl1 (by omega)).2
          have hrat : (supDist v q : ℝ) / (l : ℝ) ≤ 139 := by
            rw [div_le_iff₀ (Nat.cast_pos.mpr hl1)]; exact_mod_cast hvq_hi
          have h1 : criticalA l / criticalA (supDist v q) ≤ C_A * (139 : ℝ) ^ pPlus :=
            hhi.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) hrat (by linarith)) hC_A.le)
          have h2 : criticalA l ≤ (C_A * (139 : ℝ) ^ pPlus) * criticalA (supDist v q) :=
            (div_le_iff₀ (h.critical.criticalA_pos _)).mp h1
          have hden : 0 < C_A * (139 : ℝ) ^ pPlus := by positivity
          have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hden.le)
          rwa [← mul_assoc, inv_mul_cancel₀ hden.ne', one_mul] at h3
        have hpb := hplusPair_le_plusBox v q hvU hqU
        calc c_lo * criticalA l
            = (c_G / 2) * ((C_A * (139 : ℝ) ^ pPlus)⁻¹ * criticalA l) := by dsimp [c_lo]; ring
          _ ≤ (c_G / 2) * criticalA (supDist v q) :=
              mul_le_mul_of_nonneg_left hAvq_ge (by positivity)
          _ ≤ plusPair β v q - C_loc ^ 2 * criticalA (s / 2) := by linarith
          _ ≤ plusBoxExpect β U_box (fun τ => spin (τ v) * spin (τ q)) -
                boxMean β U_box (boundaryField β U_box (fun _ => 1)) v *
                boxMean β U_box (boundaryField β U_box (fun _ => 1)) q := by linarith
          _ ≤ boxExpect β U_box 0 (fun τ => spin (τ v) * spin (τ q)) := by linarith
          _ ≤ F.pair vv vq := hF_lo
      exact ⟨hlb, hub⟩
    -- 2. Apply `HuangFoldAverage` and `HuangTwoVisit` on `S_u`
    have hfold_u := hFold_all F ι β u l vu a hβ_pos hl1 hHom_200l hιu ha_out_200l
    have hSu_sub_s : S_u ⊆ closedCube u s :=
      (Finset.sdiff_subset).trans (AppA1Local261GProof.closedCube_mono u (by omega))
    let emb : Site → V := fun q =>
      if hq : q ∈ closedCube u s then (ι q).get (hHom_u.emb_some q hq) else vu
    have hemb_some : ∀ q ∈ S_u, ι q = some (emb q) := fun q hq => by
      dsimp [emb]; rw [dif_pos (hSu_sub_s hq)]
      exact (Option.some_get (hHom_u.emb_some q (hSu_sub_s hq))).symm
    have hemb_inj : Set.InjOn emb (S_u : Set Site) := fun q₁ hq₁ q₂ hq₂ heq =>
      hHom_u.emb_inj q₁ (hSu_sub_s hq₁) q₂ (hSu_sub_s hq₂)
        ((hemb_some q₁ hq₁).trans ((congrArg some heq).trans (hemb_some q₂ hq₂).symm))
    let S_V : Finset V := S_u.image emb
    have hvis := hVisit F a vv S_V (fun _ => 1) (fun _ _ => zero_le_one)
    simp only [one_mul] at hvis
    rw [Finset.sum_image hemb_inj] at hvis
    have hrhs_img : (∑ q ∈ S_V, ∑ q' ∈ S_V, F.pair a q * F.pair q q' * F.pair q' vv) =
        ∑ q ∈ S_u, ∑ q' ∈ S_u, F.pair a (emb q) * F.pair (emb q) (emb q') * F.pair (emb q') vv := by
      rw [Finset.sum_image hemb_inj]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_image hemb_inj
    rw [hrhs_img] at hvis
    let T : ℝ := ∑ q ∈ S_u, F.pair a (emb q)
    have hT_nn : 0 ≤ T := Finset.sum_nonneg fun q _ => finiteGraph_pair_nonneg_a4 F a (emb q)
    have hfold_T : F.pair a vu ≤ C_fold * ((l : ℝ) ^ 3)⁻¹ * T := by
      have hrew : (∑ q ∈ S_u, match ι q with | some vq => F.pair a vq | none => 0) = T :=
        Finset.sum_congr rfl fun q hq => by rw [hemb_some q hq]
      rwa [hrew] at hfold_u
    by_cases hT0 : T = 0
    · rw [hT0, mul_zero] at hfold_T
      rw [finiteGraph_pair_symm_a4 F vu a, finiteGraph_pair_symm_a4 F vv a]
      exact hfold_T.trans (mul_nonneg (zero_le_one.trans hC_step1) (finiteGraph_pair_nonneg_a4 F a vv))
    · have hT_pos : 0 < T := lt_of_le_of_ne hT_nn (Ne.symm hT0)
      have hlhs_vis : c_lo * criticalA l * T ≤ ∑ q ∈ S_u, F.pair a (emb q) * F.pair (emb q) vv := by
        dsimp [T]; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun q hq => ?_
        have hlo := (hq_bounds q (emb q) hq (hemb_some q hq)).1
        rw [finiteGraph_pair_symm_a4 F (emb q) vv]
        calc c_lo * criticalA l * F.pair a (emb q)
            = F.pair a (emb q) * (c_lo * criticalA l) := by ring
          _ ≤ F.pair a (emb q) * F.pair vv (emb q) :=
              mul_le_mul_of_nonneg_left hlo (finiteGraph_pair_nonneg_a4 F a (emb q))
      have hrhs_vis : (∑ q ∈ S_u, ∑ q' ∈ S_u,
            F.pair a (emb q) * F.pair (emb q) (emb q') * F.pair (emb q') vv) ≤
          (C_hi * C_row * (l : ℝ) ^ 3 * criticalA l ^ 2) * T := by
        dsimp [T]; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun q hq => ?_
        have hAl_pos : 0 < criticalA l := h.critical.criticalA_pos l
        have hrow := shell_row_sum_le F ι u (by linarith) (by linarith) hc_A hC_A hC_J1_pos
          h.critical.criticalA_pos hA_ratio_1 hl1 hJ1_ub q hq (emb q) (hemb_some q hq)
        have hrow' : (∑ q' ∈ S_u, F.pair (emb q) (emb q')) ≤ C_row * (l : ℝ) ^ 3 * criticalA l := by
          have hrew : (∑ q' ∈ S_u, match ι q' with | some vq' => F.pair (emb q) vq' | none => 0) =
              ∑ q' ∈ S_u, F.pair (emb q) (emb q') :=
            Finset.sum_congr rfl fun q' hq' => by rw [hemb_some q' hq']
          change (∑ q' ∈ S_u, match ι q' with | some vq' => F.pair (emb q) vq' | none => 0) ≤
            C_row * (l : ℝ) ^ 3 * criticalA l at hrow
          rwa [hrew] at hrow
        calc (∑ q' ∈ S_u, F.pair a (emb q) * F.pair (emb q) (emb q') * F.pair (emb q') vv)
            ≤ ∑ q' ∈ S_u, F.pair a (emb q) * F.pair (emb q) (emb q') * (C_hi * criticalA l) := by
              refine Finset.sum_le_sum fun q' hq' => ?_
              rw [finiteGraph_pair_symm_a4 F (emb q') vv]
              exact mul_le_mul_of_nonneg_left (hq_bounds q' (emb q') hq' (hemb_some q' hq')).2
                (mul_nonneg (finiteGraph_pair_nonneg_a4 F a _) (finiteGraph_pair_nonneg_a4 F _ _))
          _ = F.pair a (emb q) * (C_hi * criticalA l) * ∑ q' ∈ S_u, F.pair (emb q) (emb q') := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q' _ => by ring
          _ ≤ F.pair a (emb q) * (C_hi * criticalA l) * (C_row * (l : ℝ) ^ 3 * criticalA l) :=
              mul_le_mul_of_nonneg_left hrow'
                (mul_nonneg (finiteGraph_pair_nonneg_a4 F a _) (mul_nonneg hC_hi_pos.le hAl_pos.le))
          _ = (C_hi * C_row * (l : ℝ) ^ 3 * criticalA l ^ 2) * F.pair a (emb q) := by ring
      have hAl_pos : 0 < criticalA l := h.critical.criticalA_pos l
      have hsq_le : (c_lo * criticalA l * T) ^ 2 ≤
          2 * F.pair a vv * ((C_hi * C_row * (l : ℝ) ^ 3 * criticalA l ^ 2) * T) :=
        (pow_le_pow_left₀ (by positivity) hlhs_vis 2).trans
          (hvis.trans (mul_le_mul_of_nonneg_left hrhs_vis
            (mul_nonneg zero_le_two (finiteGraph_pair_nonneg_a4 F a vv))))
      have hcancel_pos : 0 < criticalA l ^ 2 * T := mul_pos (sq_pos_of_pos hAl_pos) hT_pos
      have hT_le : c_lo ^ 2 * T ≤ 2 * C_hi * C_row * (l : ℝ) ^ 3 * F.pair a vv := by
        have hrew1 : (c_lo * criticalA l * T) ^ 2 = (c_lo ^ 2 * T) * (criticalA l ^ 2 * T) := by ring
        have hrew2 : 2 * F.pair a vv * ((C_hi * C_row * (l : ℝ) ^ 3 * criticalA l ^ 2) * T) =
            (2 * C_hi * C_row * (l : ℝ) ^ 3 * F.pair a vv) * (criticalA l ^ 2 * T) := by ring
        rw [hrew1, hrew2] at hsq_le
        exact le_of_mul_le_mul_right hsq_le hcancel_pos
      have hT_div : T ≤ (2 * C_hi * C_row / c_lo ^ 2) * (l : ℝ) ^ 3 * F.pair a vv := by
        have hcl2 : 0 < c_lo ^ 2 := sq_pos_of_pos hc_lo_pos
        have h1 := mul_le_mul_of_nonneg_left hT_le (inv_nonneg.mpr hcl2.le)
        rw [← mul_assoc, inv_mul_cancel₀ hcl2.ne', one_mul] at h1
        have hrew : (c_lo ^ 2)⁻¹ * (2 * C_hi * C_row * (l : ℝ) ^ 3 * F.pair a vv) =
            (2 * C_hi * C_row / c_lo ^ 2) * (l : ℝ) ^ 3 * F.pair a vv := by ring
        linarith
      have hl3_pos : (0 : ℝ) < (l : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr hl1) 3
      rw [finiteGraph_pair_symm_a4 F vu a, finiteGraph_pair_symm_a4 F vv a]
      calc F.pair a vu
          ≤ C_fold * ((l : ℝ) ^ 3)⁻¹ * T := hfold_T
        _ ≤ C_fold * ((l : ℝ) ^ 3)⁻¹ *
              ((2 * C_hi * C_row / c_lo ^ 2) * (l : ℝ) ^ 3 * F.pair a vv) :=
            mul_le_mul_of_nonneg_left hT_div (by positivity)
        _ = (C_fold * (2 * C_hi * C_row / c_lo ^ 2)) * F.pair a vv := by
            field_simp [hl3_pos.ne']
        _ ≤ C_step * F.pair a vv :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (finiteGraph_pair_nonneg_a4 F a vv)
  -- 3. Chain `4 * K_sc` steps from `x` to `y` inside `closedCube w s`
  have hchain : ∀ (n : ℕ) (p : Site) (vp : V),
      p ∈ closedCube w s → ι p = some vp →
      ∀ (vq : V), ι ((bigStepToward l y)^[n] p) = some vq →
      F.pair vp a ≤ C_step ^ n * F.pair vq a := by
    intro n
    induction n with
    | zero =>
        intro p vp _ hιp vq hιq
        have heq : vp = vq := Option.some.inj (hιp.symm.trans hιq)
        subst heq; simp
    | succ n ih =>
        intro p vp hp hιp vq hιq
        let p' := bigStepToward l y p
        have hp' : p' ∈ closedCube w s := bigStepToward_mem hp hy
        have hp'_2s : p' ∈ closedCube w (2 * s) :=
          AppA1Local261GProof.closedCube_mono w (by omega) hp'
        let vp' : V := (ι p').get (hHom.emb_some p' hp'_2s)
        have hιp' : ι p' = some vp' := (Option.some_get (hHom.emb_some p' hp'_2s)).symm
        have hstep1 : F.pair vp a ≤ C_step * F.pair vp' a :=
          hone_step p p' vp vp' hp hp' (bigStepToward_supDist y p) hιp hιp'
        rw [Function.iterate_succ_apply] at hιq
        have hstep2 : F.pair vp' a ≤ C_step ^ n * F.pair vq a := ih p' vp' hp' hιp' vq hιq
        calc F.pair vp a
            ≤ C_step * F.pair vp' a := hstep1
          _ ≤ C_step * (C_step ^ n * F.pair vq a) :=
              mul_le_mul_of_nonneg_left hstep2 (zero_le_one.trans hC_step1)
          _ = C_step ^ (n + 1) * F.pair vq a := by rw [pow_succ]; ring
  have hreach : (bigStepToward l y)^[4 * K_sc] x = y :=
    bigStepToward_reaches hx hy (by nlinarith)
  have hι_end : ι ((bigStepToward l y)^[4 * K_sc] x) = some vy := by rw [hreach]; exact hιy
  have hfinal := hchain (4 * K_sc) x vx hx hιx vy hι_end
  exact hfinal.trans (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right 1 _)) (finiteGraph_pair_nonneg_a4 F vy a))

end IsingOrderedGap.AppAFull
