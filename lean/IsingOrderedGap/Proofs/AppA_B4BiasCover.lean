-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import IsingOrderedGap.Proofs.AppA_B4TubeCover
public import IsingOrderedGap.Proofs.AppA_B4Bias

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppBB10

variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]

noncomputable def pinBias (F : FiniteGraph V) (X Y : Finset V) : ℝ :=
  (twoPinWeight F X Y true - twoPinWeight F X Y false) /
    (twoPinWeight F X Y true + twoPinWeight F X Y false)

/-- Pairwise control suffices when the two neighborhoods have small
covers. The same covers work after arbitrary vertex deletions. -/
theorem intact_of_bias (F : FiniteGraph V) (X Y : Finset V)
    {ι κ : Type} (I : Finset ι) (J : Finset κ) (A : ι → Finset V) (B : κ → Finset V)
    (hx : X ⊆ I.biUnion A) (hy : Y ⊆ J.biUnion B) (δ : ℝ)
    (hd : ∀ i ∈ I, ∀ j ∈ J, Disjoint (A i) (B j))
    (hb : (I.card : ℝ) * ((J.card : ℝ) * δ ^ 2) ≤ 1 / 2)
    (ht : ∀ S : Finset V, ∀ i ∈ I, ∀ j ∈ J,
      |pinBias (F.deleteVertices (Finset.univ \ S)) (A i) (B j)| ≤ δ) :
    ∀ S : Finset V, 1 / 2 ≤ intact (activeW F) S (X ∩ S) Y := by
  have hXY : Disjoint X Y := by
    refine Finset.disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨i,hi,hx'⟩ := Finset.mem_biUnion.mp (hx hz)
    obtain ⟨j,hj,hy'⟩ := Finset.mem_biUnion.mp (hy hz')
    exact Finset.disjoint_left.mp (hd i hi j hj) hx' hy'
  apply intact_of_covers F X Y hXY I J A B hx hy _ hb
  intro S i hi j hj
  have hh := pow_le_pow_left₀ (abs_nonneg _) (ht S i hi j hj) 2
  rw [sq_abs] at hh
  exact (twoVacuum_connect_le_sq_bias _ _ _ (hd i hi j hj)).trans hh

/-- The linear covering costs of the two polygonal neighborhoods are
absorbed by the squared bias exponent, uniformly in the base scale.
Here t is the reciprocal relative width. -/
theorem exists_width {p K C : ℝ} (hp : 1 < p) (hK : 0 < K) (hC : 0 < C) :
    ∃ t₀ : ℝ, 1 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t → ∀ i j : ℕ,
      (i : ℝ) ≤ K * t → (j : ℝ) ≤ K * t →
      (i : ℝ) * ((j : ℝ) * (C * t ^ (-p)) ^ 2) ≤ 1 / 2 := by
  have he : 0 < 2 * p - 2 := by linarith
  have ht := tendsto_rpow_atTop he
  obtain ⟨t₀,ht₀⟩ := Filter.eventually_atTop.1 (ht.eventually (Filter.eventually_ge_atTop
    (2 * (K * C) ^ 2)))
  refine ⟨max 1 t₀, le_max_left _ _, ?_⟩
  intro t ht i j hi hj
  have hpos : 0 < t := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
  have hunit := ht₀ t ((le_max_right _ _).trans ht)
  calc
    _ ≤ K * t * (K * t * (C * t ^ (-p)) ^ 2) :=
        mul_le_mul hi (mul_le_mul_of_nonneg_right hj (sq_nonneg _)) (by positivity) (by positivity)
    _ = (K * C) ^ 2 / t ^ (2 * p - 2) := by
      rw [Real.rpow_neg hpos.le, Real.rpow_sub hpos, Real.rpow_two,
        mul_comm 2 p, Real.rpow_mul hpos.le, Real.rpow_two]
      have hne := (Real.rpow_pos_of_pos hpos p).ne'
      field_simp
    _ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hunit]

end IsingOrderedGap.AppAB4
