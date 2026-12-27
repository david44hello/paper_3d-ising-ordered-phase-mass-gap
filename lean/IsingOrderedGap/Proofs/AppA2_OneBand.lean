-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.AppA_Full

/-! # The one-band estimate in the boundary cut (Proposition A.14)

The cutoff grows with H. Use the uniform form of Lemma A.5 to fix the temperature
before specializing the tail parameter. The marks may lie anywhere in the graph.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace IsingOrderedGap.AppAFull

theorem one_band_loss_tail {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hPrior : AppAPriorPaperCitations Δ E δ)
    {ν₀ : ℝ} (hν₀ : 0 < ν₀) :
    ∃ cstar C_tail K : ℝ, 0 < cstar ∧ 1 ≤ C_tail ∧ 1 ≤ K ∧
      ∀ᶠ β : ℝ in 𝓝[>] criticalCoupling,
        ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V)
          (rc : RandomCurrentModel F) (ι : Site → Option V)
          (z : Site) (s : ℕ) (H : ℝ), 1 ≤ s →
          ((9600 * s : ℕ) : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ) →
          IsHomogeneousInCube F ι β z (9600 * s) →
          0 < H → 1 ≤ Real.log H →
          ∀ π ν : V → ℝ, (∀ v, 0 ≤ π v ∧ 0 ≤ ν v) →
            (∑ D : Finset V,
              if K * Real.log H < bandLoss F (F.deleteVertices D) ι z s ν₀
              then compWeightMeasure rc π ν D else 0) ≤
              C_tail * H ^ (-(200 : ℝ)) * √(F.pairMeasure π π * F.pairMeasure ν ν) := by
  obtain ⟨cstar, C_tail, v, C, hc, hCt, hv, hC, hev⟩ := lem_A_5_uniform_in_loss h hPrior hν₀
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  let K := 1 + (C + 200) / v
  refine ⟨cstar, C_tail, K, hc, hCt, le_add_of_nonneg_right (by positivity), ?_⟩
  filter_upwards [hev] with β hβ
  intro V _ _ F rc ι z s H hs hsize hhom hH hlog π ν hπν
  have hscale : 60 * (160 * s) = 9600 * s := by ring
  have hband := (hβ (200 * Real.log H) (by linarith only [hlog])
    F rc ι z 60 (160 * s) {s} (by norm_num) (by omega)
    (by rwa [hscale]) (by rwa [hscale])
    (by intro m hm; rw [Finset.mem_singleton.mp hm]; exact ⟨hs, by omega⟩)
    (by intro i hi j hj hij; rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj] at hij
        exact False.elim ((lt_irrefl s) hij))).2 π ν hπν
  simp only [Finset.card_singleton, Nat.cast_one, mul_one, Finset.sum_singleton] at hband
  have hexp : H ^ (-(200 : ℝ)) = Real.exp (-(200 * Real.log H)) := by
    rw [Real.rpow_def_of_pos hH]
    congr 1
    ring
  rw [hexp]
  have hcut : 1 + (C + 200 * Real.log H) / v ≤ K * Real.log H := by
    dsimp [K]
    rw [add_mul, one_mul, div_mul_eq_mul_div]
    refine add_le_add hlog (div_le_div_of_nonneg_right ?_ hv.le)
    rw [add_mul]
    exact add_le_add_left (le_mul_of_one_le_right hC₀ hlog) _
  refine le_trans (Finset.sum_le_sum fun D _ => ?_) hband
  have hnn : 0 ≤ compWeightMeasure rc π ν D :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hπν i).1 (hπν j).2) (rc.compWeight_nonneg i j D)
  split_ifs with hbad hsmall
  · exact le_rfl
  · exact (hsmall (hcut.trans_lt hbad)).elim
  · exact hnn
  · exact le_rfl

end IsingOrderedGap.AppAFull
