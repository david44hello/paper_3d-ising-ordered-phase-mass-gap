-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_B4CompareLoss
public import IsingOrderedGap.Proofs.AppA_B4Neighbor
public import IsingOrderedGap.Proofs.AppA_B4Proj
import all IsingOrderedGap.Proofs.AppA_JoiningTools

/-! # Appendix A.1, B4. Density regularity on a progression of bands

For each consecutive pair of bands we count both losses and the change
in the logarithm of the row. A small sum controls the density on the
second band for an inside mark and on the first band for an outside mark
(Therm, Lemma 7.10, and Hot, Proposition 7.3).
-/

@[expose] public section

open Filter Topology
open scoped Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppAFull

/-- Charge a bad index to the step ending or starting there. One endpoint
is left over, independently of which direction is used. -/
private lemma count_bad_steps {n : ℕ} (hn : 1 ≤ n) (bad : ℕ → Prop) [DecidablePred bad]
    (w : ℕ → ℝ)
    {L : ℝ} (hL : 0 < L) (hw : ∀ j, j + 1 < n → 0 ≤ w j)
    (hs : ∑ j ∈ Finset.range (n - 1), w j ≤ L / 128 * n)
    (hgood : (∀ j, j + 1 < n → w j ≤ L → ¬ bad (j + 1)) ∨
      (∀ j, j + 1 < n → w j ≤ L → ¬ bad j)) :
    (((Finset.range n).filter bad).card : ℝ) ≤ (n : ℝ) / 128 + 1 := by
  let charge (j : ℕ) := if bad j then L else 0
  have hend (j : ℕ) : charge j ≤ L := by
    unfold charge
    split
    · exact le_rfl
    · exact hL.le
  have hstep (j k : ℕ) (hj : j + 1 < n) (h : w j ≤ L → ¬ bad k) :
      charge k ≤ w j := by
    unfold charge
    split
    · rename_i hb
      exact (lt_of_not_ge (fun hle => h hle hb)).le
    · exact hw j hj
  have hnext (j : ℕ) (hj : j ∈ Finset.range (n - 1)) : j + 1 < n := by
    have := Finset.mem_range.mp hj
    omega
  refine le_of_mul_le_mul_right ?_ hL
  calc
    _ = ∑ j ∈ Finset.range (n - 1 + 1), charge j := by
      rw [Nat.sub_add_cancel hn]
      simp only [charge, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (∑ j ∈ Finset.range (n - 1), w j) + L := by
      rcases hgood with hright | hleft
      · rw [Finset.sum_range_succ']
        exact add_le_add (Finset.sum_le_sum fun j hj =>
          hstep j (j + 1) (hnext j hj) (hright j (hnext j hj))) (hend 0)
      · rw [Finset.sum_range_succ]
        exact add_le_add (Finset.sum_le_sum fun j hj =>
          hstep j j (hnext j hj) (hleft j (hnext j hj))) (hend (n - 1))
    _ ≤ L / 128 * n + L := add_le_add hs le_rfl
    _ = _ := by ring

/-- Transfer a pointwise estimate from row value x to row value y.
The cost also controls the loss l at the target band. -/
private lemma density_of_step {V : Type} {μ g : V → ℝ} {x y k l D p L : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hD : 0 < D) (hp : 0 < p)
    (hstep : ∀ v, μ v ≠ 0 → g v ≤ D * k ^ p * x)
    (hw : k + l + |Real.log y - Real.log x| ≤ L) :
    ¬ (L < l ∨ ∃ v, μ v ≠ 0 ∧ max 1 (D * L ^ p * Real.exp L) * y < g v) := by
  have hkl : k + l ≤ L := (le_add_of_nonneg_right (abs_nonneg _)).trans hw
  have hkL : k ≤ L := (le_add_of_nonneg_right (zero_le_one.trans hl)).trans hkl
  have hlL : l ≤ L := (le_add_of_nonneg_left (zero_le_one.trans hk)).trans hkl
  have hxy : x ≤ Real.exp L * y := by
    apply (div_le_iff₀ hy).mp
    apply (Real.log_le_iff_le_exp (div_pos hx hy)).mp
    rw [Real.log_div hx.ne' hy.ne']
    exact (le_abs_self _).trans (by
      rw [abs_sub_comm]
      exact (le_add_of_nonneg_left (add_nonneg (zero_le_one.trans hk)
        (zero_le_one.trans hl))).trans hw)
  rintro (hbad | ⟨v, hv, hbad⟩)
  · exact hlL.not_gt hbad
  apply hbad.not_ge
  have hk0 := zero_le_one.trans hk
  calc
    g v ≤ D * k ^ p * x := hstep v hv
    _ ≤ D * L ^ p * (Real.exp L * y) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hk0 hkL hp.le) hD.le)
        hxy hx.le (mul_nonneg hD.le (Real.rpow_nonneg (hk0.trans hkL) _))
    _ = D * L ^ p * Real.exp L * y := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hy.le

/-- The two neighboring loss sums are each bounded by the full sum. -/
private lemma step_cost_sum {n : ℕ} {K f : ℕ → ℝ} {A T : ℝ} (hn : 1 ≤ n)
    (hK : ∀ j < n, 1 ≤ K j) (hs : ∑ j ∈ Finset.range n, K j ≤ A * n)
    (ht : ∑ j ∈ Finset.range (n - 1), |Real.log (f (j + 1)) - Real.log (f j)| ≤ T * n) :
    ∑ j ∈ Finset.range (n - 1),
      (K j + K (j + 1) + |Real.log (f (j + 1)) - Real.log (f j)|) ≤
        (A + A + T) * n := by
  have hs' : ∑ j ∈ Finset.range (n - 1 + 1), K j ≤ A * n := by
    rwa [Nat.sub_add_cancel hn]
  have hleft : ∑ j ∈ Finset.range (n - 1), K j ≤ A * n := by
    rw [Finset.sum_range_succ] at hs'
    exact (le_add_of_nonneg_right (zero_le_one.trans (hK (n - 1) (by omega)))).trans hs'
  have hright : ∑ j ∈ Finset.range (n - 1), K (j + 1) ≤ A * n := by
    rw [Finset.sum_range_succ'] at hs'
    exact (le_add_of_nonneg_right (zero_le_one.trans (hK 0 hn))).trans hs'
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, add_mul, add_mul]
  exact add_le_add (add_le_add hleft hright) ht

/-- A finite density estimate for either direction of the neighbor bounds.
The exceptional count includes the single endpoint missing a neighbor. -/
theorem finite_density_regularity (A B C D p : ℝ) (hA : 1 ≤ A)
    (hD : 0 < D) (hp : 0 < p) :
    ∃ K₀ R₀ : ℝ, 1 ≤ K₀ ∧ 1 ≤ R₀ ∧
      ∀ {V : Type} [Fintype V] (n : ℕ) (f K : ℕ → ℝ) (μ : ℕ → V → ℝ)
        (g : V → ℝ) (U H : ℝ),
        1 ≤ n → 0 < U → 2 ≤ H → Real.log H ≤ B * n →
        (∑ j ∈ Finset.range n, K j) ≤ A * n →
        (∀ j < n, 1 ≤ K j) → (∀ j < n, 0 < f j) →
        (∀ j < n, |Real.log (f j / U)| ≤ C * (1 + Real.log H + Real.log (K j))) →
        ((∀ j, j + 1 < n →
           (∀ v, μ (j + 1) v ≠ 0 → g v ≤ D * K j ^ p * f j) ∧
           f (j + 1) ≤ D * K j ^ p * f j) ∨
         (∀ j, j + 1 < n →
           (∀ v, μ j v ≠ 0 → g v ≤ D * K (j + 1) ^ p * f (j + 1)) ∧
           f j ≤ D * K (j + 1) ^ p * f (j + 1))) →
        (((Finset.range n).filter fun j =>
          K₀ < K j ∨ ∃ v, μ j v ≠ 0 ∧ R₀ * f j < g v).card : ℝ) ≤ (n : ℝ) / 128 + 1 := by
  obtain ⟨T, hT, hvar⟩ := finite_log_variation_le A B C D p
  let L := 128 * (A + A + T)
  have hL : 1 ≤ L := by unfold L; linarith only [hA, hT]
  refine ⟨L, max 1 (D * L ^ p * Real.exp L), hL, le_max_left _ _, ?_⟩
  intro V _ n f K μ g U H hn hU hH hlogH hsum hK hf hlog hstep
  have ht := hvar n f K U H hn hU hH hlogH hsum hK hf hlog
    (hstep.imp (fun h j hj => (h j hj).2) (fun h j hj => (h j hj).2))
  let w (j : ℕ) := K j + K (j + 1) + |Real.log (f (j + 1)) - Real.log (f j)|
  refine count_bad_steps hn _ w (zero_lt_one.trans_le hL) ?_ ?_ ?_
  · intro j hj
    exact add_nonneg (add_nonneg (zero_le_one.trans (hK j (by omega)))
      (zero_le_one.trans (hK (j + 1) hj))) (abs_nonneg _)
  · exact (step_cost_sum hn hK hsum ht).trans_eq (by unfold L; ring)
  · rcases hstep with hright | hleft
    · left
      intro j hj hw
      have hj' : j < n := by omega
      exact density_of_step (hf j hj') (hf (j + 1) hj) (hK j hj') (hK (j + 1) hj)
        hD hp (hright j hj).1 hw
    · right
      intro j hj hw
      have hj' : j < n := by omega
      unfold w at hw
      rw [add_comm (K j), abs_sub_comm] at hw
      exact density_of_step (hf (j + 1) hj) (hf j hj') (hK (j + 1) hj) (hK j hj')
        hD hp (hleft j hj).1 hw

/-- Density regularity for a fixed mark on either side of all the bands.
Both orientations and every smaller positive loss exponent use the same
thresholds. The length bound absorbs the one uncovered endpoint. -/
theorem density_regularity {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hPosPred : HuangPositivePrediction) (hVisit : HuangVisitMoments) :
    ∃ cstar ν : ℝ, 0 < cstar ∧ 0 < ν ∧ ν ≤ 5 * protectedBandExponent Δ ∧
      ∀ A B C : ℝ, 1 ≤ A → 1 ≤ B → 1 ≤ C →
        ∃ K₀ R₀ : ℝ, 1 ≤ K₀ ∧ 1 ≤ R₀ ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            ∀ {V : Type} [Fintype V] [DecidableEq V] (F J : FiniteGraph V)
              (ι : Site → Option V) (z : Site) (r n : ℕ) (m : ℕ → ℕ) (i : V) (ν' U H : ℝ),
              0 < ν' → ν' ≤ ν →
              ((20 * r : ℕ) : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ) →
              IsHomogeneousInCube F ι β z (20 * r) → J.IsSubgraph F →
              128 ≤ n → (∀ j < n, 1 ≤ m j ∧ m j ≤ r) →
              (∀ j, j + 1 < n → m (j + 1) = 2 ^ 18 * m j) →
              ((∀ j < n, ∃ x ∈ closedCube z (m j), ι x = some i) ∨
               (∀ j < n, ∀ x ∈ closedCube z (8 * m j - 1), ι x ≠ some i)) →
              let μ := fun j => embeddedUniform ι (bandSet z (m j))
              let f := fun j => Row J i (μ j)
              let K := fun j => bandLoss F J ι z (m j) ν'
              2 ≤ H → 0 < U → Real.log H ≤ B * n →
              (∑ j ∈ Finset.range n, K j) ≤ A * n → (∀ j < n, 0 < f j) →
              (∀ j < n, |Real.log (f j / U)| ≤ C * (1 + Real.log H + Real.log (K j))) →
              (((Finset.range n).filter fun j =>
                K₀ < K j ∨ ∃ v, μ j v ≠ 0 ∧ R₀ * f j < J.pair i v).card : ℝ) ≤
                  (n : ℝ) / 64 := by
  obtain ⟨cstar, p, D, ν₁, hc, hp, hD, hν₁, hnb⟩ := neighbor_bounds h hPosPred hVisit
  refine ⟨cstar, min ν₁ (5 * protectedBandExponent Δ), hc,
    lt_min hν₁ (mul_pos (by norm_num) (protectedBandExponent_pos h)), min_le_right _ _, ?_⟩
  intro A B C hA _ _
  obtain ⟨K₀, R₀, hK₀, hR₀, hfinite⟩ := finite_density_regularity A B C D p hA hD hp
  refine ⟨K₀, R₀, hK₀, hR₀, ?_⟩
  filter_upwards [hnb] with β hβ
  intro V _ _ F J ι z r n m i ν' U H _ hν' hscale hhom hJF hn hm hprog hside
    μ f K hH hU hlogH hsum hf hlog
  have hApos := h.critical.criticalA_pos
  have hK (j : ℕ) (_hj : j < n) : 1 ≤ K j :=
    bandLoss_ge_one F J hJF ι z (m j) ν' (hApos _)
  have hbound (j : ℕ) (hj : j + 1 < n) :
      NeighborBounds F J ι z (m j) (m (j + 1)) p D ν₁ := by
    obtain ⟨hm₁, hmr⟩ := hm (j + 1) hj
    have hsize : 20 * m (j + 1) ≤ 20 * r := Nat.mul_le_mul_left _ hmr
    exact hβ F J ι z (m j) (m (j + 1)) (hm j (by omega)).1 (hprog j hj)
      ((Nat.cast_le.mpr hsize).trans hscale)
      (isHomogeneousInCube_mono (by omega) (AppA1Local261GProof.closedCube_mono z hsize) hhom)
      hJF
  -- Transfer both the pointwise and the averaged inequalities to ν'.
  have hcost (j : ℕ) (hj : j < n) :
      D * bandLoss F J ι z (m j) ν₁ ^ p * f j ≤ D * K j ^ p * f j := by
    have hk := bandLoss_ge_one F J hJF ι z (m j) ν₁ (hApos _)
    have hle : bandLoss F J ι z (m j) ν₁ ≤ K j :=
      bandLoss_antitone hJF (hApos _) ι z (hm j hj).1 (hν'.trans (min_le_left _ _))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (zero_le_one.trans hk) hle hp.le) hD.le) (hf j hj).le
  refine (hfinite n f K μ (J.pair i) U H (by omega) hU hH hlogH hsum hK hf hlog ?_).trans ?_
  · rcases hside with hin | hout
    · left
      intro j hj
      have hj' : j < n := by omega
      obtain ⟨hpt, hav⟩ := (hbound j hj).1 i (hin j hj')
      exact ⟨fun v hv => (hpt v hv).trans (hcost j hj'), hav.trans (hcost j hj')⟩
    · right
      intro j hj
      obtain ⟨hpt, hav⟩ := (hbound j hj).2 i (hout (j + 1) hj)
      exact ⟨fun v hv => (hpt v hv).trans (hcost (j + 1) hj), hav.trans (hcost (j + 1) hj)⟩
  · have hn' : (128 : ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hn']

end IsingOrderedGap.AppAB4
