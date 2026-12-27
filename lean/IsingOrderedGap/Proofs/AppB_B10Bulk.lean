-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Defs.Inputs

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppBB10

/-- Ordered, Definition 2.4, at a specified center. At positive N the error
bound is exactly N to the power -100. The maximum only treats the unused N = 0. -/
def AdmissibleAt (β : ℝ) (N M : ℕ) (y : Site) : Prop :=
  closedCube y (2 * N) ⊆ cube M ∧
    ∀ u ∈ closedCube y (N / 3), ∀ v ∈ closedCube y (N / 3),
      |plusPair β u v - boxExpect β (cube M) 0 (fun σ => spin (σ u) * spin (σ v))| ≤
        ((max 1 N : ℕ) : ℝ)⁻¹ ^ 100

/-- A single box works at every center in a prescribed finite set. The
choice can depend on that set and on β, after the scale has been fixed. -/
theorem eventually_admissible (β : ℝ) (N : ℕ) (T : Finset Site)
    (hpair : ∀ p : Site × Site, Tendsto (fun M : ℕ =>
      boxExpect β (cube M) 0 (fun σ => spin (σ p.1) * spin (σ p.2)))
        atTop (𝓝 (plusPair β p.1 p.2))) :
    ∀ᶠ M : ℕ in atTop, ∀ y ∈ T, AdmissibleAt β N M y := by
  rw [Filter.eventually_all_finset]
  intro y _
  have hbox : ∀ᶠ M : ℕ in atTop, closedCube y (2 * N) ⊆ cube M := by
    change ∀ᶠ M : ℕ in atTop, ∀ ⦃z⦄, z ∈ closedCube y (2 * N) → z ∈ cube M
    have h : ∀ z ∈ closedCube y (2 * N), ∀ᶠ M : ℕ in atTop, z ∈ cube M := by
      intro z _
      filter_upwards [eventually_ge_atTop (supNorm z)] with M hM
      unfold cube
      rw [Fintype.mem_piFinset]
      intro i
      have hi : (z i).natAbs ≤ M :=
        (Finset.le_sup (f := fun j : Fin 3 => (z j).natAbs) (Finset.mem_univ i)).trans hM
      rw [Finset.mem_Icc]
      omega
    rw [← Filter.eventually_all_finset] at h
    exact h
  let U := closedCube y (N / 3)
  let ε : ℝ := ((max 1 N : ℕ) : ℝ)⁻¹ ^ 100
  have hε : 0 < ε := by unfold ε; positivity
  have h : ∀ p ∈ U ×ˢ U, ∀ᶠ M : ℕ in atTop,
      |plusPair β p.1 p.2 -
        boxExpect β (cube M) 0 (fun σ => spin (σ p.1) * spin (σ p.2))| ≤ ε := by
    intro p _
    filter_upwards [Metric.tendsto_nhds.mp (hpair p) ε hε] with M hM
    rw [Real.dist_eq, abs_sub_comm] at hM
    exact hM.le
  rw [← Filter.eventually_all_finset] at h
  filter_upwards [hbox, h] with M hb hM
  exact ⟨hb, fun u hu v hv => hM (u,v) (Finset.mem_product.mpr ⟨hu,hv⟩)⟩

end IsingOrderedGap.AppBB10
