-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_CapacityChain
public import IsingOrderedGap.Proofs.AppB_B10Range
public import IsingOrderedGap.Proofs.AppA_A6GhostBounds
public import IsingOrderedGap.Proofs.AppA2_ChiTools

/-!
# Appendix B.2 — Separation of the three bands at each scale

The two auxiliary bands and the central band are indexed together, so each
test can be separated from the union of all the other tests in one step.
-/

@[expose] public section

open scoped Classical
open Filter Topology MeasureTheory

namespace IsingOrderedGap.AppBB10
namespace Stack

open AppA2OrderPropA14 (mem_closedCube_iff_supDist supDist_symm supDist_triangle)

variable {M k K N r R : ℕ} {η : ℝ}

/-- The inner, central and outer radii, in that order. -/
noncomputable def auxRadius (s : Stack M k K) (i : Band k K × Fin 3) : ℕ :=
  let v := s.radius i.1
  if i.2.val = 0 then v / 64 else if i.2.val = 1 then v else 64 * v

noncomputable def auxBand (s : Stack M k K) (i : Band k K × Fin 3) : Finset Site :=
  bandSet (s.y i.1.1) (s.auxRadius i)

variable (s : Stack M k K)

@[simp] lemma auxRadius_zero (j : Band k K) : s.auxRadius (j, 0) = s.radius j / 64 := rfl
@[simp] lemma auxRadius_one (j : Band k K) : s.auxRadius (j, 1) = s.radius j := rfl
@[simp] lemma auxRadius_two (j : Band k K) : s.auxRadius (j, 2) = 64 * s.radius j := rfl
@[simp] lemma auxBand_one (j : Band k K) : s.auxBand (j, 1) = s.band j := rfl

lemma auxRadius_bounds (i : Band k K × Fin 3) :
    s.radius i.1 / 64 ≤ s.auxRadius i ∧ s.auxRadius i ≤ 64 * s.radius i.1 := by
  simp only [auxRadius]
  split_ifs <;> omega

/-- Even the outer radius at one level and the inner radius at the next
are separated by a factor of 64, since the central step is 64 cubed. -/
private lemma auxRadius_step {i j : Band k K × Fin 3} (hlt : i.1.2.val < j.1.2.val) :
    64 * s.auxRadius i ≤ s.auxRadius j := by
  have hstep : 64 * (64 * (64 * s.radius i.1)) ≤ s.radius j.1 := by
    have he : 18 + 18 * (i.1.2.val + 2) ≤ 18 * (j.1.2.val + 2) := by omega
    unfold radius
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, show (64 * 64 * 64 : ℕ) = 2 ^ 18 by decide,
      ← pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) he)
  have hi := (s.auxRadius_bounds i).2
  have hj := (s.auxRadius_bounds j).1
  omega

lemma auxRadius_ratio {i j : Band k K × Fin 3} (hij : i ≠ j) (hc : i.1.1 = j.1.1) :
    64 * s.auxRadius i ≤ s.auxRadius j ∨ 64 * s.auxRadius j ≤ s.auxRadius i := by
  rcases lt_trichotomy i.1.2.val j.1.2.val with hlt | he | hgt
  · exact Or.inl (s.auxRadius_step hlt)
  · have hb : i.1 = j.1 := Prod.ext hc (Fin.ext he)
    have ht : i.2.val ≠ j.2.val := fun h => hij (Prod.ext hb (Fin.ext h))
    simp only [auxRadius, hb]
    split_ifs <;> omega
  · exact Or.inr (s.auxRadius_step hgt)

variable {s} {i j : Band k K × Fin 3} {x y : Site}

lemma Window.auxRadius_pos (w : s.Window N r R η) (i : Band k K × Fin 3) :
    1 ≤ s.auxRadius i := by
  have hmin := s.radius_min i.1
  have hρ := w.mark_pos
  refine le_trans ?_ (s.auxRadius_bounds i).1
  norm_num at hmin
  omega

private lemma Window.mul_auxRadius_le (w : s.Window N r R η) {a : ℕ}
    (ha : 64 * a ≤ 4 * (R + 500)) (i : Band k K × Fin 3) :
    a * s.auxRadius i ≤ r := by
  calc
    _ ≤ a * (64 * s.radius i.1) := Nat.mul_le_mul_left _ (s.auxRadius_bounds i).2
    _ = 64 * a * s.radius i.1 := by rw [← mul_assoc, mul_comm a 64]
    _ ≤ 4 * (R + 500) * s.radius i.1 := Nat.mul_le_mul_right _ ha
    _ ≤ r := by rw [mul_assoc]; exact w.fit i.1

/-- The full band lies within distance r/4 of its centre for every R. -/
lemma Window.auxRadius_small (w : s.Window N r R η) (i : Band k K × Fin 3) :
    24 * s.auxRadius i ≤ r :=
  w.mul_auxRadius_le (by omega) i

/-- The larger cube needed for the one-band estimate fits if R ≥ 3000. -/
lemma Window.auxRadius_fit (w : s.Window N r R η) (hR : 3000 ≤ R) (i : Band k K × Fin 3) :
    160 * s.auxRadius i ≤ r :=
  w.mul_auxRadius_le (by omega) i

lemma Window.auxCube_subset (w : s.Window N r R η) (hR : 3000 ≤ R) (i : Band k K × Fin 3) :
    closedCube (s.y i.1.1) (20 * (8 * s.auxRadius i)) ⊆ cube M := by
  have hf := w.auxRadius_fit hR i
  exact (AppA1Local261GProof.closedCube_mono _ (by omega)).trans (w.inside i.1.1)

lemma Window.auxRadius_scale (w : s.Window N r R η) (hR : 3000 ≤ R) {β δ cstar : ℝ}
    (hr : (r : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ)) (i : Band k K × Fin 3) :
    ((20 * (8 * s.auxRadius i) : ℕ) : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ) := by
  have hf := w.auxRadius_fit hR i
  exact (Nat.cast_le.mpr (by omega : 20 * (8 * s.auxRadius i) ≤ r)).trans hr

lemma Window.auxBand_subset (w : s.Window N r R η) (i : Band k K × Fin 3) :
    s.auxBand i ⊆ cube M := by
  have hf := w.auxRadius_small i
  intro x hx
  exact w.inside i.1.1 (AppA1Local261GProof.closedCube_mono _
    (by omega : 6 * s.auxRadius i ≤ r) (Finset.mem_sdiff.mp hx).1)

lemma auxBand_dist (hx : x ∈ s.auxBand i) :
    2 * s.auxRadius i ≤ supDist x (s.y i.1.1) ∧ supDist x (s.y i.1.1) ≤ 6 * s.auxRadius i := by
  obtain ⟨houter, hinner⟩ := Finset.mem_sdiff.mp hx
  refine ⟨le_of_not_gt fun hlt => hinner ?_, (mem_closedCube_iff_supDist _ _ _).mp houter⟩
  simp only [openCube, Fintype.mem_piFinset, Finset.mem_Ioo]
  intro d
  have hd : ((x - s.y i.1.1) d).natAbs ≤ supDist x (s.y i.1.1) :=
    Finset.le_sup (f := fun a : Fin 3 => ((x - s.y i.1.1) a).natAbs) (Finset.mem_univ d)
  simp only [Pi.sub_apply] at hd
  omega

lemma auxBand_diam (hx : x ∈ s.auxBand i) (hy : y ∈ s.auxBand i) :
    supDist x y ≤ 12 * s.auxRadius i := by
  have hx' := (auxBand_dist hx).2
  have hy' := (auxBand_dist hy).2
  have ht := supDist_triangle x (s.y i.1.1) y
  rw [supDist_symm (s.y i.1.1) y] at ht
  omega

/-- Strict separation also covers the exit from the closed cube used in
LowTemp, Lemma 3.16. Interchanging the indices gives the other radius. -/
lemma Window.auxRadius_lt_supDist (w : s.Window N r R η) (hij : i ≠ j)
    (hx : x ∈ s.auxBand i) (hy : y ∈ s.auxBand j) :
    s.auxRadius i < supDist x y := by
  obtain ⟨hxl, hxu⟩ := auxBand_dist hx
  obtain ⟨hyl, hyu⟩ := auxBand_dist hy
  have hpos := w.auxRadius_pos i
  have hxy := supDist_triangle x y (s.y j.1.1)
  by_cases hc : i.1.1 = j.1.1
  · rw [hc] at hxl hxu
    have hyx := supDist_triangle y x (s.y j.1.1)
    rw [supDist_symm y x] at hyx
    rcases s.auxRadius_ratio hij hc with h | h <;> omega
  · have hsep := w.sep _ _ hc
    have hi := w.auxRadius_small i
    have hj := w.auxRadius_small j
    have ht := supDist_triangle (s.y i.1.1) x (s.y j.1.1)
    rw [supDist_symm (s.y i.1.1) x] at ht
    omega

lemma Window.auxBand_sep (w : s.Window N r R η) (hij : i ≠ j)
    (hx : x ∈ s.auxBand i) (hy : y ∈ s.auxBand j) :
    s.auxRadius i ≤ supDist x y :=
  (w.auxRadius_lt_supDist hij hx hy).le

lemma Window.auxBand_disjoint (w : s.Window N r R η) :
    Pairwise (fun i j => Disjoint (s.auxBand i) (s.auxBand j)) := by
  intro i j hij
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  have h := w.auxRadius_lt_supDist hij hx hy
  simp [supDist, supNorm] at h

/-- Every subset of the other bands stays outside the closed cube of
radius `s.auxRadius i` about any point of band `i`. -/
lemma Window.auxBand_rest (w : s.Window N r R η) {D : Finset Site}
    (hD : D ⊆ (Finset.univ.erase i).biUnion s.auxBand)
    (hx : x ∈ s.auxBand i) (hy : y ∈ D) :
    s.auxRadius i < supDist x y := by
  obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.mp (hD hy)
  exact w.auxRadius_lt_supDist (Finset.mem_erase.mp hj).1.symm hx hyj

/-- The log-odds hypothesis of `separated_product`, uniformly for all stacks.
The window may use the Ordered scale N. The bound on r uses this paper’s
first excess scale at the coupling of the law. -/
theorem eventually_auxBand_logOdds {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) :
    ∃ cstar C_sep : ℝ, 0 < cstar ∧ 0 < C_sep ∧
      ∀ᶠ β : ℝ in 𝓝[>] criticalCoupling,
        ∀ {M k K N r R : ℕ} {η : ℝ} {s : Stack M k K},
          s.Window N r R η → (r : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ) →
          ∀ i, ∀ D : Finset Site, D ⊆ (Finset.univ.erase i).biUnion s.auxBand →
            ∀ τ, |logOdds (couplingLaw (coupling β) (cube M) 0 : Measure _)
              (s.auxBand i) D τ| ≤ C_sep := by
  obtain ⟨cstar, hcstar, hsep⟩ := h.upstream.local_est.exists_sep_bound
  obtain ⟨C_sep, hC, hev⟩ := hsep 1 12 zero_lt_one (by norm_num)
  refine ⟨cstar, C_sep, hcstar, hC, ?_⟩
  filter_upwards [hev, self_mem_nhdsWithin] with β hβ hgt
  have hb : 0 ≤ β := criticalCoupling_nonneg.trans (show criticalCoupling < β from hgt).le
  have hJ : IsCoupling 0 β (coupling β) :=
    ⟨coupling_symm β, fun _ _ hn => by simp [coupling, hn],
      fun _ _ ha => by simp [coupling, ha, hb]⟩
  intro M k K N r R η s w hr i D hD τ
  have hsub : D ⊆ cube M :=
    hD.trans (Finset.biUnion_subset.mpr fun j _ => w.auxBand_subset j)
  have hd : Disjoint (s.auxBand i) D := by
    refine Finset.disjoint_left.mpr fun x hx hxD => ?_
    have hdist := w.auxBand_rest hD hx hxD
    simp [supDist, supNorm] at hdist
  have hi : s.auxRadius i ≤ r := by
    have := w.auxRadius_small i
    omega
  refine hβ (coupling β) hJ (cube M) (s.auxBand i) D 0 τ (w.auxBand_subset i) hsub hd
    (s.auxRadius i) (w.auxRadius_pos i) ((Nat.cast_le.mpr hi).trans hr) ?_ ?_
  · intro x hx y hy
    exact_mod_cast auxBand_diam hx hy
  · intro x hx y hy
    rw [one_mul]
    exact Nat.cast_le.mpr (w.auxBand_rest hD hx hy).le

end Stack
end IsingOrderedGap.AppBB10
