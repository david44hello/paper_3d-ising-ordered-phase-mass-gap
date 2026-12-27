-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_CapacityChain
public import IsingOrderedGap.Proofs.AppB_B10Stack
public import IsingOrderedGap.Proofs.AppA_B6Separator
public import IsingOrderedGap.Proofs.AppB_TiltPropB7

/-!
# Appendix B.2 — Dyadic witnesses for offending bands

LowTemp, lines 3447–3482. Snap each viewer relative to its band centre.
An extra grid spacing in the patch radius pays for the displacement, so
only the depth and snapped centre need to be counted.
-/

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppBB10
namespace Stack

open AppAB6 (gridSnap gridSnap_mem_sepGrid supDist_gridSnap_le sepGrid sepGrid_card_le)
open AppBTiltPropB7 (mem_closedCube_iff_supDist mem_closedCube_self supDist_eq_zero supDist_triangle)

noncomputable section

variable {M k K : ℕ} (s : Stack M k K) (j : Band k K)

/-- Mesh at depth `d`, starting at the largest power of two at most the positive radius. -/
def side (d : ℕ) : ℕ := 2 ^ (Nat.log 2 (s.radius j) - d)

/-- The grid is taken about zero and translated to the marked site. -/
def choices : Finset (ℕ × Site) :=
  (Finset.range (Nat.log 2 (s.radius j) + 1)).biUnion fun d =>
    (sepGrid (s.side j d) (100 * s.radius j)).image fun u => (d, s.y j.1 + u)

/-- Restrict each witness to its own band. -/
def patch (w : ℕ × Site) : Finset Site :=
  s.band j ∩ closedCube w.2 (25 * s.side j w.1)

lemma mem_choices_iff {w : ℕ × Site} :
    w ∈ s.choices j ↔ w.1 ≤ Nat.log 2 (s.radius j) ∧
      ∃ u ∈ sepGrid (s.side j w.1) (100 * s.radius j), s.y j.1 + u = w.2 := by
  constructor
  · intro hw
    obtain ⟨d, hd, hw⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hd), u, hu, rfl⟩
  · rintro ⟨hd, u, hu, hy⟩
    exact Finset.mem_biUnion.mpr ⟨w.1, Finset.mem_range.mpr (Nat.lt_succ_of_le hd),
      Finset.mem_image.mpr ⟨u, hu, Prod.ext rfl hy⟩⟩

lemma side_bounds (hv : 1 ≤ s.radius j) (d : ℕ) :
    1 ≤ s.side j d ∧ s.side j d ≤ s.radius j := by
  unfold side
  exact ⟨Nat.one_le_two_pow, (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.sub_le _ d)).trans (Nat.pow_log_le_self 2 (by omega))⟩

lemma side_bounds_of_mem (hv : 1 ≤ s.radius j) {w : ℕ × Site} (_hw : w ∈ s.choices j) :
    1 ≤ s.side j w.1 ∧ s.side j w.1 ≤ s.radius j :=
  s.side_bounds j hv w.1

/-- Every viewer has a witness at the prescribed depth, including at radius zero. -/
theorem cover {d : ℕ} (hd : d ≤ Nat.log 2 (s.radius j)) {z : Site} (hz : z ∈ s.band j) :
    ∃ y, (d, y) ∈ s.choices j ∧
      s.band j ∩ closedCube z (24 * s.side j d) ⊆ s.patch j (d, y) := by
  let b := s.side j d
  let u := gridSnap b (z - s.y j.1)
  have hb : 1 ≤ b := Nat.one_le_two_pow
  have hz' : supDist z (s.y j.1) ≤ 6 * s.radius j :=
    (mem_closedCube_iff_supDist _ _ _).mp (Finset.mem_sdiff.mp hz).1
  have hu : u ∈ sepGrid b (100 * s.radius j) := by
    by_cases hv : 1 ≤ s.radius j
    · have hle : b ≤ s.radius j := (s.side_bounds j hv d).2
      apply gridSnap_mem_sepGrid hb _ (by omega)
      rw [mem_closedCube_iff_supDist, supDist, sub_zero]
      unfold supDist at hz'
      omega
    · have he := (supDist_eq_zero z (s.y j.1)).mp (by omega)
      have hu0 : u = 0 := by ext i; simp [u, he, gridSnap]
      rw [hu0]
      exact Finset.mem_filter.mpr ⟨mem_closedCube_self _ _, fun i => dvd_zero _⟩
  refine ⟨s.y j.1 + u, (s.mem_choices_iff j).mpr ⟨hd, u, hu, rfl⟩, ?_⟩
  have hzu : supDist z (s.y j.1 + u) ≤ b := by
    rw [supDist, ← sub_sub]
    exact supDist_gridSnap_le hb (z - s.y j.1)
  intro x hx
  obtain ⟨hxband, hxz⟩ := Finset.mem_inter.mp hx
  refine Finset.mem_inter.mpr ⟨hxband, (mem_closedCube_iff_supDist _ _ _).mpr ?_⟩
  change supDist x (s.y j.1 + u) ≤ 25 * b
  have hx : supDist x z ≤ 24 * b := (mem_closedCube_iff_supDist _ _ _).mp hxz
  exact (supDist_triangle x z _).trans (by omega)

/-- Rounding the radius down to a power of two loses at most a factor of two. -/
private lemma radius_le (d : ℕ) : s.radius j ≤ 2 * 2 ^ d * s.side j d := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (s.radius j)
  rw [pow_succ'] at h
  rw [side, mul_assoc, ← pow_add]
  exact h.le.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by omega)))

/-- The count at a single depth is uniform in the band and the stack. -/
theorem choices_card_le (hv : 1 ≤ s.radius j) (d : ℕ) :
    ((s.choices j).filter fun w => w.1 = d).card ≤ (1400 * 2 ^ d) ^ 3 := by
  let G := sepGrid (s.side j d) (100 * s.radius j)
  have hsub : (s.choices j).filter (fun w => w.1 = d) ⊆
      G.image (fun u => (d, s.y j.1 + u)) := by
    intro w hw
    obtain ⟨hw, hd⟩ := Finset.mem_filter.mp hw
    obtain ⟨u, hu, hy⟩ := ((s.mem_choices_iff j).mp hw).2
    rw [hd] at hu
    exact Finset.mem_image.mpr ⟨u, hu, Prod.ext hd.symm hy⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  obtain ⟨hb, hbv⟩ := s.side_bounds j hv d
  have hb' : 0 < (s.side j d : ℝ) := by exact_mod_cast (show 0 < s.side j d by omega)
  have hv' : (s.radius j : ℝ) ≤ 2 * 2 ^ d * (s.side j d : ℝ) := by
    exact_mod_cast s.radius_le j d
  have hratio : 7 * (((100 * s.radius j : ℕ) : ℝ) / s.side j d) ≤ 1400 * (2 : ℝ) ^ d := by
    rw [← mul_div_assoc, div_le_iff₀ hb']
    push_cast
    linarith only [hv']
  have hcount : (G.card : ℝ) ≤ (1400 * (2 : ℝ) ^ d) ^ 3 := by
    refine (sepGrid_card_le hb (Nat.mul_le_mul_left 100 hbv)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hratio 3
  exact_mod_cast hcount

private lemma sum_by_depth (f : ℕ → ℝ) :
    ∑ w ∈ s.choices j, f w.1 =
      ∑ d ∈ Finset.range (Nat.log 2 (s.radius j) + 1),
        (((s.choices j).filter fun w => w.1 = d).card : ℝ) * f d := by
  have hmaps : ∀ w ∈ s.choices j, Prod.fst w ∈ Finset.range (Nat.log 2 (s.radius j) + 1) :=
    fun _ hw => Finset.mem_range.mpr (Nat.lt_succ_of_le ((s.mem_choices_iff j).mp hw).1)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d _ => ?_
  calc
    _ = ∑ _w ∈ (s.choices j).filter (fun w => w.1 = d), f d :=
      Finset.sum_congr rfl fun _ hw => congrArg f (Finset.mem_filter.mp hw).2
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The mesh count grows by eight per depth, while the weight decreases by sixteen. -/
private lemma depth_cost {t R A L : ℝ}
    (hA : t * A = R + Real.log (2 * 1400 ^ 3)) (hL : t * L = Real.log 16) (d : ℕ) :
    (1400 * (2 : ℝ) ^ d) ^ 3 * Real.exp (-t * (A + L * d)) =
      Real.exp (-R) / 2 * (1 / 2 : ℝ) ^ d := by
  have he : -t * (A + L * d) =
      -R + -Real.log (2 * 1400 ^ 3) + (d : ℝ) * -Real.log 16 := by
    rw [neg_mul, mul_add, ← mul_assoc, hA, hL]
    ring
  rw [he, Real.exp_add, Real.exp_add, Real.exp_nat_mul,
    Real.exp_neg (Real.log (2 * 1400 ^ 3)), Real.exp_log (by norm_num),
    Real.exp_neg (Real.log 16), Real.exp_log (by norm_num),
    mul_pow, ← pow_mul, Nat.mul_comm d 3, pow_mul,
    show (1 / 2 : ℝ) = 2 ^ 3 * (16 : ℝ)⁻¹ by norm_num, mul_pow]
  ring

/-- The budget is chosen before the stack, uniformly over all band radii. -/
theorem choices_cost {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R) :
    ∃ A L : ℝ, 0 < A ∧ 0 < L ∧
      ∀ (M k K : ℕ) (s : Stack M k K) (j : Band k K), 1 ≤ s.radius j →
        ∑ w ∈ s.choices j, Real.exp (-t * (A + L * w.1)) ≤ Real.exp (-R) := by
  let A := (R + Real.log (2 * 1400 ^ 3)) / t
  let L := Real.log 16 / t
  refine ⟨A, L, div_pos (add_pos_of_nonneg_of_pos hR (Real.log_pos (by norm_num))) ht,
    div_pos (Real.log_pos (by norm_num)) ht, ?_⟩
  intro M k K s j hv
  have hA : t * A = R + Real.log (2 * 1400 ^ 3) := by unfold A; field_simp
  have hL : t * L = Real.log 16 := by unfold L; field_simp
  let n := Nat.log 2 (s.radius j) + 1
  have hgeom : ∑ d ∈ Finset.range n, (1 / 2 : ℝ) ^ d ≤ 2 := by
    linarith only [geom_sum_mul (1 / 2 : ℝ) n, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
  rw [s.sum_by_depth j (fun d => Real.exp (-t * (A + L * d)))]
  calc
    _ ≤ ∑ d ∈ Finset.range n, Real.exp (-R) / 2 * (1 / 2 : ℝ) ^ d := by
      refine Finset.sum_le_sum fun d _ => ?_
      rw [← depth_cost hA hL d]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast s.choices_card_le j hv d)
        (Real.exp_pos _).le
    _ ≤ Real.exp (-R) / 2 * 2 := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = Real.exp (-R) := by ring

end
end Stack
end IsingOrderedGap.AppBB10
