-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.AppA2_ChiTools

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace IsingOrderedGap.AppA2OrderPropA14

set_option maxHeartbeats 600000 in
/-- Proposition A.14, Step 2. Each site belongs to at most `15 ^ 3` bands
of the separated grid. Translate the resulting sum by `-x` and apply
Proposition A.13 at the origin. -/
theorem sum_grid_band_truncPair_le_of_chi
    {β H : ℝ} {r s L : ℕ} {G : Finset Site}
    (hs : 1 ≤ s) (hsL : s ≤ L)
    (hR : 10 * L ≤ ⌊H ^ (10 : ℝ) * (r : ℝ)⌋₊)
    (hG : G ⊆ closedCube 0 (3 * L))
    (hsep : ∀ w₁ ∈ G, ∀ w₂ ∈ G, w₁ ≠ w₂ → s ≤ supDist w₁ w₂)
    (htrans : ∀ x y z : Site, truncPair β (x + z) (y + z) = truncPair β x y)
    (hT : ∀ x y : Site, 0 ≤ truncPair β x y)
    (hchi : (∑ a ∈ closedCube 0 ⌊H ^ (10 : ℝ) * (r : ℝ)⌋₊,
        truncPair β 0 a) ≤ H ^ 7 * (r : ℝ) ^ 3 * criticalA r) :
    (∑ w ∈ G, ∑ x ∈ closedCube 0 s, ∑ y ∈ bandSet w s,
      uniformWeight (closedCube 0 s) x * uniformWeight (bandSet w s) y *
        truncPair β x y) ≤
      (15 : ℝ) ^ 3 * ((s : ℝ) ^ 3)⁻¹ *
        (H ^ 7 * (r : ℝ) ^ 3 * criticalA r) := by
  let R : ℕ := ⌊H ^ (10 : ℝ) * (r : ℝ)⌋₊
  let Q := closedCube 0 (9 * L)
  let K : ℝ := 15 ^ 3 * ((s : ℝ) ^ 3)⁻¹
  let B : ℝ := H ^ 7 * (r : ℝ) ^ 3 * criticalA r
  have hs3 : 0 < (s : ℝ) ^ 3 :=
    pow_pos (Nat.cast_pos.mpr (by omega)) 3
  have hK : 0 ≤ K := by
    dsimp only [K]
    positivity

  -- All bands lie in the same cube, independently of their centers.
  have hband (w : Site) (hw : w ∈ G) : bandSet w s ⊆ Q := by
    intro y hy
    have hyw : supDist y w ≤ 6 * s :=
      (mem_closedCube_iff_supDist w y (6 * s)).mp
        (Finset.mem_sdiff.mp hy).1
    have hw0 := (mem_closedCube_iff_supDist 0 w (3 * L)).mp (hG hw)
    exact (mem_closedCube_iff_supDist 0 y (9 * L)).mpr
      ((supDist_triangle y w 0).trans (by omega))

  -- Pack the centers whose bands contain a fixed site y.
  have hmass (y : Site) :
      (∑ w ∈ G, uniformWeight (bandSet w s) y) ≤ K := by
    let S := G.filter (fun w => y ∈ bandSet w s)
    have hsepS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → s ≤ supDist u v :=
      fun u hu v hv =>
        hsep u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1
    have hsub : S ⊆ closedCube y (6 * s) := by
      intro w hw
      have hy : y ∈ bandSet w s := (Finset.mem_filter.mp hw).2
      rw [mem_closedCube_iff_supDist, supDist_symm w y]
      exact (mem_closedCube_iff_supDist w y (6 * s)).mp
        (Finset.mem_sdiff.mp hy).1
    have hcount : (S.card : ℝ) ≤ (15 : ℝ) ^ 3 := by
      have hside : ((2 * (6 * s + s) + 1 : ℕ) : ℝ) ≤ 15 * (s : ℝ) := by
        exact_mod_cast (show 2 * (6 * s + s) + 1 ≤ 15 * s by omega)
      refine le_of_mul_le_mul_right ?_ hs3
      rw [← mul_pow]
      exact (sep_grid_card_in_cube_le hs y hsepS hsub).trans
        (pow_le_pow_left₀ (by positivity) hside 3)
    calc
      _ = ∑ w ∈ S, ((bandSet w s).card : ℝ)⁻¹ := by
        simp only [S, Finset.sum_filter, uniformWeight]
      _ ≤ ∑ _w ∈ S, ((s : ℝ) ^ 3)⁻¹ := by
        refine Finset.sum_le_sum fun w _ => inv_anti₀ hs3 ?_
        exact_mod_cast card_bandSet_ge w hs
      _ ≤ K := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcount (inv_nonneg.mpr hs3.le)

  -- For x in the origin cube, Q - x lies in the A.13 cube.
  have hchi_x (x : Site) (hx : x ∈ closedCube 0 s) :
      (∑ y ∈ Q, truncPair β x y) ≤ B := by
    have h0x : supDist 0 x ≤ s := by
      rw [supDist_symm 0 x]
      exact (mem_closedCube_iff_supDist 0 x s).mp hx
    have himg : Q.image (fun y => y - x) ⊆ closedCube 0 R := by
      refine Finset.image_subset_iff.mpr fun y hy => ?_
      have hy0 := (mem_closedCube_iff_supDist 0 y (9 * L)).mp hy
      have hyx : supDist y x ≤ 10 * L :=
        (supDist_triangle y 0 x).trans (by omega)
      apply (mem_closedCube_iff_supDist 0 (y - x) R).mpr
      simpa only [supDist, sub_zero] using hyx.trans hR
    have hinj : Set.InjOn (fun y : Site => y - x) (↑Q : Set Site) :=
      fun _ _ _ _ he => sub_left_inj.mp he
    calc
      _ = ∑ a ∈ Q.image (fun y => y - x), truncPair β 0 a := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun y _ => ?_
        simpa only [zero_add, sub_add_cancel] using htrans 0 (y - x) x
      _ ≤ ∑ a ∈ closedCube 0 R, truncPair β 0 a :=
        Finset.sum_le_sum_of_subset_of_nonneg himg fun a _ _ => hT 0 a
      _ ≤ B := hchi

  -- Extend each band sum by zero, then sum over the centers first.
  have hper_x (x : Site) (hx : x ∈ closedCube 0 s) :
      (∑ w ∈ G, ∑ y ∈ bandSet w s,
        uniformWeight (bandSet w s) y * truncPair β x y) ≤ K * B := by
    calc
      _ = ∑ w ∈ G, ∑ y ∈ Q,
          uniformWeight (bandSet w s) y * truncPair β x y := by
        refine Finset.sum_congr rfl fun w hw => ?_
        refine Finset.sum_subset (hband w hw) fun y _ hy => ?_
        rw [uniformWeight, if_neg hy, zero_mul]
      _ = ∑ y ∈ Q,
          (∑ w ∈ G, uniformWeight (bandSet w s) y) * truncPair β x y := by
        simp only [Finset.sum_mul]
        exact Finset.sum_comm
      _ ≤ K * ∑ y ∈ Q, truncPair β x y := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_right (hmass y) (hT x y)
      _ ≤ K * B := mul_le_mul_of_nonneg_left (hchi_x x hx) hK

  -- The remaining average over x has total weight one.
  have hprob : ∑ x ∈ closedCube 0 s, uniformWeight (closedCube 0 s) x = 1 := by
    have hc : 0 < ((closedCube 0 s).card : ℝ) := by
      rw [card_closedCube_eq]
      positivity
    unfold uniformWeight
    rw [Finset.sum_congr rfl fun x hx => if_pos hx,
      Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ hc.ne'
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ x ∈ closedCube 0 s, uniformWeight (closedCube 0 s) x * (K * B) := by
      refine Finset.sum_le_sum fun x hx => ?_
      have hx_nn : 0 ≤ uniformWeight (closedCube 0 s) x := by
        rw [uniformWeight, if_pos hx]
        positivity
      simpa only [Finset.mul_sum, mul_assoc] using
        mul_le_mul_of_nonneg_left (hper_x x hx) hx_nn
    _ = K * B := by rw [← Finset.sum_mul, hprob, one_mul]

end IsingOrderedGap.AppA2OrderPropA14
