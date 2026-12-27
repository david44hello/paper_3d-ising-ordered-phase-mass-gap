-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.AppA2_ChiTools

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace IsingOrderedGap.AppA2OrderPropA14

/-- Translate a finite sum by `-w` and enlarge its support. -/
private lemma cut_sum_sub_le (w : Site) {S T : Finset Site}
    {f : Site → ℝ} (g : Site → ℝ)
    (hmap : ∀ p ∈ S, p - w ∈ T)
    (hg : ∀ q : Site, 0 ≤ g q)
    (hle : ∀ p ∈ S, f p ≤ g (p - w)) :
    (∑ p ∈ S, f p) ≤ ∑ q ∈ T, g q := by
  have hinj : Set.InjOn (fun p : Site => p - w) (↑S : Set Site) :=
    fun _ _ _ _ he => sub_left_inj.mp he
  calc
    _ ≤ ∑ p ∈ S, g (p - w) := Finset.sum_le_sum hle
    _ = ∑ q ∈ S.image (fun p => p - w), g q :=
      (Finset.sum_image hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.image_subset_iff.mpr hmap) fun q _ _ => hg q

private lemma cut_uniformWeight_nonneg (Q : Finset Site) (p : Site) :
    0 ≤ uniformWeight Q p := by
  unfold uniformWeight
  split_ifs <;> positivity

/-- Each band weight costs at most `61^3` times the corresponding
uniform weight on the enlarged cube. The origin weight costs `s⁻³`. -/
private lemma cut_three_weights_le {s : ℕ} (hs : 1 ≤ s)
    {w z u v t x y : Site}
    (hu : u ∈ closedCube 0 s)
    (hv : v ∈ bandSet w s)
    (ht : t ∈ bandSet z s)
    (hx : x ∈ closedCube 0 (30 * s))
    (hy : y ∈ closedCube 0 (30 * s)) :
    uniformWeight (closedCube 0 s) u *
        uniformWeight (bandSet w s) v *
        uniformWeight (bandSet z s) t ≤
      (61 ^ 6 * ((s : ℝ) ^ 3)⁻¹) *
        (uniformWeight (closedCube 0 (30 * s)) x *
          uniformWeight (closedCube 0 (30 * s)) y) := by
  let B := closedCube 0 (30 * s)
  have hs3 : 0 < (s : ℝ) ^ 3 :=
    pow_pos (Nat.cast_pos.mpr (by omega)) 3
  have hbase {Q : Finset Site} {p : Site} (hp : p ∈ Q)
      (hcard : s ^ 3 ≤ Q.card) :
      uniformWeight Q p ≤ ((s : ℝ) ^ 3)⁻¹ := by
    rw [uniformWeight, if_pos hp]
    exact inv_anti₀ hs3 (by exact_mod_cast hcard)
  have hu' := hbase hu (by
    rw [card_closedCube_eq]
    exact Nat.pow_le_pow_left (by omega) 3)
  have hBpos : 0 < (B.card : ℝ) := by
    dsimp only [B]
    rw [card_closedCube_eq]
    positivity
  have hBcard : (B.card : ℝ) ≤ (61 : ℝ) ^ 3 * (s : ℝ) ^ 3 := by
    dsimp only [B]
    rw [card_closedCube_eq, ← mul_pow]
    have hside : 2 * (30 * s) + 1 ≤ 61 * s := by omega
    exact_mod_cast Nat.pow_le_pow_left hside 3
  have hband {c p q : Site} (hp : p ∈ bandSet c s) (hq : q ∈ B) :
      uniformWeight (bandSet c s) p ≤ 61 ^ 3 * uniformWeight B q := by
    refine (hbase hp (card_bandSet_ge c hs)).trans ?_
    rw [uniformWeight, if_pos hq, le_mul_inv_iff₀ hBpos, inv_mul_le_iff₀' hs3]
    exact hBcard
  have huv := mul_le_mul hu' (hband hv hx)
    (cut_uniformWeight_nonneg _ _) (inv_nonneg.mpr hs3.le)
  have huv_nn :
      0 ≤ uniformWeight (closedCube 0 s) u * uniformWeight (bandSet w s) v :=
    mul_nonneg (cut_uniformWeight_nonneg _ _) (cut_uniformWeight_nonneg _ _)
  refine (mul_le_mul huv (hband ht hy)
    (cut_uniformWeight_nonneg _ _) (huv_nn.trans huv)).trans_eq ?_
  dsimp only [B]
  ring

set_option maxHeartbeats 500000 in
/-- Count the nearby centers `z` first, then the centers `w` whose
translated origin cube contains a fixed site `a`. -/
private lemma cut_grid_multiplicity_le {G : Finset Site} {s : ℕ}
    (hs : 1 ≤ s)
    (hsep : ∀ w₁ ∈ G, ∀ w₂ ∈ G, w₁ ≠ w₂ → s ≤ supDist w₁ w₂)
    (A : Finset Site) (F : Site → ℝ) (hF : ∀ a : Site, 0 ≤ F a) :
    (∑ w ∈ G, ∑ _z ∈ G.filter (fun z => supDist w z ≤ 24 * s),
      ∑ a ∈ A.filter (fun a => a ∈ closedCube (-w) s), F a) ≤
      (51 : ℝ) ^ 3 * 5 ^ 3 * ∑ a ∈ A, F a := by
  have hs3 : 0 < (s : ℝ) ^ 3 :=
    pow_pos (Nat.cast_pos.mpr (by omega)) 3
  have hpack (S : Finset Site) (hSG : S ⊆ G) (c : Site) (R : ℕ)
      (hSc : S ⊆ closedCube c R) (K : ℝ)
      (hR : ((2 * (R + s) + 1 : ℕ) : ℝ) ≤ K * (s : ℝ)) :
      (S.card : ℝ) ≤ K ^ 3 := by
    have hsepS : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → s ≤ supDist p q :=
      fun p hp q hq => hsep p (hSG hp) q (hSG hq)
    refine le_of_mul_le_mul_right ?_ hs3
    rw [← mul_pow]
    exact (sep_grid_card_in_cube_le hs c hsepS hSc).trans
      (pow_le_pow_left₀ (by positivity) hR 3)
  have hZ (w : Site) :
      ((G.filter (fun z => supDist w z ≤ 24 * s)).card : ℝ) ≤ 51 ^ 3 := by
    refine hpack (G.filter (fun z => supDist w z ≤ 24 * s))
      (Finset.filter_subset _ _) w (24 * s) ?_ 51 ?_
    · intro z hz
      rw [mem_closedCube_iff_supDist, supDist_symm z w]
      exact (Finset.mem_filter.mp hz).2
    · exact_mod_cast (show 2 * (24 * s + s) + 1 ≤ 51 * s by omega)
  have hW (a : Site) :
      ((G.filter (fun w => a ∈ closedCube (-w) s)).card : ℝ) ≤ 5 ^ 3 := by
    refine hpack (G.filter (fun w => a ∈ closedCube (-w) s))
      (Finset.filter_subset _ _) (-a) s ?_ 5 ?_
    · intro w hw
      have ha : a ∈ closedCube (-w) s := (Finset.mem_filter.mp hw).2
      rw [mem_closedCube_iff_supDist, supDist, sub_neg_eq_add] at ha ⊢
      rw [add_comm w a]
      exact ha
    · exact_mod_cast (show 2 * (s + s) + 1 ≤ 5 * s by omega)
  calc
    _ ≤ (51 : ℝ) ^ 3 *
        ∑ w ∈ G, ∑ a ∈ A.filter (fun a => a ∈ closedCube (-w) s), F a := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hZ w)
        (Finset.sum_nonneg fun a _ => hF a)
    _ = (51 : ℝ) ^ 3 *
        ∑ a ∈ A, ∑ _w ∈ G.filter (fun w => a ∈ closedCube (-w) s), F a := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      rw [mul_assoc ((51 : ℝ) ^ 3) (5 ^ 3)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hW a) (hF a)

set_option maxHeartbeats 750000 in
/-- Proposition A.14, Step 4. Translate each nearby grid pair by `-w`,
enlarge both bands to `closedCube 0 (30 * s)`, and bound the multiplicity
of the translated origin cubes using separation of the grid. -/
theorem sum_grid_band_pairs_le_cube
    {H : Site → Site → Site → ℝ} {G : Finset Site} {s L : ℕ}
    (hs : 1 ≤ s) (hsL : s ≤ L)
    (hG : G ⊆ closedCube 0 (3 * L))
    (hsep : ∀ w₁ ∈ G, ∀ w₂ ∈ G, w₁ ≠ w₂ → s ≤ supDist w₁ w₂)
    (hH : ∀ a x y : Site, 0 ≤ H a x y)
    (htrans : ∀ a x y b : Site, H (a + b) (x + b) (y + b) = H a x y) :
    (∑ w ∈ G, ∑ z ∈ G.filter (fun z => supDist w z ≤ 24 * s),
      ∑ u ∈ closedCube 0 s, ∑ v ∈ bandSet w s, ∑ t ∈ bandSet z s,
        uniformWeight (closedCube 0 s) u *
          uniformWeight (bandSet w s) v *
          uniformWeight (bandSet z s) t * H u v t) ≤
      ((51 : ℝ) ^ 3 * 5 ^ 3 * 61 ^ 6) * ((s : ℝ) ^ 3)⁻¹ *
        ∑ a ∈ closedCube 0 (4 * L),
          ∑ x ∈ closedCube 0 (30 * s), ∑ y ∈ closedCube 0 (30 * s),
            uniformWeight (closedCube 0 (30 * s)) x *
              uniformWeight (closedCube 0 (30 * s)) y * H a x y := by
  let A := closedCube 0 (4 * L)
  let B := closedCube 0 (30 * s)
  let K : ℝ := 61 ^ 6 * ((s : ℝ) ^ 3)⁻¹
  let f (a x y : Site) : ℝ :=
    K * (uniformWeight B x * uniformWeight B y * H a x y)
  let F (a : Site) : ℝ := ∑ x ∈ B, ∑ y ∈ B, f a x y
  have hK : 0 ≤ K := by
    dsimp only [K]
    positivity
  have hf (a x y : Site) : 0 ≤ f a x y :=
    mul_nonneg hK
      (mul_nonneg
        (mul_nonneg (cut_uniformWeight_nonneg B x)
          (cut_uniformWeight_nonneg B y))
        (hH a x y))
  have hF (a : Site) : 0 ≤ F a :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hf a x y
  have hsum :
      (∑ a ∈ A, F a) =
        K * ∑ a ∈ A, ∑ x ∈ B, ∑ y ∈ B,
          uniformWeight B x * uniformWeight B y * H a x y := by
    simp only [F, f, Finset.mul_sum]
  calc
    _ ≤ ∑ w ∈ G, ∑ _z ∈ G.filter (fun z => supDist w z ≤ 24 * s),
        ∑ a ∈ A.filter (fun a => a ∈ closedCube (-w) s), F a := by
      refine Finset.sum_le_sum fun w hw => Finset.sum_le_sum fun z hz => ?_
      have hwz : supDist w z ≤ 24 * s := (Finset.mem_filter.mp hz).2
      have h0w : supDist 0 w ≤ 3 * L := by
        rw [supDist_symm 0 w]
        exact (mem_closedCube_iff_supDist 0 w (3 * L)).mp (hG hw)

      -- The translate of the origin cube lies in both required cubes.
      have huMap (u : Site) (hu : u ∈ closedCube 0 s) :
          u - w ∈ A.filter (fun a => a ∈ closedCube (-w) s) := by
        have hu0 := (mem_closedCube_iff_supDist 0 u s).mp hu
        have huw : supDist u w ≤ 4 * L :=
          (supDist_triangle u 0 w).trans (by omega)
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · apply (mem_closedCube_iff_supDist 0 (u - w) (4 * L)).mpr
          simpa only [supDist, sub_zero] using huw
        · apply (mem_closedCube_iff_supDist (-w) (u - w) s).mpr
          simpa only [supDist, sub_neg_eq_add, sub_add_cancel, sub_zero] using hu0

      -- A band about any center within `24 * s` of `w` translates into `B`.
      have hbandMap (c : Site) (hwc : supDist w c ≤ 24 * s)
          (p : Site) (hp : p ∈ bandSet c s) : p - w ∈ B := by
        have hpc : supDist p c ≤ 6 * s :=
          (mem_closedCube_iff_supDist c p (6 * s)).mp
            (Finset.mem_sdiff.mp hp).1
        have hcw : supDist c w ≤ 24 * s := by
          rw [supDist_symm c w]
          exact hwc
        have hpw : supDist p w ≤ 30 * s :=
          (supDist_triangle p c w).trans (by omega)
        apply (mem_closedCube_iff_supDist 0 (p - w) (30 * s)).mpr
        simpa only [supDist, sub_zero] using hpw
      have hvMap := hbandMap w (by
        simp [supDist, supNorm, Finset.sup_le_iff])
      have htMap := hbandMap z hwz

      -- Use the same translation in all three variables.
      refine cut_sum_sub_le w F huMap hF ?_
      intro u hu
      refine cut_sum_sub_le w (fun x => ∑ y ∈ B, f (u - w) x y)
        hvMap (fun x => Finset.sum_nonneg fun y _ => hf (u - w) x y) ?_
      intro v hv
      refine cut_sum_sub_le w (f (u - w) (v - w)) htMap
        (hf (u - w) (v - w)) ?_
      intro t ht
      have hshift : H (u - w) (v - w) (t - w) = H u v t := by
        simpa only [sub_eq_add_neg] using htrans u v t (-w)
      dsimp only [f]
      rw [hshift, ← mul_assoc K]
      exact mul_le_mul_of_nonneg_right
        (cut_three_weights_le hs hu hv ht (hvMap v hv) (htMap t ht))
        (hH u v t)
    _ ≤ (51 : ℝ) ^ 3 * 5 ^ 3 * ∑ a ∈ A, F a :=
      cut_grid_multiplicity_le hs hsep A F hF
    _ = _ := by
      rw [hsum]
      simp only [A, B, K, mul_assoc]

end IsingOrderedGap.AppA2OrderPropA14
