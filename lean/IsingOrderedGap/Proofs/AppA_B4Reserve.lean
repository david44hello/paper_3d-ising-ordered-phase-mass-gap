-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_B4Sample

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppAB4

/-! Each tip reserves its own band path and the same closed axial segment.
The choice of the reserve precedes the choice of the covering scale. -/

/-- The entire positive first-axis segment shared by the two reserves. -/
def Trunk (z : Site) (m R : ℕ) (x : Site) : Prop :=
  ∃ a : ℤ, 4 * (m : ℤ) ≤ a ∧ a ≤ 4 * (R : ℤ) ∧ x = z + ![a, 0, 0]

variable {z u x : Site} {m R t s M : ℕ}

lemma trunk_iff_box : Trunk z m R x ↔
    ∀ i, (z + ![4 * (m : ℤ), 0, 0]) i ≤ x i ∧ x i ≤ (z + ![4 * (R : ℤ), 0, 0]) i := by
  constructor
  · rintro ⟨a, ha, ha', rfl⟩ i
    fin_cases i <;> simp
    omega
  · intro h
    have h0 := h 0
    simp at h0
    refine ⟨x 0 - z 0, by omega, by omega, ?_⟩
    funext i
    have hi := h i
    fin_cases i <;> simp at hi ⊢ <;> omega

/-- The shared part can be traversed in a single segment. -/
theorem reach_trunk (hmR : m ≤ R) :
    Reach (Trunk z m R) 1 (z + ![4 * (m : ℤ), 0, 0]) (z + ![4 * (R : ℤ), 0, 0]) := by
  apply Reach.single (i := 0)
  have hfix : ∀ j : Fin 3, j ≠ 0 →
      (z + ![4 * (m : ℤ), 0, 0]) j = (z + ![4 * (R : ℤ), 0, 0]) j := by
    intro j hj
    fin_cases j <;> first | rfl | exact (hj rfl).elim
  refine ⟨hfix, fun y hy ht => trunk_iff_box.mpr fun i => ?_⟩
  by_cases hi : i = 0
  · subst i
    rw [Set.uIcc_of_le (by simp; omega)] at ht
    exact ht
  · rw [hy i hi, hfix i hi]
    exact ⟨le_rfl, le_rfl⟩

private lemma trunk_inside (x : Site) (hx : Trunk z m R x) : x ∈ closedCube z (8 * R) := by
  obtain ⟨a, ha, ha', rfl⟩ := hx
  simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  fin_cases i <;> simp
  omega

/-- If a step crosses a given coordinate, its starting point is within
one step of that coordinate. No monotonicity of the samples is needed. -/
private lemma sample_crossing {p : ℕ → Site} {k : ℕ} {a : ℤ}
    (hstep : ∀ j < k, supDist (p (j + 1)) (p j) ≤ s)
    (hl : p 0 0 ≤ a) (hr : a ≤ p k 0) :
    ∃ j ≤ k, p j 0 ≤ a ∧ a ≤ p j 0 + (s : ℤ) := by
  induction k with
  | zero => exact ⟨0, le_rfl, hl, by omega⟩
  | succ k ih =>
    by_cases h : a ≤ p k 0
    · obtain ⟨j, hj, hj'⟩ := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi)) h
      exact ⟨j, hj.trans (Nat.le_succ k), hj'⟩
    · have hd : (p (k + 1) 0 - p k 0).natAbs ≤ s :=
        (Finset.le_sup (f := fun i : Fin 3 => ((p (k + 1) - p k) i).natAbs)
          (Finset.mem_univ 0)).trans (hstep k (Nat.lt_succ_self k))
      exact ⟨k, Nat.le_succ k, by omega⟩

private lemma trunk_cover (hmR : m ≤ R) (hs : 1 ≤ s) (hM : R ≤ M * s) :
    ∃ I : Finset Site, I.card ≤ (16 * M + 1) + 1 ∧
      (∀ c ∈ I, Trunk z m R c) ∧ ∀ x, Trunk z m R x → ∃ c ∈ I, x ∈ closedCube c s := by
  obtain ⟨p, k, hk, hp, hq, hm, hstep⟩ :=
    (reach_trunk (z := z) hmR).sample trunk_inside hs hM
  refine ⟨(Finset.range (k + 1)).image p, Finset.card_image_le.trans ?_, ?_, ?_⟩
  · rw [Finset.card_range]
    omega
  · intro c hc
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
    exact hm j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  · intro x hx
    have hx0 := trunk_iff_box.mp hx 0
    rw [← hp, ← hq] at hx0
    obtain ⟨j, hj, hlo, hhi⟩ := sample_crossing hstep hx0.1 hx0.2
    refine ⟨p j, Finset.mem_image_of_mem p (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)), ?_⟩
    simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have hxi := trunk_iff_box.mp hx i
    have hpi := trunk_iff_box.mp (hm j hj) i
    fin_cases i <;> simp at hxi hpi ⊢ <;> omega

/-- Reserve one tip's path to the positive axis together with the full
trunk, for either end band. Every covering center lies on the reserve. -/
theorem exists_reserve (hm : 1 ≤ m) (hmR : 16 * m ≤ R) (ht : t = m ∨ t = R)
    (hu : u ∈ bandSet z t) :
    ∃ B : Site → Prop, (∀ x, Trunk z m R x → B x) ∧
      (∀ x, B x → x ∈ bandSet z t ∨ Trunk z m R x) ∧
      Reach B 5 u (z + ![4 * (t : ℤ), 0, 0]) ∧
      (∃ J : Finset (Site × Site), J.card ≤ 8 ∧
        ∀ x, B x ↔ ∃ b ∈ J, ∀ i, b.1 i ≤ x i ∧ x i ≤ b.2 i) ∧
      ∀ s M : ℕ, 1 ≤ s → R ≤ M * s →
        ∃ I : Finset Site, I.card ≤ 6 * (16 * M + 1) + 2 ∧
          (∀ c ∈ I, B c) ∧ ∀ x, B x → ∃ c ∈ I, x ∈ closedCube c s := by
  have hband : ∀ x, x ∈ bandSet z t → x ∈ closedCube z (8 * R) := fun _ hx =>
    AppA1Local261GProof.closedCube_mono z (by omega : 6 * t ≤ 8 * R) (Finset.sdiff_subset hx)
  obtain ⟨A, hA, hsub, ⟨J, hJ, hbox⟩, hcov⟩ :=
    (reach_band_pos (by omega) hu).exists_tube hband
  refine ⟨fun x => Trunk z m R x ∨ A x, fun _ hx => .inl hx,
    fun x hx => hx.elim Or.inr (fun h => .inl (hsub x h)),
    hA.mono_allowed (fun _ hx => .inr hx), ?_, ?_⟩
  · let b : Site × Site := (z + ![4 * (m : ℤ), 0, 0], z + ![4 * (R : ℤ), 0, 0])
    refine ⟨insert b J, (Finset.card_insert_le _ _).trans (by omega), fun x => ?_⟩
    rw [Finset.exists_mem_insert, ← hbox x]
    exact or_congr trunk_iff_box Iff.rfl
  · intro s M hs hM
    obtain ⟨I, hI, hmem, hcover⟩ := hcov s M hs hM
    obtain ⟨K, hK, htr, hcover'⟩ := trunk_cover (z := z) (by omega : m ≤ R) hs hM
    refine ⟨K ∪ I, (Finset.card_union_le _ _).trans (by omega), ?_, ?_⟩
    · intro c hc
      exact (Finset.mem_union.mp hc).imp (htr c) (hmem c)
    · rintro x (hx | hx)
      · obtain ⟨c, hc, hxc⟩ := hcover' x hx
        exact ⟨c, Finset.mem_union_left _ hc, hxc⟩
      · obtain ⟨c, hc, hxc⟩ := hcover x hx
        exact ⟨c, Finset.mem_union_right _ hc, hxc⟩

end IsingOrderedGap.AppAB4
