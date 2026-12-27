-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppAB4

/-! Rectilinear routes for the reserved tubes in Appendix A.
Moving coordinate 1 out to the nearer face of the outer cube preserves
both the band and avoidance of a thickened first axis. On that face we
can change coordinate 0 freely before clearing the transverse coordinates. -/

/-- A closed lattice segment parallel to axis `i`, including both endpoints. -/
structure AxisSegment (allowed : Site → Prop) (i : Fin 3) (u v : Site) : Prop where
  fixed : ∀ j, j ≠ i → u j = v j
  inside : ∀ x : Site, (∀ j, j ≠ i → x j = u j) → x i ∈ Set.uIcc (u i) (v i) → allowed x

/-- A route using at most `n` segments. A stationary route uses no budget. -/
inductive Reach (allowed : Site → Prop) : ℕ → Site → Site → Prop
  | refl {n : ℕ} {u : Site} : allowed u → Reach allowed n u u
  | cons {n : ℕ} {u v x : Site} {i : Fin 3} :
      AxisSegment allowed i u v → Reach allowed n v x → Reach allowed (n + 1) u x

variable {allowed other : Site → Prop} {i : Fin 3} {u v x z : Site} {n k m : ℕ}

lemma AxisSegment.source (h : AxisSegment allowed i u v) : allowed u :=
  h.inside u (fun _ _ => rfl) Set.left_mem_uIcc

lemma AxisSegment.symm (h : AxisSegment allowed i u v) : AxisSegment allowed i v u := by
  refine ⟨fun j hj => (h.fixed j hj).symm, fun y hy ht => ?_⟩
  rw [Set.uIcc_comm] at ht
  exact h.inside y (fun j hj => (hy j hj).trans (h.fixed j hj).symm) ht

lemma AxisSegment.target (h : AxisSegment allowed i u v) : allowed v :=
  h.symm.source

lemma AxisSegment.update (h : AxisSegment allowed i u v) {t : ℤ}
    (ht : t ∈ Set.uIcc (u i) (v i)) : allowed (Function.update u i t) := by
  apply h.inside
  · exact fun j hj => Function.update_of_ne hj _ _
  · simpa only [Function.update_self] using ht

lemma Reach.single (h : AxisSegment allowed i u v) : Reach allowed 1 u v :=
  .cons h (.refl h.target)

lemma Reach.mono (h : Reach allowed n u v) (hn : n ≤ k) : Reach allowed k u v := by
  induction h generalizing k with
  | refl hu => exact .refl hu
  | cons h _ ih =>
    cases k with
    | zero => omega
    | succ k => exact .cons h (ih (by omega))

lemma Reach.mono_allowed (h : Reach allowed n u v) (hsub : ∀ y, allowed y → other y) :
    Reach other n u v := by
  induction h with
  | refl hu => exact .refl (hsub _ hu)
  | cons h _ ih =>
    exact .cons ⟨h.fixed, fun y hy ht => hsub y (h.inside y hy ht)⟩ ih

lemma Reach.trans (h : Reach allowed n u v) (h' : Reach allowed k v x) :
    Reach allowed (n + k) u x := by
  induction h with
  | refl => exact h'.mono (by omega)
  | cons h _ ih =>
    rw [Nat.succ_add]
    exact .cons h (ih h')

lemma Reach.symm (h : Reach allowed n u v) : Reach allowed n v u := by
  induction h with
  | refl hu => exact .refl hu
  | cons h _ ih => exact ih.trans (.single h.symm)

/-- The transverse square of radius `w` over first coordinates in `s`. -/
def AxisTube (z : Site) (w : ℤ) (s : Set ℤ) (x : Site) : Prop :=
  x 0 ∈ s ∧ |x 1 - z 1| ≤ w ∧ |x 2 - z 2| ≤ w

/-- The closed thickened positive first-axis ray based at `z`. -/
def ThickPosRay (z : Site) (w : ℤ) : Site → Prop :=
  AxisTube z w (Set.Ici (z 0))

private lemma rail_band_iff :
    u ∈ bandSet z m ↔
      |u 0 - z 0| ≤ 6 * (m : ℤ) ∧ |u 1 - z 1| ≤ 6 * (m : ℤ) ∧
      |u 2 - z 2| ≤ 6 * (m : ℤ) ∧
      (2 * (m : ℤ) ≤ |u 0 - z 0| ∨ 2 * (m : ℤ) ≤ |u 1 - z 1| ∨
        2 * (m : ℤ) ≤ |u 2 - z 2|) := by
  have hfin (P : Fin 3 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
    refine ⟨fun h => ⟨h 0, h 1, h 2⟩, ?_⟩
    rintro ⟨h0, h1, h2⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  simp only [bandSet, Finset.mem_sdiff, closedCube, openCube, Fintype.mem_piFinset,
    Finset.mem_Icc, Finset.mem_Ioo, hfin, abs_le, le_abs]
  omega

private lemma rail_between {a b c r t : ℤ} (ha : |a - c| ≤ r) (hb : |b - c| ≤ r)
    (ht : t ∈ Set.uIcc a b) : |t - c| ≤ r := by
  change min a b ≤ t ∧ t ≤ max a b at ht
  rw [abs_le] at ha hb ⊢
  omega

private lemma rail_face {c y r : ℤ} (hy : |y - c| ≤ r) :
    ∃ b : ℤ, |b - c| = r ∧ ∀ t ∈ Set.uIcc y b, |y - c| ≤ |t - c| := by
  let b := if c ≤ y then c + r else c - r
  have hb : (c ≤ y ∧ b = c + r) ∨ (y ≤ c ∧ b = c - r) := by
    unfold b
    split <;> omega
  refine ⟨b, ?_, ?_⟩
  · simp only [Int.abs_eq_natAbs] at hy ⊢
    omega
  · intro t ht
    change min y b ≤ t ∧ t ≤ max y b at ht
    simp only [Int.abs_eq_natAbs] at hy ⊢
    omega

/-- Reach either side of the first axis in four segments. The forbidden
first coordinates `s` may, for instance, form either closed half-line.
Only the final first coordinate needs to lie outside `s`. -/
theorem reach_band_axis_avoiding {w a : ℤ} {s : Set ℤ}
    (hu : u ∈ bandSet z m) (havoid : ¬ AxisTube z w s u) (hw : w < 6 * (m : ℤ))
    (ha : 2 * (m : ℤ) ≤ |a|) (ha' : |a| ≤ 6 * (m : ℤ)) (hs : z 0 + a ∉ s) :
    Reach (fun y => y ∈ bandSet z m ∧ ¬ AxisTube z w s y) 4 u (z + ![a, 0, 0]) := by
  obtain ⟨h0, h1, h2, hlarge⟩ := rail_band_iff.mp hu
  obtain ⟨b, hb, hout⟩ := rail_face h1
  let p : Site := ![u 0, b, u 2]
  let q : Site := ![z 0 + a, b, u 2]
  let r : Site := ![z 0 + a, z 1, u 2]
  have hend : z + ![a, 0, 0] = ![z 0 + a, z 1, z 2] := by
    funext j
    fin_cases j <;> simp
  have ha0 : |z 0 + a - z 0| = |a| := by rw [add_sub_cancel_left]
  have hz (j : Fin 3) : |z j - z j| ≤ 6 * (m : ℤ) := by simp
  have hclear (y : Site) (hy : y 0 = z 0 + a)
      (hy1 : |y 1 - z 1| ≤ 6 * (m : ℤ)) (hy2 : |y 2 - z 2| ≤ 6 * (m : ℤ)) :
      y ∈ bandSet z m ∧ ¬ AxisTube z w s y := by
    simp only [rail_band_iff, AxisTube, hy, ha0]
    exact ⟨⟨ha', hy1, hy2, Or.inl ha⟩, fun h => hs h.1⟩
  rw [hend]
  refine Reach.cons (i := 1) (v := p) ⟨?_, ?_⟩
    (Reach.cons (i := 0) (v := q) ⟨?_, ?_⟩
      (Reach.cons (i := 1) (v := r) ⟨?_, ?_⟩ (Reach.single (i := 2) ⟨?_, ?_⟩)))
  · intro j hj
    fin_cases j <;> first | rfl | exact (hj rfl).elim
  · -- Outward motion cannot enter the inner cube or the forbidden tube.
    intro y hy ht
    have hinc := hout (y 1) ht
    simp only [rail_band_iff, AxisTube, hy 0 (by decide), hy 2 (by decide)]
    refine ⟨⟨h0, rail_between h1 hb.le ht, h2, ?_⟩, ?_⟩
    · exact hlarge.imp_right fun h => h.imp_left fun h' => h'.trans hinc
    · exact fun h => havoid ⟨h.1, hinc.trans h.2.1, h.2.2⟩
  · intro j hj
    fin_cases j <;> first | rfl | exact (hj rfl).elim
  · -- On the outer face the first coordinate can move through the whole cube.
    intro y hy ht
    have hy1 : y 1 = b := hy 1 (by decide)
    have hy2 : y 2 = u 2 := hy 2 (by decide)
    simp only [rail_band_iff, AxisTube, hy1, hy2, hb]
    exact ⟨⟨rail_between h0 (ha0.trans_le ha') ht, le_rfl, h2,
      Or.inr (Or.inl (by omega))⟩, fun h => hw.not_ge h.2.1⟩
  · intro j hj
    fin_cases j <;> first | rfl | exact (hj rfl).elim
  · intro y hy ht
    exact hclear y (hy 0 (by decide)) (rail_between hb.le (hz 1) ht)
      (by rw [hy 2 (by decide)]; exact h2)
  · intro j hj
    fin_cases j <;> first | rfl | exact (hj rfl).elim
  · intro y hy ht
    exact hclear y (hy 0 (by decide)) (by rw [hy 1 (by decide)]; exact hz 1)
      (rail_between h2 (hz 2) ht)

/-- With no reserved ray, either sign of the axial displacement is available. -/
theorem reach_band_axis {a : ℤ} (hm : 1 ≤ m) (hu : u ∈ bandSet z m)
    (ha : 2 * (m : ℤ) ≤ |a|) (ha' : |a| ≤ 6 * (m : ℤ)) :
    Reach (fun y => y ∈ bandSet z m) 4 u (z + ![a, 0, 0]) := by
  have h := reach_band_axis_avoiding (s := ∅) (w := 0) hu
    (by simp [AxisTube]) (by omega) ha ha' (by simp)
  exact h.mono_allowed fun _ hy => hy.1

/-- Route the first tip to the positive axial point. -/
theorem reach_band_pos (hm : 1 ≤ m) (hu : u ∈ bandSet z m) :
    Reach (fun y => y ∈ bandSet z m) 5 u (z + ![4 * (m : ℤ), 0, 0]) := by
  apply Reach.mono (n := 4) _ (by decide)
  apply reach_band_axis hm hu <;> rw [abs_of_nonneg (by omega)] <;> omega

/-- Route the second tip to the negative axial point, avoiding the entire
thickened positive ray, including its boundary. -/
theorem reach_band_neg_avoiding {w : ℤ} (hm : 1 ≤ m) (hw : w < (m : ℤ))
    (hv : v ∈ bandSet z m) (havoid : ¬ ThickPosRay z w v) :
    Reach (fun y => y ∈ bandSet z m ∧ ¬ ThickPosRay z w y) 6 v
      (z + ![-4 * (m : ℤ), 0, 0]) := by
  apply Reach.mono (n := 4) _ (by decide)
  refine reach_band_axis_avoiding (s := Set.Ici (z 0)) hv havoid (by omega) ?_ ?_ ?_
  · rw [abs_of_nonpos (by omega)]
    omega
  · rw [abs_of_nonpos (by omega)]
    omega
  · rw [Set.mem_Ici]
    omega

end IsingOrderedGap.AppAB4
