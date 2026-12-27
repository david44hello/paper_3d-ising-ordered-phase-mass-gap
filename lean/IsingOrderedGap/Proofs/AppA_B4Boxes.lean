-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_B4Surface

/-!
# Appendix B.4 — Boundary layers of unions of rectangular tubes

For the erasure estimate (LowTemp, lines 1385–1412), count the sites near
each face inside the band. The two transverse coordinates are bounded by
the band alone, so the estimate is uniform in every side length.
-/

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppAB4

/-- The cut between coordinates `c - 1` and `c` contributes at most `2*d`
sites per line parallel to axis `i`. -/
private def faceSlab (z : Site) (m d : ℕ) (i : Fin 3) (c : ℤ) : Finset Site :=
  Fintype.piFinset fun j : Fin 3 =>
    if j = i then Finset.Ico (c - (d : ℤ)) (c + (d : ℤ))
    else Finset.Icc (z j - ((6 * m : ℕ) : ℤ)) (z j + ((6 * m : ℕ) : ℤ))

private lemma card_faceSlab (z : Site) (m d : ℕ) (i : Fin 3) (c : ℤ) :
    (faceSlab z m d i c).card = (12 * m + 1) ^ 2 * (2 * d) := by
  have hthin : (Finset.Ico (c - (d : ℤ)) (c + (d : ℤ))).card = 2 * d := by
    rw [Int.card_Ico]; omega
  have hwide (x : ℤ) :
      (Finset.Icc (x - ((6 * m : ℕ) : ℤ)) (x + ((6 * m : ℕ) : ℤ))).card = 12 * m + 1 := by
    rw [Int.card_Icc]; omega
  rw [faceSlab, Fintype.card_piFinset]
  simp only [Fin.prod_univ_three, apply_ite Finset.card, hthin, hwide]
  fin_cases i <;> simp [sq, mul_assoc, mul_left_comm, mul_comm]

private lemma mem_faceSlab {z y : Site} {m d : ℕ} {i : Fin 3} {c : ℤ}
    (hy : y ∈ closedCube z (6 * m)) (hi : c - (d : ℤ) ≤ y i ∧ y i < c + (d : ℤ)) :
    y ∈ faceSlab z m d i c := by
  rw [faceSlab, Fintype.mem_piFinset]
  intro j
  split_ifs with hji
  · subst j
    exact Finset.mem_Ico.mpr hi
  · exact Fintype.mem_piFinset.mp hy j

private def boxSlabs (z : Site) (m d : ℕ) (a b : Site) : Finset Site :=
  Finset.univ.biUnion fun i : Fin 3 =>
    faceSlab z m d i (a i) ∪ faceSlab z m d i (b i + 1)

private lemma card_boxSlabs_le (z : Site) (m d : ℕ) (a b : Site) :
    (boxSlabs z m d a b).card ≤ 6 * ((12 * m + 1) ^ 2 * (2 * d)) := by
  unfold boxSlabs
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_sum fun i _ => Finset.card_union_le _ _).trans_eq ?_
  simp only [card_faceSlab, Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin]
  ring

private lemma coord_lt_of_near {y x : Site} {r : ℕ} (h : supDist y x < r) (i : Fin 3) :
    (y i - x i).natAbs < r :=
  lt_of_le_of_lt (Finset.le_sup (f := fun j : Fin 3 => (y j - x j).natAbs)
    (Finset.mem_univ i)) h

/-- A point inside a box and a point outside it straddle a cut in some
coordinate. Both are within `r - 1` lattice steps of `y` in that coordinate. -/
private lemma mem_boxSlabs_of_crossing {z y t q a b : Site} {m r : ℕ}
    (hy : y ∈ closedCube z (6 * m))
    (ht : ∀ i, a i ≤ t i ∧ t i ≤ b i) (hq : ¬ ∀ i, a i ≤ q i ∧ q i ≤ b i)
    (hyt : supDist y t < r) (hyq : supDist y q < r) :
    y ∈ boxSlabs z m (r - 1) a b := by
  obtain ⟨i, hi⟩ := not_forall.mp hq
  have hti := ht i
  have hti' := coord_lt_of_near hyt i
  have hqi' := coord_lt_of_near hyq i
  refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union.mpr ?_⟩
  by_cases h : q i < a i
  · exact Or.inl (mem_faceSlab hy (by omega))
  · exact Or.inr (mem_faceSlab hy (by omega))

variable {α : Type*} {s : Finset α} {z : Site} {m K : ℕ} {T : Site → Prop}

/-- The strict distance cutoff gives an empty layer at `r = 1`. For larger
radii the bound counts six slabs per box, allowing arbitrary overlaps. -/
theorem tubeBoundaryLayer_card_le_boxes_nat (a b : α → Site)
    (hT : ∀ x ∈ closedCube z (8 * m), T x ↔ ∃ k ∈ s, ∀ i, a k i ≤ x i ∧ x i ≤ b k i)
    {r : ℕ} (hrm : r ≤ 2 * m) :
    (tubeBoundaryLayer T z m r).card ≤ s.card * (6 * ((12 * m + 1) ^ 2 * (2 * (r - 1)))) := by
  have hsub : tubeBoundaryLayer T z m r ⊆ s.biUnion (fun k => boxSlabs z m (r - 1) (a k) (b k)) := by
    intro y hy
    obtain ⟨hyb, ⟨t, ht, hyt⟩, ⟨q, hq, hyq⟩⟩ := Finset.mem_filter.mp hy
    have hy6 := (Finset.mem_sdiff.mp hyb).1
    have hlocal (x : Site) (hx : supDist y x < r) : x ∈ closedCube z (8 * m) := by
      simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hy6 ⊢
      intro i
      have hi := hy6 i
      have hxi := coord_lt_of_near hx i
      omega
    obtain ⟨k, hk, htk⟩ := (hT t (hlocal t hyt)).mp ht
    have hqk : ¬ ∀ i, a k i ≤ q i ∧ q i ≤ b k i :=
      fun h => hq ((hT q (hlocal q hyq)).mpr ⟨k, hk, h⟩)
    exact Finset.mem_biUnion.mpr ⟨k, hk, mem_boxSlabs_of_crossing hy6 htk hqk hyt hyq⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum fun k _ => card_boxSlabs_le z m (r - 1) (a k) (b k)).trans_eq ?_
  rw [Finset.sum_const, smul_eq_mul]

/-- The surface hypothesis of `exists_protectedBandLoss_increment_bound`
with `s = 2028 * K` for a local union of at most `K` axis-aligned boxes.
Membership outside the cube of radius `8 * m` is unrestricted. -/
theorem tubeBoundaryLayer_card_le_of_boxes (a b : α → Site) (hs : s.card ≤ K)
    (hT : ∀ x ∈ closedCube z (8 * m), T x ↔ ∃ k ∈ s, ∀ i, a k i ≤ x i ∧ x i ≤ b k i)
    (hm : 1 ≤ m) (r : ℕ) (_hr : 1 ≤ r) (hrm : r ≤ 2 * m) :
    ((tubeBoundaryLayer T z m r).card : ℝ) ≤ (2028 * (K : ℝ)) * (m : ℝ) ^ 2 * r := by
  have h : (tubeBoundaryLayer T z m r).card ≤ 2028 * K * m ^ 2 * r := by
    calc
      _ ≤ _ := tubeBoundaryLayer_card_le_boxes_nat a b hT hrm
      _ ≤ K * (6 * ((13 * m) ^ 2 * (2 * r))) := by gcongr <;> omega
      _ = _ := by ring
  exact_mod_cast h

/-- Pull back the embedded image of a lattice tube. Injectivity is only
needed between sites in the local cube and sites of the original tube. -/
theorem tubeBoundaryLayer_card_le_of_embedded_boxes {V : Type*} [DecidableEq V]
    {ι : Site → Option V} {S : Finset Site} (a b : α → Site) (hs : s.card ≤ K)
    (hS : ∀ x ∈ closedCube z (8 * m), x ∈ S ↔ ∃ k ∈ s, ∀ i, a k i ≤ x i ∧ x i ≤ b k i)
    (hemb : ∀ x ∈ S, (ι x).isSome)
    (hinj : ∀ x ∈ closedCube z (8 * m), ∀ y ∈ S, ι x = ι y → x = y)
    (hm : 1 ≤ m) (r : ℕ) (hr : 1 ≤ r) (hrm : r ≤ 2 * m) :
    ((tubeBoundaryLayer (fun x => ∃ v ∈ AppAFull.embeddedFinset ι S, ι x = some v)
      z m r).card : ℝ) ≤ (2028 * (K : ℝ)) * (m : ℝ) ^ 2 * r := by
  refine tubeBoundaryLayer_card_le_of_boxes a b hs ?_ hm r hr hrm
  intro x hx
  rw [← hS x hx]
  constructor
  · rintro ⟨v, hv, hxv⟩
    obtain ⟨y, hy, hyv⟩ := (AppAFull.mem_embeddedFinset ι S v).mp hv
    exact (hinj x hx y hy (hxv.trans hyv.symm)).symm ▸ hy
  · intro hxS
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hemb x hxS)
    exact ⟨v, (AppAFull.mem_embeddedFinset ι S v).mpr ⟨x, hxS, hv⟩, hv⟩

end IsingOrderedGap.AppAB4
