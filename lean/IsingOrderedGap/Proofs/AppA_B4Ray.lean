-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_B4Rails
import all IsingOrderedGap.Proofs.AppB_Full

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppAB4

open AppBFull

/-! Two routes between pairs of bands. The middle pair of bands lies
between the two end bands of the positive route. Only the positive axial
segment can come close to that pair, so the negative route avoids its
thickened ray throughout. -/

/-- The two end bands joined along the positive first axis. -/
def PosRoute (z : Site) (m R : ℕ) (x : Site) : Prop :=
  x ∈ bandSet z m ∨ x ∈ bandSet z R ∨
    ∃ a : ℤ, 4 * (m : ℤ) ≤ a ∧ a ≤ 4 * (R : ℤ) ∧ x = z + ![a, 0, 0]

/-- The middle bands joined along the negative first axis, with the
closed thickened positive ray removed from the whole route. -/
def NegRoute (z : Site) (n N : ℕ) (w : ℤ) (y : Site) : Prop :=
  (y ∈ bandSet z n ∨ y ∈ bandSet z N ∨
    ∃ a : ℤ, -4 * (N : ℤ) ≤ a ∧ a ≤ -4 * (n : ℤ) ∧ y = z + ![a, 0, 0]) ∧
    ¬ ThickPosRay z w y

variable {z x y u u' v v' : Site} {m n N R : ℕ} {w : ℤ}

private lemma ray_supDist (z : Site) (a : ℤ) :
    supDist (z + ![a, 0, 0]) z = a.natAbs := by
  rw [supDist, add_sub_cancel_left]
  refine le_antisymm ((supNorm_le_iff' _ _).mpr ?_) (natAbs_le_supNorm' ![a, 0, 0] 0)
  intro i
  fin_cases i <;> simp

theorem PosRoute.bounds (hx : PosRoute z m R x) (hmR : m ≤ R) :
    2 * m ≤ supDist x z ∧ supDist x z ≤ 6 * R := by
  rcases hx with hx | hx | ⟨a, ha, ha', rfl⟩
  · have := mem_bandSet_supDist hx
    omega
  · have := mem_bandSet_supDist hx
    omega
  · rw [ray_supDist]
    omega

theorem NegRoute.bounds (hy : NegRoute z n N w y) (hnN : n ≤ N) :
    2 * n ≤ supDist y z ∧ supDist y z ≤ 6 * N := by
  rcases hy.1 with hy | hy | ⟨a, ha, ha', rfl⟩
  · have := mem_bandSet_supDist hy
    omega
  · have := mem_bandSet_supDist hy
    omega
  · rw [ray_supDist]
    omega

/-- Between the end bands the first route is confined to its axial segment. -/
theorem PosRoute.axis (hx : PosRoute z m R x) (hin : 6 * m < supDist z x)
    (hout : supDist z x < 2 * R) :
    ∃ a : ℤ, 4 * (m : ℤ) ≤ a ∧ a ≤ 4 * (R : ℤ) ∧ x = z + ![a, 0, 0] := by
  rw [supDist_comm z x] at hin hout
  rcases hx with hx | hx | hx
  · exact (hin.not_ge (mem_bandSet_supDist hx).2).elim
  · exact (hout.not_ge (mem_bandSet_supDist hx).1).elim
  · exact hx

/-- A cube centered far enough along the positive axis stays in the ray. -/
theorem thickPosRay_of_near_axis {a : ℤ} (ha : w ≤ a)
    (h : (supDist (z + ![a, 0, 0]) y : ℤ) ≤ w) : ThickPosRay z w y := by
  have hcoord (i : Fin 3) : (((z + ![a, 0, 0]) i - y i).natAbs : ℤ) ≤ w :=
    le_trans (Int.ofNat_le.mpr (natAbs_le_supNorm' ((z + ![a, 0, 0]) - y) i)) h
  have h0 := hcoord 0
  have h1 := hcoord 1
  have h2 := hcoord 2
  simp [abs_le] at h0 h1 h2
  simp only [ThickPosRay, AxisTube, Set.mem_Ici, abs_le]
  omega

/-- The radial gaps separate the end bands from every point of the
second route. In the remaining region ray avoidance gives the gap. -/
theorem PosRoute.separated_int (hx : PosRoute z m R x) (hy : NegRoute z n N w y)
    (hmn : 16 * m ≤ n) (hnN : n ≤ N) (hNR : 16 * N ≤ R) (hw : w ≤ (m : ℤ)) :
    w ≤ (supDist x y : ℤ) := by
  by_contra! hnear
  have hyb := hy.bounds hnN
  have h₁ := supDist_triangle y x z
  have h₂ := supDist_triangle z y x
  rw [supDist_comm y x, supDist_comm x z] at h₁
  rw [supDist_comm z y, supDist_comm y x] at h₂
  obtain ⟨a, ha, _, rfl⟩ := hx.axis (by omega) (by omega)
  exact hy.2 (thickPosRay_of_near_axis (by omega) hnear.le)

theorem PosRoute.separated {d : ℕ} (hx : PosRoute z m R x) (hy : NegRoute z n N d y)
    (hmn : 16 * m ≤ n) (hnN : n ≤ N) (hNR : 16 * N ≤ R) (hd : d ≤ m) :
    d ≤ supDist x y :=
  Int.ofNat_le.mp (hx.separated_int hy hmn hnN hNR (Int.ofNat_le.mpr hd))

private lemma ray_segment {A : Site → Prop} {a b : ℤ}
    (h : ∀ t ∈ Set.uIcc a b, A (z + ![t, 0, 0])) :
    AxisSegment A 0 (z + ![a, 0, 0]) (z + ![b, 0, 0]) := by
  refine ⟨?_, ?_⟩
  · intro j hj
    fin_cases j <;> first | rfl | exact (hj rfl).elim
  · intro p hp ht
    change min (z 0 + a) (z 0 + b) ≤ p 0 ∧ p 0 ≤ max (z 0 + a) (z 0 + b) at ht
    have he : p = z + ![p 0 - z 0, 0, 0] := by
      funext j
      fin_cases j
      · change p 0 = z 0 + (p 0 - z 0)
        omega
      · exact hp 1 (by decide)
      · exact hp 2 (by decide)
    rw [he]
    apply h
    change min a b ≤ p 0 - z 0 ∧ p 0 - z 0 ≤ max a b
    omega

/-- Join the two five-segment band paths with one positive axial segment. -/
theorem reach_posRoute (hm : 1 ≤ m) (hmR : m ≤ R)
    (hu : u ∈ bandSet z m) (hu' : u' ∈ bandSet z R) :
    Reach (PosRoute z m R) 11 u u' := by
  have hin := (reach_band_pos hm hu).mono_allowed (other := PosRoute z m R)
    fun _ h => Or.inl h
  have hout := (reach_band_pos (hm.trans hmR) hu').mono_allowed (other := PosRoute z m R)
    fun _ h => Or.inr (Or.inl h)
  have haxis : AxisSegment (PosRoute z m R) 0
      (z + ![4 * (m : ℤ), 0, 0]) (z + ![4 * (R : ℤ), 0, 0]) := by
    apply ray_segment
    intro t ht
    rw [Set.uIcc_of_le (by omega)] at ht
    exact Or.inr (Or.inr ⟨t, ht.1, ht.2, rfl⟩)
  exact (hin.trans (.single haxis)).trans hout.symm

/-- Both band paths and the entire negative segment avoid the reserved ray. -/
theorem reach_negRoute (hn : 1 ≤ n) (hnN : n ≤ N) (hw : w < (n : ℤ))
    (hv : v ∈ bandSet z n) (hv' : v' ∈ bandSet z N)
    (ha : ¬ ThickPosRay z w v) (ha' : ¬ ThickPosRay z w v') :
    Reach (NegRoute z n N w) 13 v v' := by
  have hin := (reach_band_neg_avoiding hn hw hv ha).mono_allowed (other := NegRoute z n N w)
    fun _ h => ⟨Or.inl h.1, h.2⟩
  have hout := (reach_band_neg_avoiding (hn.trans hnN) (by omega : w < (N : ℤ)) hv' ha').mono_allowed
    (other := NegRoute z n N w) fun _ h => ⟨Or.inr (Or.inl h.1), h.2⟩
  have haxis : AxisSegment (NegRoute z n N w) 0
      (z + ![-4 * (n : ℤ), 0, 0]) (z + ![-4 * (N : ℤ), 0, 0]) := by
    apply ray_segment
    intro t ht
    rw [Set.uIcc_of_ge (by omega)] at ht
    refine ⟨Or.inr (Or.inr ⟨t, ht.1, ht.2, rfl⟩), fun h => ?_⟩
    have h0 : z 0 ≤ z 0 + t := h.1
    have := ht.2
    omega
  exact (hin.trans (.single haxis)).trans hout.symm

end IsingOrderedGap.AppAB4
