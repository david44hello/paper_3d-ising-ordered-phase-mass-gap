-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_B10Joint
public import IsingOrderedGap.Proofs.AppB_B10Trace
public import IsingOrderedGap.Proofs.AppB_B10Pass
public import IsingOrderedGap.Proofs.AppB_B10Transfer

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppBB10

open IsingOrderedGap.AppBFull

/-- A finite box with marks 0,x and k stacks of K bands. -/
structure Stack (M k K : ℕ) where
  β : ℝ
  ρ : ℕ
  y : Fin k → Site
  x : Site
  h0 : (0 : Site) ∈ cube M
  hx : x ∈ cube M

abbrev Band (k K : ℕ) := Fin k × Fin K

noncomputable section
namespace Stack

variable {M k K : ℕ} (s : Stack M k K)

def radius (j : Band k K) : ℕ := 2 ^ (18 * (j.2.val + 2)) * s.ρ

def band (j : Band k K) : Finset Site := bandSet (s.y j.1) (s.radius j)

def U (j : Band k K) : ℝ := (s.radius j : ℝ) ^ 3 * criticalA (s.radius j)

def F := boxSubFiniteGraph M (fun _ => max s.β 0) (fun _ => le_max_right _ _)

def energy (R : Finset Site) : ℝ :=
  let f : cube M → ℝ := fun z => if z.val ∈ R then 1 else 0
  s.F.pairMeasure f f

def visit (C : Finset Site) : Prop :=
  ∀ i : Fin k, (C ∩ closedCube (s.y i) s.ρ).Nonempty

def localSet (R : ℕ) (D : Finset Site) (j : Band k K) : Finset Site :=
  D ∩ closedCube (s.y j.1) (R * s.radius j)

def lowAt (R : ℕ) (ε : ℝ) (D : Finset Site) (j : Band k K) : Prop :=
  ∀ π : Site → ℝ, (∀ z, 0 ≤ π z) →
    (∀ z, z ∉ s.localSet R D j → π z = 0) →
    (∑ z ∈ s.localSet R D j, π z = 1) →
    criticalA (s.radius j) / ε ≤ s.F.pairMeasure (fun w => π w.1) (fun w => π w.1)

def deficient (R : ℕ) (ε : ℝ) (D : Finset Site) : Prop :=
  ∀ i : Fin k, (D ∩ closedCube (s.y i) s.ρ).Nonempty ∧
    ∀ j : Fin K, s.lowAt R ε D (i,j)

def P := singleCurrentCompWeight s.β M s.h0 s.hx
def W := pairWeight s.β M s.h0 s.hx
def joint := jointWeight s.β M s.h0 s.hx

lemma W_nonneg (C : Finset Site) : 0 ≤ s.W C := by
  rw [W, ← jointWeight_sum_left]
  exact Finset.sum_nonneg fun D _ => jointWeight_nonneg _ _ _ _ D C

def volFail (a : ℝ) (C : Finset Site) : Finset (Band k K) :=
  Finset.univ.filter fun j => ((C ∩ s.band j).card : ℝ) < a * s.U j

def potFail (H : ℝ) (C : Finset Site) : Finset (Band k K) :=
  Finset.univ.filter fun j =>
    let R := C ∩ s.band j
    (R.card : ℝ) * H * (criticalA (s.radius j) * s.U j) < s.energy R

/-- The low and high potential tests on a single band. The set high can
depend on the first-current component. The estimate counts *all* second
currents, so no visit event enters this local test. -/
def ViewerTest (j : Band k K) (D : Finset Site) (a ε H : ℝ) : Prop :=
  ∃ (high : Finset Site) (q : Site → ℝ) (b cap L : ℝ),
    0 ≤ cap ∧ cap ≤ ε / criticalA (s.radius j) ∧ 4 * L ^ 2 * H * ε ≤ a ∧
    (∀ R : Finset Site, R ⊆ s.band j →
      ((R ∩ high).card : ℝ) ^ 2 ≤ L ^ 2 * s.energy R * cap) ∧
    (∀ z ∈ s.band j \ high,
      (∑ C ∈ (cube M).powerset, if z ∈ C then s.joint D C else 0) ≤ s.P D * (q z + b)) ∧
    (∑ z ∈ s.band j \ high, q z) + ((s.band j \ high).card : ℝ) * b ≤ a * s.U j / 16

lemma pass_row (j : Band k K) (D : Finset Site) {a ε H : ℝ} (ha : 0 < a)
    (he : 0 < ε) (hH : 0 < H) (hA : 0 < criticalA (s.radius j)) (hU : 0 < s.U j)
    (h : s.ViewerTest j D a ε H) :
    (∑ C ∈ (cube M).powerset,
      if j ∉ s.volFail a C ∧ j ∉ s.potFail H C then s.joint D C else 0) ≤ s.P D / 8 := by
  obtain ⟨high,q,b,cap,L,hcap,hce,hsmall,hhigh,hsite,hq⟩ := h
  have hlow := low_count_bound (cube M).powerset (s.band j) high id (s.joint D) q
    (s.P D) (a * s.U j / 16) b (singleCurrentCompWeight_nonneg _ _ _ _ D) hsite hq
  have hpass := band_pass (cube M).powerset (s.band j) high id (s.joint D) s.energy
    (s.P D) (criticalA (s.radius j)) (s.U j) a H cap L ε
    (fun C _ => jointWeight_nonneg _ _ _ _ D C) hA hU ha hH hcap he hsmall hce hhigh hlow
  simpa only [volFail, potFail, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, id_eq]
    using hpass

/-- Single-current deficiency is controlled by the two exceptional sets.
The sites witnessing the k cube visits can change with D. -/
theorem transfer (R : ℕ) (ε a H B : ℝ) (hk : 1 ≤ k) (hK : 1 ≤ K)
    (hρ : 1 ≤ s.ρ) (ha : 0 < a) (he : 0 < ε) (hH : 0 < H)
    (hA : ∀ m : ℕ, 0 < criticalA m)
    (hview : ∀ D ∈ (cube M).powerset, ∀ j, s.lowAt R ε D j → s.ViewerTest j D a ε H)
    (hvol : (∑ C ∈ (cube M).powerset,
        if s.visit C ∧ k * K ≤ 8 * (s.volFail a C).card then s.W C else 0) ≤
      Real.exp (-((B + 2) * ((k * K : ℕ) : ℝ))))
    (hpot : (∑ C ∈ (cube M).powerset,
        if k * K ≤ 8 * (s.potFail H C).card then s.W C else 0) ≤
      Real.exp (-((B + 2) * ((k * K : ℕ) : ℝ)))) :
    (∑ D ∈ (cube M).powerset.filter (s.deficient R ε), s.P D) ≤
      (4 / 3 : ℝ) * Real.exp (-(B * ((k * K : ℕ) : ℝ))) := by
  have hn : Fintype.card (Band k K) = k * K := by simp [Band]
  have hpos : 1 ≤ Fintype.card (Band k K) := hn.symm ▸ Nat.mul_pos hk hK
  have hvisit : ∀ D ∈ (cube M).powerset, s.deficient R ε D →
      ∀ C ∈ (cube M).powerset, 0 < s.joint D C → s.visit C := by
    intro D _ hD C _ hj i
    obtain ⟨z,hz⟩ := (hD i).1
    obtain ⟨hzD,hzy⟩ := Finset.mem_inter.mp hz
    exact ⟨z, Finset.mem_inter.mpr ⟨jointWeight_subset _ _ _ _ D C hj hzD,hzy⟩⟩
  have hpass : ∀ D ∈ (cube M).powerset, s.deficient R ε D → ∀ j : Band k K,
      (∑ C ∈ (cube M).powerset, if j ∉ s.volFail a C ∧ j ∉ s.potFail H C
        then s.joint D C else 0) ≤ s.P D / 8 := by
    intro D hd hD j
    have hr : 0 < s.radius j := Nat.mul_pos (by positivity) hρ
    have hU : 0 < s.U j := mul_pos (by positivity) (hA _)
    exact s.pass_row j D ha he hH (hA _) hU (hview D hd j ((hD j.1).2 j.2))
  have h := single_transfer (cube M).powerset s.P s.W s.joint (s.deficient R ε) s.visit
    (s.volFail a) (s.potFail H) B hpos (fun D _ C _ => jointWeight_nonneg _ _ _ _ D C)
    (fun D _ => jointWeight_sum_right _ _ _ _ D) (fun C _ => jointWeight_sum_left _ _ _ _ C)
    hvisit hpass (by simpa only [hn] using hvol) (by simpa only [hn] using hpot)
  simpa only [hn] using h

end Stack
end

end IsingOrderedGap.AppBB10
