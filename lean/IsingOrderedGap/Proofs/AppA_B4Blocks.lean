-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_B4Multi
import all IsingOrderedGap.Proofs.AppA_B4Confined
import IsingOrderedGap.Proofs.AppA2_ChiTools

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppAB4

open Finset
open AppAFull (embeddedFinset mem_embeddedFinset isHomogeneousInCube_mono)
open AppA1Local261GProof (closedCube_mono)
open AppA2OrderPropA14 (mem_closedCube_iff_supDist supDist_triangle supDist_symm)

/-! Geometry for the several-set visit estimate. A tube with end scales
    m and R uses a block of radius m. Only sites in the homogeneous
    cube are compared through the embedding. -/

variable {V : Type} [Fintype V] [DecidableEq V]
variable {F : FiniteGraph V} {ι : Site → Option V} {β : ℝ}
variable {z x x' : Site} {m₀ r m R m' R' : ℕ} {k l : V}

omit [Fintype V] in
lemma within_iff_mem : Within ι z m k ↔ k ∈ embeddedFinset ι (closedCube z m) :=
  (mem_embeddedFinset _ _ _).symm

/-- The outer mark may be any graph vertex outside the quarter cube. -/
lemma block_source_mem (hk : Within ι z m₀ k) (hl : ¬ Within ι z (r / 4) l) :
    k ∈ embeddedFinset ι (closedCube z (2 * m₀)) ∧
    l ∈ univ \ embeddedFinset ι (closedCube z (r / 20)) :=
  ⟨within_iff_mem.mp (within_mono (by omega) hk),
    mem_sdiff.mpr ⟨mem_univ _, fun h => hl (within_mono (by omega) (within_iff_mem.mpr h))⟩⟩

/-- The near source lies strictly inside the cube whose complement
    forms the outer source region. All its bonds stay in that cube. -/
theorem block_source_separation (hf : IsHomogeneousInCube F ι β z (20 * r))
    (hm₀ : 1 ≤ m₀) (hr : 200 * m₀ ≤ r) :
    Disjoint (embeddedFinset ι (closedCube z (2 * m₀)))
      (univ \ embeddedFinset ι (closedCube z (r / 20))) ∧
    ∀ a ∈ embeddedFinset ι (closedCube z (2 * m₀)),
      ∀ b ∈ univ \ embeddedFinset ι (closedCube z (r / 20)), F.J a b = 0 := by
  constructor
  · exact Finset.disjoint_left.mpr fun _ ha hb =>
      (mem_sdiff.mp hb).2 (within_iff_mem.mp (within_mono (by omega) (within_iff_mem.mpr ha)))
  · intro a ha b hb
    obtain ⟨q, hq, he⟩ := within_iff_mem.mpr ha
    have hqz := (mem_closedCube_iff_supDist _ _ _).mp hq
    have hlocal := isHomogeneousInCube_mono (show 1 ≤ r / 20 by omega)
      (closedCube_mono z (by omega)) hf
    rw [hlocal.interior_bonds q (by omega) a he b]
    exact ite_eq_right fun ⟨y, hy, he', _⟩ =>
      (mem_sdiff.mp hb).2 (within_iff_mem.mp ⟨y, hy, he'⟩)

/-- The center bounds are those of either route between the end bands. -/
structure TubeBlock (z : Site) (m₀ r m R : ℕ) (x : Site) : Prop where
  inner : 4 * m₀ ≤ m
  ordered : m ≤ R
  outer : 200 * R ≤ r
  center : 2 * m ≤ supDist x z ∧ supDist x z ≤ 6 * R

theorem TubeBlock.hom (h : TubeBlock z m₀ r m R x)
    (hf : IsHomogeneousInCube F ι β z (20 * r)) (hm₀ : 1 ≤ m₀) :
    IsHomogeneousInCube F ι β x (20 * m) := by
  obtain ⟨hi, hmR, ho, _, hx⟩ := h
  refine isHomogeneousInCube_mono (by omega) ?_ hf
  intro y hy
  have hyx := (mem_closedCube_iff_supDist _ _ _).mp hy
  have := supDist_triangle y x z
  exact (mem_closedCube_iff_supDist _ _ _).mpr (by omega)

/-- The whole block lies between radii m and 7R. Any representation
    of a block vertex at smaller radius would violate local injectivity. -/
theorem TubeBlock.annulus (h : TubeBlock z m₀ r m R x)
    (hf : IsHomogeneousInCube F ι β z (20 * r)) {v : V}
    (hv : v ∈ embeddedFinset ι (closedCube x m)) :
    Within ι z (7 * R) v ∧ ∀ d < m, ¬ Within ι z d v := by
  obtain ⟨_, hmR, ho, hlo, hhi⟩ := h
  obtain ⟨y, hy, he⟩ := within_iff_mem.mpr hv
  have hyx := (mem_closedCube_iff_supDist _ _ _).mp hy
  have hupper := supDist_triangle y x z
  have hyz : y ∈ closedCube z (7 * R) := (mem_closedCube_iff_supDist _ _ _).mpr (by omega)
  refine ⟨⟨y, hyz, he⟩, ?_⟩
  rintro d hd ⟨q, hq, he'⟩
  have heq := hf.emb_inj y (closedCube_mono z (by omega) hyz)
    q (closedCube_mono z (by omega) hq) (he.trans he'.symm)
  subst q
  have hsmall := (mem_closedCube_iff_supDist _ _ _).mp hq
  have hlower := supDist_triangle x y z
  rw [supDist_symm x y] at hlower
  omega

theorem TubeBlock.disjoint_sources (h : TubeBlock z m₀ r m R x)
    (hf : IsHomogeneousInCube F ι β z (20 * r)) (hm₀ : 1 ≤ m₀) :
    Disjoint (embeddedFinset ι (closedCube x m))
      (embeddedFinset ι (closedCube z (2 * m₀)) ∪
        (univ \ embeddedFinset ι (closedCube z (r / 20)))) := by
  refine Finset.disjoint_left.mpr fun v hv hmem => ?_
  obtain ⟨hnear, hfar⟩ := h.annulus hf hv
  rcases mem_union.mp hmem with hn | ho
  · have := h.inner
    exact hfar (2 * m₀) (by omega) (within_iff_mem.mpr hn)
  · have := h.outer
    exact (mem_sdiff.mp ho).2 (within_iff_mem.mp (within_mono (by omega) hnear))

theorem TubeBlock.disjoint (h : TubeBlock z m₀ r m R x) (h' : TubeBlock z m₀ r m' R' x')
    (hf : IsHomogeneousInCube F ι β z (20 * r)) (hm₀ : 1 ≤ m₀) (hgap : 16 * R ≤ m') :
    Disjoint (embeddedFinset ι (closedCube x m)) (embeddedFinset ι (closedCube x' m')) := by
  refine Finset.disjoint_left.mpr fun v hv hv' => ?_
  have := h'.inner
  exact (h'.annulus hf hv').2 (7 * R) (by omega) (h.annulus hf hv).1

/-- Either radial ordering suffices, independently of the choice of
    centers on the two tubes. -/
theorem TubeBlock.disjoint_of_gap (h : TubeBlock z m₀ r m R x) (h' : TubeBlock z m₀ r m' R' x')
    (hf : IsHomogeneousInCube F ι β z (20 * r)) (hm₀ : 1 ≤ m₀)
    (hgap : 16 * R ≤ m' ∨ 16 * R' ≤ m) :
    Disjoint (embeddedFinset ι (closedCube x m)) (embeddedFinset ι (closedCube x' m')) :=
  hgap.elim (h.disjoint h' hf hm₀) fun hg => (h'.disjoint h hf hm₀ hg).symm

variable {I : Type} [Fintype I] [LinearOrder V] {H c C p : ℝ}

/-- Apply the several-set bound with one chosen patch per tube.
    The protected radius is the smaller end scale of each tube. -/
theorem CollapsedConnectBound.multi_blocks (h : CollapsedConnectBound.{0} β H c C p)
    (hf : IsHomogeneousInCube F ι β z (20 * r)) (hm₀ : 1 ≤ m₀) (hr : 200 * m₀ ≤ r)
    (hk : Within ι z m₀ k) (hl : ¬ Within ι z (r / 4) l)
    (S : Finset V) (x : I → Site) (m R b : I → ℕ)
    (hb : ∀ i, 1 ≤ b i ∧ b i < m i)
    (hblocks : ∀ i, TubeBlock z m₀ r (m i) (R i) (x i))
    (hscale : ∀ i, ((20 * m i : ℕ) : ℝ) ≤ H)
    (hgap : ∀ i j, i ≠ j → 16 * R i ≤ m j ∨ 16 * R j ≤ m i) :
    arm (AppBB10.activeW F) S k l (fun D => ∀ i,
      ¬ Disjoint D (embeddedFinset ι (closedCube (x i) (b i)))) ≤
      (∏ i, C * ((b i : ℝ) / m i) ^ p) * sources F
        (embeddedFinset ι (closedCube z (2 * m₀)))
        (univ \ embeddedFinset ι (closedCube z (r / 20))) k l := by
  obtain ⟨hk', hl'⟩ := block_source_mem hk hl
  obtain ⟨hno, hz⟩ := block_source_separation hf hm₀ hr
  exact h.multi F S _ _ k l hk' hl' hno hz ι x m b hb (fun i => (hblocks i).hom hf hm₀)
    hscale (fun i j hij => (hblocks i).disjoint_of_gap (hblocks j) hf hm₀ (hgap i j hij))
    (fun i => (hblocks i).disjoint_sources hf hm₀)

end IsingOrderedGap.AppAB4
