-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_B4Boxes
public import IsingOrderedGap.Proofs.AppA_B4Cost

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppAB4

/-! A route thickened by a lattice cube. The box count controls the surface
loss at every band scale, while the sampled centers give a cover at scale
twice the tube radius. -/

def Thick (B : Site → Prop) (w : ℕ) (x : Site) : Prop :=
  ∃ y, B y ∧ x ∈ closedCube y w

variable {B : Site → Prop} {x z : Site} {k n R w : ℕ}

/-- Discard empty boxes before moving their faces. Clamping to the original
interval in each coordinate gives a route site witnessing the converse. -/
theorem thick_boxes (w : ℕ)
    (hbox : ∃ J : Finset (Site × Site), J.card ≤ k ∧
      ∀ x, B x ↔ ∃ b ∈ J, ∀ i, b.1 i ≤ x i ∧ x i ≤ b.2 i) :
    ∃ J : Finset (Site × Site), J.card ≤ k ∧
      ∀ x, Thick B w x ↔ ∃ b ∈ J, ∀ i, b.1 i ≤ x i ∧ x i ≤ b.2 i := by
  obtain ⟨J, hJ, hB⟩ := hbox
  let valid := J.filter fun b => ∀ i, b.1 i ≤ b.2 i
  let expand (b : Site × Site) : Site × Site :=
    (fun i => b.1 i - (w : ℤ), fun i => b.2 i + (w : ℤ))
  refine ⟨valid.image expand, Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hJ),
    fun x => ?_⟩
  constructor
  · rintro ⟨y, hy, hx⟩
    obtain ⟨b, hb, hby⟩ := (hB y).mp hy
    have hv : b ∈ valid := Finset.mem_filter.mpr ⟨hb, fun i => (hby i).1.trans (hby i).2⟩
    refine ⟨expand b, Finset.mem_image_of_mem _ hv, fun i => ?_⟩
    have hxi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
    have hyi := hby i
    change b.1 i - (w : ℤ) ≤ x i ∧ x i ≤ b.2 i + (w : ℤ)
    omega
  · rintro ⟨b', hb', hx⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
    obtain ⟨hbJ, hvalid⟩ := Finset.mem_filter.mp hb
    let y : Site := fun i => max (b.1 i) (min (x i) (b.2 i))
    refine ⟨y, (hB y).mpr ⟨b, hbJ, fun i => ?_⟩, ?_⟩
    · exact ⟨le_max_left _ _, max_le (hvalid i) (min_le_right _ _)⟩
    · simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc, y]
      intro i
      have hxi : b.1 i - (w : ℤ) ≤ x i ∧ x i ≤ b.2 i + (w : ℤ) := hx i
      omega

private lemma thick_cube_step {y : Site} {a b c : ℕ}
    (hx : x ∈ closedCube y a) (hy : y ∈ closedCube z b) (hc : a + b ≤ c) :
    x ∈ closedCube z c := by
  simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hx hy ⊢
  intro i
  have hxi := hx i
  have hyi := hy i
  omega

lemma Thick.mem_closedCube (hx : Thick B w x)
    (hB : ∀ y, B y → y ∈ closedCube z (6 * R)) (hw : w ≤ R) :
    x ∈ closedCube z (7 * R) := by
  obtain ⟨y, hy, hxy⟩ := hx
  exact thick_cube_step hxy (hB y hy) (by omega)

variable {V : Type} [DecidableEq V] {ι : Site → Option V} {v : V}

noncomputable def thickImage (ι : Site → Option V) (z : Site) (R w : ℕ)
    (B : Site → Prop) : Finset V :=
  AppAFull.embeddedFinset ι ((closedCube z (8 * R)).filter (Thick B w))

/-- For routes in the sixfold cube, the cutoff loses no site of the tube. -/
lemma mem_thickImage (hB : ∀ y, B y → y ∈ closedCube z (6 * R)) (hw : w ≤ R) :
    v ∈ thickImage ι z R w B ↔ ∃ x, Thick B w x ∧ ι x = some v := by
  rw [thickImage, AppAFull.mem_embeddedFinset]
  constructor
  · rintro ⟨x, hx, hxv⟩
    exact ⟨x, (Finset.mem_filter.mp hx).2, hxv⟩
  · rintro ⟨x, hx, hxv⟩
    have hx8 := AppA1Local261GProof.closedCube_mono z (by omega : 7 * R ≤ 8 * R)
      (hx.mem_closedCube hB hw)
    exact ⟨x, Finset.mem_filter.mpr ⟨hx8, hx⟩, hxv⟩

/-- Keep the site witness inside the working cube for patch comparisons. -/
lemma thickImage_cover {I : Finset Site}
    (hcov : ∀ y, B y → ∃ c ∈ I, y ∈ closedCube c w) :
    ∀ v ∈ thickImage ι z R w B, ∃ c ∈ I, ∃ x ∈ closedCube z (8 * R),
      x ∈ closedCube c (2 * w) ∧ ι x = some v := by
  intro v hv
  obtain ⟨x, hx, hxv⟩ := (AppAFull.mem_embeddedFinset ι _ v).mp hv
  obtain ⟨hx8, y, hy, hxy⟩ := Finset.mem_filter.mp hx
  obtain ⟨c, hc, hyc⟩ := hcov y hy
  exact ⟨c, hc, x, hx8, thick_cube_step hxy hyc (by omega), hxv⟩

theorem thickImage_subset_biUnion {I : Finset Site}
    (hcov : ∀ y, B y → ∃ c ∈ I, y ∈ closedCube c w) :
    thickImage ι z R w B ⊆ I.biUnion (fun c => AppAFull.embeddedFinset ι (closedCube c (2 * w))) := by
  intro v hv
  obtain ⟨c, hc, x, _, hxc, hxv⟩ := thickImage_cover hcov v hv
  exact Finset.mem_biUnion.mpr ⟨c, hc, (AppAFull.mem_embeddedFinset ι _ v).mpr ⟨x, hxc, hxv⟩⟩

variable [Fintype V] {F : FiniteGraph V} {β : ℝ}

/-- Membership at an embedded site needs injectivity only inside the cutoff. -/
theorem mem_thickImage_iff (hf : IsHomogeneousInCube F ι β z (20 * R))
    (hx : x ∈ closedCube z (8 * R)) (hxv : ι x = some v) :
    v ∈ thickImage ι z R w B ↔ Thick B w x := by
  rw [thickImage, AppAFull.mem_embeddedFinset]
  constructor
  · rintro ⟨y, hy, hyv⟩
    obtain ⟨hy8, hty⟩ := Finset.mem_filter.mp hy
    have hsub := AppA1Local261GProof.closedCube_mono z (by omega : 8 * R ≤ 20 * R)
    have he := hf.emb_inj y (hsub hy8) x (hsub hx) (hyv.trans hxv.symm)
    exact he ▸ hty
  · exact fun ht => ⟨x, Finset.mem_filter.mpr ⟨hx, ht⟩, hxv⟩

/-- At scale `n ≤ R` the boundary count only tests sites in the eightfold
cube, so the estimate is uniform in the route location and the width. -/
theorem surfaceBound_thickImage (hf : IsHomogeneousInCube F ι β z (20 * R))
    (hbox : ∃ J : Finset (Site × Site), J.card ≤ k ∧
      ∀ x, B x ↔ ∃ b ∈ J, ∀ i, b.1 i ≤ x i ∧ x i ≤ b.2 i)
    (hn : 1 ≤ n) (hnR : n ≤ R) :
    SurfaceBound ι z n (thickImage ι z R w B) (2028 * (k : ℝ)) := by
  obtain ⟨J, hJ, hT⟩ := thick_boxes w hbox
  refine tubeBoundaryLayer_card_le_of_boxes Prod.fst Prod.snd hJ ?_ hn
  intro x hx
  have hx8 := AppA1Local261GProof.closedCube_mono z (by omega : 8 * n ≤ 8 * R) hx
  rw [← hT x]
  constructor
  · rintro ⟨v, hv, hxv⟩
    exact (mem_thickImage_iff hf hx8 hxv).mp hv
  · intro ht
    have hx20 := AppA1Local261GProof.closedCube_mono z (by omega : 8 * R ≤ 20 * R) hx8
    obtain ⟨v, hxv⟩ := Option.isSome_iff_exists.mp (hf.emb_some x hx20)
    exact ⟨v, (mem_thickImage_iff hf hx8 hxv).mpr ht, hxv⟩

end IsingOrderedGap.AppAB4
