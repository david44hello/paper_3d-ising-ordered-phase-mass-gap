-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_B4Apply
public import IsingOrderedGap.Proofs.AppA_B4Ray
public import IsingOrderedGap.Proofs.AppA_B4Thick
public import IsingOrderedGap.Proofs.AppA2_ChiTools

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppAB4

open AppA2OrderPropA14

/-! Margins for the two routes. The inner and outer reserves contain the
same axial segment. Each second arm only needs to avoid its own reserve,
since the other end band is beyond the range of that arm. -/

variable {z c q : Site} {m n N R L s w k : ℕ} {B B' : Site → Prop}

/-- The common segment, written in coordinates independently of the reserve construction. -/
abbrev MarginTrunk (z : Site) (m R : ℕ) (c : Site) : Prop :=
  ∃ a : ℤ, 4 * (m : ℤ) ≤ a ∧ a ≤ 4 * (R : ℤ) ∧ c = z + ![a, 0, 0]

lemma posRoute_of_reserves
    (hB : ∀ p, B p → p ∈ bandSet z m ∨ MarginTrunk z m R p)
    (hB' : ∀ p, B' p → p ∈ bandSet z R ∨ MarginTrunk z m R p)
    (hc : B c ∨ B' c) : PosRoute z m R c := by
  rcases hc with h | h
  · exact (hB c h).imp_right Or.inr
  · exact Or.inr (hB' c h)

private lemma margin_cube_bounds (hq : q ∈ closedCube c (2 * s)) (z : Site) :
    supDist c z ≤ 2 * s + supDist q z ∧ supDist q z ≤ 2 * s + supDist c z := by
  have hd := (mem_closedCube_iff_supDist c q _).mp hq
  have h₁ := supDist_triangle c q z
  rw [supDist_symm c q] at h₁
  have h₂ := supDist_triangle q c z
  omega

lemma PosRoute.cube_bounds (hc : PosRoute z m R c) (hmR : m ≤ R)
    (hq : q ∈ closedCube c (2 * s)) :
    2 * m ≤ 2 * s + supDist q z ∧ supDist q z ≤ 2 * s + 6 * R := by
  have := hc.bounds hmR
  have := margin_cube_bounds hq z
  omega

lemma NegRoute.cube_bounds (hc : NegRoute z n N w c) (hnN : n ≤ N)
    (hq : q ∈ closedCube c (2 * s)) :
    2 * n ≤ 2 * s + supDist q z ∧ supDist q z ≤ 2 * s + 6 * N := by
  have := hc.bounds hnN
  have := margin_cube_bounds hq z
  omega

variable {V : Type} {ι : Site → Option V} {v x a : V} {C X Y : Finset V}

private lemma margin_mem_thickImage [DecidableEq V] (hq : supDist q z ≤ 8 * R)
    (he : ι q = some v) (ht : Thick B w q) : v ∈ thickImage ι z R w B := by
  rw [thickImage, AppAFull.mem_embeddedFinset]
  exact ⟨q, Finset.mem_filter.mpr ⟨(mem_closedCube_iff_supDist z q _).mpr hq, ht⟩, he⟩

variable [Fintype V] [DecidableEq V] {F : FiniteGraph V} {β : ℝ}

private lemma margin_not_within (hf : IsHomogeneousInCube F ι β z (20 * R))
    (hlo : k < supDist q z) (hhi : supDist q z ≤ 20 * R) (he : ι q = some v) :
    ¬ Within ι z k v := by
  rintro ⟨p, hp, hep⟩
  have hp' := (mem_closedCube_iff_supDist z p _).mp hp
  have hqp := hf.emb_inj q ((mem_closedCube_iff_supDist z q _).mpr hhi) p
    ((mem_closedCube_iff_supDist z p _).mpr (by omega)) (he.trans hep.symm)
  subst p
  omega

/-- The inner first arm stops before the nearer of the two middle bands. -/
theorem disjoint_negRoute_inner (hf : IsHomogeneousInCube F ι β z (20 * R))
    (hm : 1 ≤ m) (hmn : 16 * m ≤ n) (hnN : n ≤ N) (hNR : 16 * N ≤ R)
    (hgap : L * m ≤ n) (hw : w ≤ m) (hs : 2 * s ≤ w)
    (hY : ∀ b ∈ Y, ∃ p, NegRoute z n N w p ∧ ∃ q ∈ closedCube p (2 * s), ι q = some b)
    (hc : avoid (forbidden ι z m L true) C) : Disjoint C Y := by
  refine Finset.disjoint_left.mpr fun b hb hy => ?_
  obtain ⟨p, hp, q, hq, he⟩ := hY b hy
  have := hp.cube_bounds hnN hq
  exact margin_not_within hf (by omega) (by omega) he (stays_inside hc b hb)

omit [DecidableEq V] in
/-- The outer first arm stays beyond the farther middle band. -/
theorem disjoint_negRoute_outer (hnN : n ≤ N) (hgap : 8 * N ≤ R / L)
    (hw : w ≤ N) (hs : 2 * s ≤ w)
    (hY : ∀ b ∈ Y, ∃ p, NegRoute z n N w p ∧ ∃ q ∈ closedCube p (2 * s), ι q = some b)
    (hc : avoid (forbidden ι z R L false) C) : Disjoint C Y := by
  refine Finset.disjoint_left.mpr fun b hb hy => ?_
  obtain ⟨p, hp, q, hq, he⟩ := hY b hy
  have := hp.cube_bounds hnN hq
  exact stays_outside hc b hb ⟨q, (mem_closedCube_iff_supDist z q _).mpr (by omega), he⟩

omit [Fintype V] in
private lemma margin_miss_center (hmR : m ≤ R) (hw : w ≤ m) (hs : 2 * s ≤ w)
    (hc : PosRoute z m R c) (hq : q ∈ closedCube c (2 * s)) (he : ι q = some v)
    (hmiss : Disjoint C (thickImage ι z R w B)) (hv : v ∈ C) : ¬ B c := by
  intro hB
  have := hc.cube_bounds hmR hq
  exact Finset.disjoint_left.mp hmiss hv (margin_mem_thickImage (by omega) he
    ⟨c, hB, AppA1Local261GProof.closedCube_mono c hs hq⟩)

/-- Once the inner second arm misses its reserve, a collision would
have to occur in a doubled cube centered on the outermost band. -/
theorem disjoint_reserves_inner (hf : IsHomogeneousInCube F ι β z (20 * R))
    (hm : 1 ≤ m) (hmR : 16 * m ≤ R) (hgap : L * n ≤ R / 16)
    (hw : w ≤ m) (hs : 2 * s ≤ w)
    (hB : ∀ p, B p → p ∈ bandSet z m ∨ MarginTrunk z m R p)
    (hB' : ∀ p, B' p → p ∈ bandSet z R ∨ MarginTrunk z m R p)
    (htr : ∀ p, MarginTrunk z m R p → B p)
    (hX : ∀ b ∈ X, ∃ p, (B p ∨ B' p) ∧ ∃ q ∈ closedCube p (2 * s), ι q = some b)
    (hc : avoid (forbidden ι z n L true) C)
    (hmiss : Disjoint C (thickImage ι z R w B)) : Disjoint C X := by
  refine Finset.disjoint_left.mpr fun b hb hx => ?_
  obtain ⟨p, hp, q, hq, he⟩ := hX b hx
  have hno := margin_miss_center (by omega) hw hs (posRoute_of_reserves hB hB' hp) hq he hmiss hb
  have hfar := (hB' p (hp.resolve_left hno)).resolve_right (fun h => hno (htr p h))
  have := PosRoute.cube_bounds (show PosRoute z R R p from Or.inl hfar) le_rfl hq
  exact margin_not_within hf (by omega) (by omega) he (stays_inside hc b hb)

/-- For the outer second arm the remaining centers are on the innermost band. -/
theorem disjoint_reserves_outer (hmR : m ≤ R) (hgap : 16 * m ≤ N / L)
    (hw : w ≤ m) (hs : 2 * s ≤ w)
    (hB : ∀ p, B p → p ∈ bandSet z m ∨ MarginTrunk z m R p)
    (hB' : ∀ p, B' p → p ∈ bandSet z R ∨ MarginTrunk z m R p)
    (htr' : ∀ p, MarginTrunk z m R p → B' p)
    (hX : ∀ b ∈ X, ∃ p, (B p ∨ B' p) ∧ ∃ q ∈ closedCube p (2 * s), ι q = some b)
    (hc : avoid (forbidden ι z N L false) C)
    (hmiss : Disjoint C (thickImage ι z R w B')) : Disjoint C X := by
  refine Finset.disjoint_left.mpr fun b hb hx => ?_
  obtain ⟨p, hp, q, hq, he⟩ := hX b hx
  have hno := margin_miss_center hmR hw hs (posRoute_of_reserves hB hB' hp) hq he hmiss hb
  have hnear := (hB p (hp.resolve_right hno)).resolve_right (fun h => hno (htr' p h))
  have := PosRoute.cube_bounds (show PosRoute z m m p from Or.inl hnear) le_rfl hq
  exact stays_outside hc b hb ⟨q, (mem_closedCube_iff_supDist z q _).mpr (by omega), he⟩

omit [Fintype V] [DecidableEq V] in
/-- Project a site on either middle band to the first axis. The transverse
coordinates are too small to witness the inner radius of its band. -/
lemma thick_of_band_thickPosRay (hmk : 16 * m ≤ k) (hkR : 16 * k ≤ R)
    (hw : w ≤ m) (htr : ∀ p, MarginTrunk z m R p → B p)
    (hq : q ∈ bandSet z k) (hray : ThickPosRay z w q) : Thick B w q := by
  obtain ⟨hhi, hlo⟩ := Finset.mem_sdiff.mp hq
  simp only [ThickPosRay, AxisTube, Set.mem_Ici, abs_le] at hray
  have h₀ := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hhi 0)
  have hlow : 4 * (m : ℤ) ≤ q 0 - z 0 := by
    by_contra! hbad
    apply hlo
    simp only [openCube, Fintype.mem_piFinset, Finset.mem_Ioo]
    intro i
    fin_cases i <;> simp <;> omega
  refine ⟨z + ![q 0 - z 0, 0, 0], htr _ ⟨_, hlow, by omega, rfl⟩, ?_⟩
  simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  fin_cases i <;> simp <;> omega

omit [Fintype V] in
/-- Apply with `k = n` and the inner reserve, or `k = N` and the outer reserve. -/
theorem not_thickPosRay_of_not_mem_thickImage
    (hmk : 16 * m ≤ k) (hkR : 16 * k ≤ R) (hw : w ≤ m)
    (htr : ∀ p, MarginTrunk z m R p → B p)
    (hq : q ∈ bandSet z k) (he : ι q = some v) (hmiss : v ∉ thickImage ι z R w B) :
    ¬ ThickPosRay z w q := by
  intro hray
  have hdist := (mem_closedCube_iff_supDist z q (6 * k)).mp (Finset.sdiff_subset hq)
  exact hmiss (margin_mem_thickImage (by omega) he
    (thick_of_band_thickPosRay hmk hkR hw htr hq hray))

/-! Endpoint tests for the closed comparison cubes. -/

omit [Fintype V] [DecidableEq V] in
lemma PosRoute.cube_avoids_outer (hc : PosRoute z m R c) (hmR : m ≤ R)
    (hs : 2 * s ≤ m) (ha : ¬ Within ι z (8 * R - 1) a)
    (hq : q ∈ closedCube c (2 * s)) : ι q ≠ some a := by
  have := hc.cube_bounds hmR hq
  exact fun he => ha ⟨q, (mem_closedCube_iff_supDist z q _).mpr (by omega), he⟩

/-- On the positive route, a doubled cube meets the closed inner cube
exactly at the limiting radius and the inner face of the first band.
In this case the coordinatewise midpoint gives an embedded common site. -/
theorem PosRoute.cube_avoids_inner_iff (hc : PosRoute z m R c)
    (hf : IsHomogeneousInCube F ι β z (20 * R)) (hmR : m ≤ R) (hs : 2 * s ≤ m) :
    (∀ q ∈ closedCube c (2 * s), ∀ x, Within ι z m x → ι q ≠ some x) ↔
      2 * s < m ∨ 2 * m < supDist c z := by
  constructor
  · intro h
    by_contra! hbad
    have hc' := (mem_closedCube_iff_supDist z c (2 * m)).mpr hbad.2
    let p : Site := fun i => (c i + z i) / 2
    have hp : p ∈ closedCube z m ∧ p ∈ closedCube c (2 * s) := by
      simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc, p] at hc' ⊢
      constructor <;> intro i <;> have := hc' i <;> omega
    have hsome := hf.emb_some p (AppA1Local261GProof.closedCube_mono z (by omega) hp.1)
    obtain ⟨v, he⟩ := Option.isSome_iff_exists.mp hsome
    exact h p hp.2 v ⟨p, hp.1, he⟩ he
  · intro h q hq x hx he
    have := hc.bounds hmR
    have := margin_cube_bounds hq z
    exact margin_not_within hf (by omega) (by omega) he hx

/-- Uniform exclusion of all inner marks on the whole positive route
is equivalent to strict slack in the doubled radius. -/
theorem posRoute_avoids_inner_iff (hf : IsHomogeneousInCube F ι β z (20 * R))
    (hmR : m ≤ R) (hs : 2 * s ≤ m) :
    (∀ c, PosRoute z m R c → ∀ q ∈ closedCube c (2 * s),
      ∀ x, Within ι z m x → ι q ≠ some x) ↔ 2 * s < m := by
  constructor
  · intro h
    let p := z + ![2 * (m : ℤ), 0, 0]
    have hp : p ∈ closedCube z (2 * m) := by
      simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc, p]
      intro i
      fin_cases i <;> simp
      omega
    have hpos : PosRoute z m R p := by
      refine Or.inl (Finset.mem_sdiff.mpr ⟨AppA1Local261GProof.closedCube_mono z
        (by omega) hp, fun hmem => ?_⟩)
      have h₀ := Finset.mem_Ioo.mp (Fintype.mem_piFinset.mp hmem 0)
      simp [p] at h₀
      exact (lt_irrefl (z 0)) h₀.2
    exact ((hpos.cube_avoids_inner_iff hf hmR hs).mp (h p hpos)).resolve_right
      ((mem_closedCube_iff_supDist z p _).mp hp).not_gt
  · exact fun h _ hc => (hc.cube_avoids_inner_iff hf hmR hs).mpr (.inl h)

/-- Endpoint test for the first path with the sharp uniform radius bound. -/
theorem PosRoute.cube_avoids_marks (hc : PosRoute z m R c)
    (hf : IsHomogeneousInCube F ι β z (20 * R)) (hmR : m ≤ R) (hs : 2 * s < m)
    (hx : Within ι z m x) (ha : ¬ Within ι z (8 * R - 1) a)
    (hq : q ∈ closedCube c (2 * s)) : ι q ≠ some x ∧ ι q ≠ some a :=
  ⟨(hc.cube_avoids_inner_iff hf hmR hs.le).mpr (.inl hs) q hq x hx,
    hc.cube_avoids_outer hmR hs.le ha hq⟩

/-- The middle bands have strict clearance even at `2 * s = w = m`. -/
theorem NegRoute.cube_avoids_marks (hc : NegRoute z n N w c)
    (hf : IsHomogeneousInCube F ι β z (20 * R))
    (hm : 1 ≤ m) (hmn : 16 * m ≤ n) (hnN : n ≤ N) (hNR : 16 * N ≤ R)
    (hw : w ≤ m) (hs : 2 * s ≤ w)
    (hx : Within ι z m x) (ha : ¬ Within ι z (8 * R - 1) a)
    (hq : q ∈ closedCube c (2 * s)) : ι q ≠ some x ∧ ι q ≠ some a := by
  have := hc.cube_bounds hnN hq
  exact ⟨fun he => margin_not_within hf (by omega) (by omega) he hx,
    fun he => ha ⟨q, (mem_closedCube_iff_supDist z q _).mpr (by omega), he⟩⟩

end IsingOrderedGap.AppAB4
