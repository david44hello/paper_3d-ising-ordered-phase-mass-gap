-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_B4Margins
public import IsingOrderedGap.Proofs.AppA_B4Corridor
public import IsingOrderedGap.Proofs.AppA_B4Reserve
public import IsingOrderedGap.Proofs.AppA_B4Window

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppAB4

variable {V : Type} [DecidableEq V]

/-- A tip's tube is the thickened image of a path to the common positive trunk,
with the entire trunk included. -/
def Reserved (ι : Site → Option V) (z : Site) (m R t w : ℕ) (u : V) (T : Finset V) : Prop :=
  ∃ y ∈ bandSet z t, ι y = some u ∧ ∃ B : Site → Prop,
    T = thickImage ι z R w B ∧
    (∀ x, Trunk z m R x → B x) ∧
    (∀ x, B x → x ∈ bandSet z t ∨ Trunk z m R x) ∧
    Reach B 5 y (z + ![4 * (t : ℤ), 0, 0])

variable {ι : Site → Option V} {z : Site} {m n N R L : ℕ}

private lemma reach_reserves {B₁ B₂ : Site → Prop} {u v : Site}
    (hmR : m ≤ R) (htr : ∀ c, Trunk z m R c → B₁ c)
    (hu : Reach B₁ 5 u (z + ![4 * (m : ℤ), 0, 0]))
    (hv : Reach B₂ 5 v (z + ![4 * (R : ℤ), 0, 0])) :
    Reach (fun c => B₁ c ∨ B₂ c) 13 u v := by
  let P := fun c => B₁ c ∨ B₂ c
  have h₁ := hu.mono_allowed (other := P) fun _ h => Or.inl h
  have h₂ := hv.mono_allowed (other := P) fun _ h => Or.inr h
  have ht := (reach_trunk (z := z) hmR).mono_allowed (other := P) fun c h => Or.inl (htr c h)
  exact ((h₁.trans ht).trans h₂.symm).mono (by decide)

variable [Fintype V]

omit [DecidableEq V] in
private lemma innerArm_of_forbidden {r : ℕ} {U : Finset V}
    (hlt : L * m < 8 * r) (hU : avoid (forbidden ι z m L true) U) :
    InnerArm ι z r U := by
  intro v hv
  obtain ⟨c, hc, he⟩ := stays_inside hU v hv
  refine ⟨c, ?_, he⟩
  simp only [closedCube, openCube, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_Ioo] at hc ⊢
  intro i
  have := hc i
  omega

omit [DecidableEq V] in
private lemma outerArm_of_forbidden {r : ℕ} {U : Finset V}
    (hle : 16 * r ≤ m / L) (hU : avoid (forbidden ι z m L false) U) :
    OuterArm ι z r U := by
  rintro v hv ⟨c, hc, he⟩
  exact stays_outside hU v hv ⟨c, AppA1Local261GProof.closedCube_mono z hle hc, he⟩

variable {F : FiniteGraph V} {β H R₀ q₀ C p₀ t₀ : ℝ}
    {m₀ A w M T s D : ℕ} {T₁ T₂ : V → Finset V} {x y a b : V}

/-- Route the first pair of tips through their two reserves and the second
pair through the middle bands off the thickened positive ray. The initial
width controls separation, while the finer subdivision controls path length. -/
theorem routed_of_reserved
    (h₁ : ScaleOK F ι z β H m L true)
    (h₂ : ScaleOK F ι z β H n L true)
    (h₃ : ScaleOK F ι z β H R L false)
    (h₄ : ScaleOK F ι z β H N L false)
    (hR₀ : 0 ≤ R₀)
    (hf : IsHomogeneousInCube F ι β z (20 * R))
    (hwin : WindowBounds L m₀ A m n N R) (hL : 30 ≤ L)
    (htube : WindowTube m R w M q₀ C p₀)
    (hsub : WindowSubdivision R w T s D)
    (ht₀ : t₀ ≤ (T : ℝ) / 2)
    (hT₁ : ∀ u, AppAFull.embeddedUniform ι (bandSet z m) u ≠ 0 →
      Reserved ι z m R m w u (T₁ u))
    (hT₂ : ∀ u, AppAFull.embeddedUniform ι (bandSet z R) u ≠ 0 →
      Reserved ι z m R R w u (T₂ u))
    (hx : Within ι z m x) (hy : Within ι z m y)
    (ha : ¬ Within ι z (8 * R - 1) a) (hb : ¬ Within ι z (8 * R - 1) b) :
    Plan.Routed (bandPlan h₁ h₂ T₁ hR₀) (bandPlan h₃ h₄ T₂ hR₀)
      ι z R (L * n) (13 * (16 * D + 1)) (M : ℝ) 1000 t₀ (D : ℝ) x y a b := by
  have hm := hwin.positive
  have hmn := hwin.inner
  have hnN := hwin.n_le_N
  have hNR := hwin.outer
  have hmR := hwin.m_le_R
  have hmid := hwin.mid_gap
  have hnLn := Nat.le_mul_of_pos_left n (by omega : 0 < L)
  have hLmn : L * m ≤ L * n := Nat.mul_le_mul_left L (by omega)
  have hNdiv : N / L ≤ R / L := Nat.div_le_div_right hwin.N_le_R
  refine ⟨fun _ h => innerArm_of_forbidden (hLmn.trans_lt hwin.mid_lt) h,
    fun _ h => innerArm_of_forbidden hwin.mid_lt h,
    fun _ h => outerArm_of_forbidden (hmid.trans hNdiv) h,
    fun _ h => outerArm_of_forbidden hmid h, ?_⟩
  intro u v u' v' hmass hvOut hv'Out
  simp only [bandPlan, ne_eq, mul_eq_zero, not_or] at hmass
  obtain ⟨⟨⟨hu, hv⟩, hu'⟩, hv'⟩ := hmass
  obtain ⟨i, _, hi, B₁, he₁, htr₁, hB₁, hpath₁⟩ := hT₁ u hu
  obtain ⟨j, _, hj, B₂, he₂, htr₂, hB₂, hpath₂⟩ := hT₂ u' hu'
  obtain ⟨k, hk, hek⟩ := site_of_embeddedUniform_ne_zero hv
  obtain ⟨l, hl, hel⟩ := site_of_embeddedUniform_ne_zero hv'
  change v ∉ T₁ u at hvOut
  change v' ∉ T₂ u' at hv'Out
  rw [he₁] at hvOut
  rw [he₂] at hv'Out
  have hw := htube.le_m
  have hs := hsub.twice_le
  have hsm := hs.trans_lt ((Nat.le_mul_of_pos_left w (by decide : 0 < 2)).trans_lt htube.twice_lt)
  -- Either reserve contains the whole trunk, so missing one's own tube suffices.
  have hk' := not_thickPosRay_of_not_mem_thickImage hmn (by omega) hw htr₁ hk hek hvOut
  have hl' := not_thickPosRay_of_not_mem_thickImage (by omega) hNR hw htr₂ hl hel hv'Out
  have hpos := reach_reserves hmR htr₁ hpath₁ hpath₂
  have hneg := reach_negRoute (by omega) hnN (by omega) hk hl hk' hl'
  have hroute (c : Site) (hc : B₁ c ∨ B₂ c) : PosRoute z m R c :=
    posRoute_of_reserves hB₁ hB₂ hc
  have hinP (c : Site) (hc : B₁ c ∨ B₂ c) : c ∈ closedCube z (6 * R) :=
    (AppA2OrderPropA14.mem_closedCube_iff_supDist z c _).mpr ((hroute c hc).bounds hmR).2
  have hinN (c : Site) (hc : NegRoute z n N w c) : c ∈ closedCube z (6 * R) :=
    (AppA2OrderPropA14.mem_closedCube_iff_supDist z c _).mpr
      ((hc.bounds hnN).2.trans (Nat.mul_le_mul_left 6 hwin.N_le_R))
  have hsep (c : Site) (hc : B₁ c ∨ B₂ c) (d : Site) (hd : NegRoute z n N w d) :
      (R : ℝ) ≤ (M : ℝ) * supDist c d := by
    have hdist := (hroute c hc).separated hd hmn hnN hNR hw
    exact_mod_cast htube.cover.trans (Nat.mul_le_mul_left M hdist)
  obtain ⟨X, Y, I, J, hX, hY, hpaths, hcover⟩ :=
    Plan.paths_cover_of_reach hsub.positive (hs.trans (hw.trans hmR)) hsub.cover hsub.cover_le
      (ht₀.trans hsub.survival_real) hinP hinN hpos hneg hi hek hj hel hsep
      (fun c hc _ hq => (hroute c hc).cube_avoids_marks hf hmR hsm hx ha hq)
      (fun _ hc _ hq => hc.cube_avoids_marks hf hm hmn hnN hNR hw hs hy hb hq)
  refine ⟨X, Y, ?_, ?_, ?_, ?_, ⟨s, hpaths⟩, ⟨2 * s, I, J, hcover⟩⟩
  · exact fun _ h => disjoint_negRoute_inner hf hm hmn hnN hNR hwin.inner_gap hw hs hY h
  · exact fun _ h => disjoint_negRoute_outer hnN hwin.outer_gap (by omega) hs hY h
  · intro U hU
    have hgap : L * n ≤ R / 16 := by
      have := Nat.div_le_self N L
      omega
    refine disjoint_reserves_inner hf hm (by omega) hgap hw hs hB₁ hB₂ htr₁ hX hU.1 ?_
    rw [← he₁]
    exact hU.2
  · intro U hU
    have hgap : 16 * m ≤ N / L := by omega
    refine disjoint_reserves_outer hmR hgap hw hs hB₁ hB₂ htr₂ hX hU.1 ?_
    rw [← he₂]
    exact hU.2

end IsingOrderedGap.AppAB4
