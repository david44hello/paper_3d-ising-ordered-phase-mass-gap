-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Travel
public import IsingOrderedGap.Proofs.AppA_B4Family
public import IsingOrderedGap.Proofs.AppA_B4Blocks
public import IsingOrderedGap.Proofs.AppA_B4Source

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppBB10

open IsingOrderedGap.AppAFull

/-! The cost of visiting a prescribed tube at every index of a
separated set. Centers on the same path need no mutual separation. -/

variable {V : Type} [Fintype V] [DecidableEq V]
variable {F : FiniteGraph V} {ι : Site → Option V} {z : Site}
variable {β H c C p q : ℝ} {m R m₀ r n t M w : ℕ}

def Covered (ι : Site → Option V) (z : Site) (m R : ℕ) (C p q : ℝ) (T : Finset V) : Prop :=
  ∃ (I : Finset Site) (b : ℕ), 1 ≤ b ∧ b < m ∧
    T ⊆ I.biUnion (fun x => embeddedFinset ι (closedCube x b)) ∧
    (∀ x ∈ I, 2*m ≤ supDist x z ∧ supDist x z ≤ 6*R) ∧
    (I.card : ℝ) * (C * ((b : ℝ) / m) ^ p) ≤ q

/-- A single choice of the entire tube map serves every label and
achieves the three requirements on the same set. -/
theorem reserve_map (hf : IsHomogeneousInCube F ι β z (20 * R))
    (hm : 1 ≤ m) (hmR : 16*m ≤ R) (ht : t = m ∨ t = R)
    (hn : 1 ≤ n) (hnR : n ≤ R) (hw : WindowTube m R w M q C p) :
    ∃ T : V → Finset V, ∀ u, embeddedUniform ι (bandSet z t) u ≠ 0 →
      Reserved ι z m R t w u (T u) ∧ SurfaceBound ι z n (T u) (2028 * 8) ∧
      Covered ι z m R C p q (T u) := by
  suffices ∀ u, ∃ T : Finset V, embeddedUniform ι (bandSet z t) u ≠ 0 →
      Reserved ι z m R t w u T ∧ SurfaceBound ι z n T (2028 * 8) ∧
      Covered ι z m R C p q T by
    choose T hT using this
    exact ⟨T,hT⟩
  intro u
  by_cases hu : embeddedUniform ι (bandSet z t) u = 0
  · exact ⟨∅,fun he => (he hu).elim⟩
  obtain ⟨y,hy,he⟩ := site_of_embeddedUniform_ne_zero hu
  obtain ⟨B,htr,hsub,hpath,hbox,hcover⟩ := exists_reserve hm hmR ht hy
  obtain ⟨I,hI,hB,hcov⟩ := hcover w M hw.positive hw.cover
  refine ⟨thickImage ι z R w B,fun _ => ⟨⟨y,hy,he,B,rfl,htr,hsub,hpath⟩,
    ?_,I,2*w,by have := hw.positive; omega,hw.twice_lt,thickImage_subset_biUnion hcov,?_,
    hw.price hI⟩⟩
  · simpa using surfaceBound_thickImage (w := w) hf hbox hn hnR
  · intro x hx
    have hp : PosRoute z m R x := by
      rcases hsub x (hB x hx) with hx'|hx'
      · rcases ht with rfl|rfl
        · exact Or.inl hx'
        · exact Or.inr (Or.inl hx')
      · exact Or.inr (Or.inr hx')
    exact hp.bounds (by omega)

structure WindowRange (z : Site) (m₀ r : ℕ) (m R : ℕ → ℕ) (n h : ℕ) : Prop where
  sizes : ∀ i < n, 4*m₀ ≤ m i ∧ m i ≤ R i ∧ 200*R i ≤ r
  gap : ∀ i < n, ∀ j < n, i ≠ j → h ≤ Nat.dist i j → 16*R i ≤ m j ∨ 16*R j ≤ m i

variable [LinearOrder V]

theorem CollapsedConnectBound.paid {I : Type} [Fintype I]
    (hl : CollapsedConnectBound.{0} β H c C p) (hC : 0 ≤ C)
    (hf : IsHomogeneousInCube F ι β z (20 * r)) (hscale : ((20*r : ℕ) : ℝ) ≤ H)
    (hm₀ : 1 ≤ m₀) (hr : 200*m₀ ≤ r)
    (S : Finset V) (T : I → Finset V) (m R : I → ℕ)
    (hs : ∀ i, 4*m₀ ≤ m i ∧ m i ≤ R i ∧ 200*R i ≤ r)
    (hg : ∀ i j, i ≠ j → 16*R i ≤ m j ∨ 16*R j ≤ m i)
    (hcov : ∀ i, Covered ι z (m i) (R i) C p q (T i))
    {k l : V} (hk : Within ι z m₀ k) (hb : ¬ Within ι z (r / 4) l) :
    arm (activeW F) S k l (fun D => ∀ i, ¬ Disjoint D (T i)) ≤
      q ^ Fintype.card I * sources F (N₀ ι z m₀) (O₀ ι z r) k l := by
  unfold Covered at hcov
  choose A b h₁ h₂ h₃ h₄ h₅ using hcov
  have ht (i) (x) (hx : x ∈ A i) : TubeBlock z m₀ r (m i) (R i) x :=
    ⟨(hs i).1,(hs i).2.1,(hs i).2.2,h₄ i _ hx⟩
  obtain ⟨hk',hl'⟩ := block_source_mem hk hb
  obtain ⟨hno,hz⟩ := block_source_separation hf hm₀ hr
  exact hl.tubes F S _ _ k l hk' hl' hno hz ι T A m b h₃ (fun i => ⟨h₁ i,h₂ i⟩)
    (fun i x hx => (ht i x hx).hom hf hm₀)
    (fun i => (Nat.cast_le.mpr (Nat.mul_le_mul_left 20
      ((hs i).2.1.trans (by have := (hs i).2.2; omega)))).trans hscale)
    (fun i j hij x hx y hy => (ht i x hx).disjoint_of_gap (ht j y hy) hf hm₀ (hg i j hij))
    (fun i x hx => (ht i x hx).disjoint_sources hf hm₀) hC h₅

namespace Family

def HitAt (β H C p q W R₀ : ℝ) (h : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V] {F : FiniteGraph V}
    (rc : RandomCurrentModel F) (ι : Site → Option V) (z : Site) (m₀ r n : ℕ)
    (m R : ℕ → ℕ) (plans : ℕ → Plan V) (ρ : Labels V) (S : ℝ),
    IsHomogeneousInCube F ι β z (20*r) → ((20*r : ℕ) : ℝ) ≤ H →
    1 ≤ m₀ → 200*m₀ ≤ r → WindowRange z m₀ r m R n h →
    (∀ i < n, ∀ u, (plans i).μ u ≠ 0 → Covered ι z (m i) (R i) C p q ((plans i).tube u)) →
    Nonneg ρ → (∀ x y a b, ρ x y a b ≠ 0 → Within ι z m₀ y ∧ ¬ Within ι z (r/4) b) →
    S = (∑ x, ∑ y, ∑ a, ∑ b, ρ x y a b * rc.M y b x a) →
    load F ρ (N₀ ι z m₀) (O₀ ι z r) ≤ W ^ n * S →
    R₀ * (∑ i ∈ range n, hitsMass rc ρ (plans i)) ≤ (n : ℝ) * S / 64

theorem charge {W R₀ : ℝ} {h : ℕ} (hW : 1 ≤ W) (hR₀ : 1 ≤ R₀) (hh : 0 < h) :
    ∃ q : ℝ, 0 < q ∧ ∀ {β H c C p : ℝ}, 0 ≤ C → CollapsedConnectBound.{0} β H c C p →
      HitAt β H C p q W R₀ h := by
  have hR : 0 < R₀ := zero_lt_one.trans_le hR₀
  obtain ⟨q,hq,hcharge⟩ := exists_tube_hit_bound (θ := 1 / (64 * R₀)) hW hh (by positivity)
  refine ⟨q,hq,?_⟩
  intro β H c C p hC hl V _ _ _ F rc ι z m₀ r n m R plans ρ S hf hscale hm₀ hr hwin hcov
    hρ hmarks hS hbudget
  have ht := hcharge (hit := fun i u => meets ((plans i).tube u))
    (μ := fun i => (plans i).μ) (weight_nn rc hρ) ((total rc ρ).trans hS.symm) hbudget
    (fun i _ => (plans i).μ_nn) (fun i _ => (plans i).μ_one)
  have he : R₀ * (1 / (64 * R₀) * n * S) = n * S / 64 := by field_simp
  refine le_trans (mul_le_mul_of_nonneg_left (ht ?_) hR.le) he.le
  intro J hJ _ hgap u hu
  have hi (i : J) := Finset.mem_range.mp (hJ i.property)
  have ha := visits_le rc hρ (fun i : J => (plans i).tube (u i)) (N₀ ι z m₀) (O₀ ι z r)
    (q := q) (fun x y a b hne S' => hl.paid hC hf hscale hm₀ hr S' _
      (fun i : J => m i) (fun i : J => R i) (fun i => hwin.sizes _ (hi i))
      (fun i j hij => hwin.gap _ (hi i) _ (hi j) (mt Subtype.ext hij)
        (hgap i.property j.property (mt Subtype.ext hij)))
      (fun i => hcov _ (hi i) _ (hu i)) (hmarks x y a b hne).1 (hmarks x y a b hne).2)
  simpa only [Fintype.card_coe] using ha

end Family
end IsingOrderedGap.AppAB4
