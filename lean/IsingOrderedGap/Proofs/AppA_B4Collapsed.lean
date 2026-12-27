-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_B4PatchOdds
public import IsingOrderedGap.Proofs.AppA_B6CutInequality
import all IsingOrderedGap.Proofs.AppA_B4PatchOdds
import all IsingOrderedGap.Proofs.AppA_A6GhostBounds

@[expose] public section

open scoped Classical
open Filter Topology MeasureTheory

namespace IsingOrderedGap.AppAB4

open AppAFull AppAB6 AppBB3Collapsed RandomCurrentMeet
open AppA1Local261GProof

/-! ### Local collapsed connection in a homogeneous cube

The two partition sums in the switching bound have the same free
normalizer on the cube after removing bonds within the shell. Pin the
patch to plus and the shell to either sign. Spin flip makes the two
shell marginals equal, so the shell log odds control the bias. -/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Retain exactly the bonds selected by `interiorEdges U L`. -/
private def interiorGraph (J : FiniteGraph V) (U L : Finset V) : FiniteGraph V where
  J u v := if u ∈ U ∧ v ∈ U ∧ (u ∉ L ∨ v ∉ L) then J.J u v else 0
  symm u v := by
    rw [J.symm u v]
    congr 1
    exact propext (by tauto)
  nonneg u v := ite_nonneg (J.nonneg _ _) le_rfl
  diag u := by simp [J.diag]

private lemma interiorGraph_sub (J : FiniteGraph V) (U L : Finset V) :
    (interiorGraph J U L).IsSubgraph J := by
  intro u v
  dsimp only [interiorGraph]
  split
  · exact le_rfl
  · exact J.nonneg _ _

variable {Λ : Finset Site} {U L : Finset V}

private noncomputable def pullCoupling (H : FiniteGraph V) (e : Λ ≃ U) (x y : Site) : ℝ :=
  if hx : x ∈ Λ then
    if hy : y ∈ Λ then H.J (e ⟨x, hx⟩).1 (e ⟨y, hy⟩).1 else 0
  else 0

private lemma pullCoupling_apply (H : FiniteGraph V) (e : Λ ≃ U) (x y : Λ) :
    pullCoupling H e x.1 y.1 = H.J (e x).1 (e y).1 := by
  simp [pullCoupling, x.2, y.2]

private lemma pullCoupling_valid {F H : FiniteGraph V} {ι : Site → Option V}
    {β : ℝ} {z : Site} {r : ℕ} (hβ : 0 ≤ β)
    (hhom : IsHomogeneousInCube F ι β z r) (hHF : H.IsSubgraph F)
    (hΛ : ∀ x ∈ Λ, supDist x z < r)
    (e : Λ ≃ U) (he : ∀ x : Λ, ι x.1 = some (e x).1) :
    IsCoupling 0 β (pullCoupling H e) := by
  have hsub (x : Λ) : x.1 ∈ closedCube z r :=
    mem_closedCube_of_supDist_le (hΛ _ x.2).le
  have hbond (x y : Λ) : H.J (e x).1 (e y).1 ≤ if Adjacent x.1 y.1 then β else 0 := by
    refine (hHF _ _).trans ?_
    rw [hhom.interior_bonds _ (hΛ _ x.2) _ (he x)]
    have hiff : (∃ w ∈ closedCube z r, ι w = some (e y).1 ∧ Adjacent x.1 w) ↔
        Adjacent x.1 y.1 := by
      constructor
      · rintro ⟨w, hw, hi, ha⟩
        have hw' := hhom.emb_inj w hw y.1 (hsub y) (hi.trans (he y).symm)
        exact hw' ▸ ha
      · exact fun ha => ⟨y.1, hsub y, he y, ha⟩
    simp only [hiff, le_refl]
  constructor
  · intro x y
    by_cases hx : x ∈ Λ <;> by_cases hy : y ∈ Λ <;> simp [pullCoupling, hx, hy, H.symm]
  · intro x y hn
    by_cases hx : x ∈ Λ
    · by_cases hy : y ∈ Λ
      · have h := hbond ⟨x, hx⟩ ⟨y, hy⟩
        rw [ite_eq_right hn] at h
        exact (pullCoupling_apply H e ⟨x, hx⟩ ⟨y, hy⟩).trans (le_antisymm h (H.nonneg _ _))
      · simp [pullCoupling, hy]
    · simp [pullCoupling, hx]
  · intro x y ha
    by_cases hx : x ∈ Λ
    · by_cases hy : y ∈ Λ
      · have h := hbond ⟨x, hx⟩ ⟨y, hy⟩
        rw [ite_eq_left ha] at h
        rw [pullCoupling_apply H e ⟨x, hx⟩ ⟨y, hy⟩]
        exact ⟨H.nonneg _ _, h⟩
      · simp [pullCoupling, hy, hβ]
    · simp [pullCoupling, hx, hβ]

variable [LinearOrder V]

private lemma interior_ham (J : FiniteGraph V) (U L : Finset V) (σ : V → Bool) :
    (fgEdgeGraph J).hamOn ((fgEdgeGraph J).interiorEdges U L) σ =
      interaction (interiorGraph J U L).J 0 σ := by
  rw [← fgEdgeGraph_hamOn_univ]
  unfold EdgeGraph.hamOn EdgeGraph.interiorEdges EdgeGraph.edgeSpin fgEdgeGraph
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [interiorGraph, ite_mul, zero_mul]

private lemma interior_ham_pull (J : FiniteGraph V) (L : Finset V) (e : Λ ≃ U)
    (σ : V → Bool) :
    (fgEdgeGraph J).hamOn ((fgEdgeGraph J).interiorEdges U L) σ =
      interaction (fun x y : Λ => pullCoupling (interiorGraph J U L) e x.1 y.1) 0
        (fun x => σ (e x).1) := by
  let f : Λ → V := fun x => (e x).1
  have hf : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  have hout (v : V) (hv : v ∉ Set.range f) : v ∉ U :=
    fun h => hv ⟨e.symm ⟨v, h⟩, by simp [f]⟩
  rw [interior_ham]
  simp only [interaction, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    pullCoupling_apply]
  congr 1
  symm
  refine Fintype.sum_of_injective f hf _ _ ?_ ?_
  · intro v hv
    simp [interiorGraph, hout v hv]
  · intro x
    refine Fintype.sum_of_injective f hf _ _ ?_ ?_
    · intro v hv
      simp [interiorGraph, hout v hv]
    · exact fun _ => rfl

/-- Sum over the free vertices once. Every configuration of the cube
that has the prescribed spins occurs exactly once in this sum. -/
private lemma interior_mass (J : FiniteGraph V) (L : Finset V) (e : Λ ≃ U)
    {T : Finset Site} {W : Finset V} (hT : T ⊆ Λ) (hW : W ⊆ U)
    (hTW : ∀ x : Λ, x.1 ∈ T ↔ (e x).1 ∉ W)
    (τ : Site → Bool) (δ : V → Bool) (hfix : ∀ x : Λ, x.1 ∈ T → τ x.1 = δ (e x).1) :
    let K := pullCoupling (interiorGraph J U L) e
    latticeMass K Λ 0 T τ =
      (fgEdgeGraph J).partFnOn ((fgEdgeGraph J).interiorEdges U L) W δ /
        partitionFn (fun x y : Λ => K x.1 y.1) 0 := by
  intro K
  unfold latticeMass
  rw [(AppA2OrderPropA14.assignmentMass_couplingLaw_eq K Λ T 0 τ hT).1]
  let put (ξ : W → Bool) (v : V) := if h : v ∈ W then ξ ⟨v, h⟩ else δ v
  let lift (ξ : W → Bool) (x : Λ) := put ξ (e x).1
  have hinj : Function.Injective lift := by
    intro ξ η h
    funext v
    have hv := congrFun h (e.symm ⟨v.1, hW v.2⟩)
    simpa [lift, put, v.2] using hv
  unfold gibbsMean EdgeGraph.partFnOn
  congr 1
  symm
  refine Fintype.sum_of_injective lift hinj _ _ ?_ ?_
  · intro σ hσ
    have hn : ¬ ∀ x ∈ T, extend Λ σ x = τ x := by
      intro h
      apply hσ
      refine ⟨fun v => σ (e.symm ⟨v.1, hW v.2⟩), ?_⟩
      funext x
      by_cases hx : (e x).1 ∈ W
      · simp [lift, put, hx]
      · have ht := (hTW x).mpr hx
        have hv : σ x = δ (e x).1 := by
          simpa [extend, x.2] using (h x.1 ht).trans (hfix x ht)
        simp [lift, put, hx, hv]
    simp only [ite_eq_right hn, mul_zero]
  · intro ξ
    have hτ : ∀ x ∈ T, extend Λ (lift ξ) x = τ x := by
      intro x hx
      let a : Λ := ⟨x, hT hx⟩
      have ha := (hTW a).mp hx
      change extend Λ (lift ξ) a.1 = τ a.1
      rw [hfix a hx]
      simp [extend, a.2, lift, put, ha]
    simp only [ite_eq_left hτ, mul_one]
    rw [interior_ham_pull J L e]
    rfl

private def shellSigns (S : Finset Site) (j : Bool) (x : Site) :=
  if x ∈ S then true else j

/-- Both assignments have the same product of marginal probabilities. -/
private lemma shell_partition_bias (K : Site → Site → ℝ) {S D : Finset Site}
    (hS : S ⊆ Λ) (hD : D ⊆ Λ) (hd : Disjoint S D)
    (Z : Bool → ℝ) (hZ : ∀ j, 0 < Z j) {P : ℝ} (hP : 0 < P)
    (hm : ∀ j, latticeMass K Λ 0 (S ∪ D) (shellSigns S j) = Z j / P)
    {s : ℝ} (hlog : ∀ τ, |logOdds (couplingLaw K Λ 0 : Measure _) S D τ| ≤ s) :
    ((Z true - Z false) / (Z true + Z false)) ^ 2 ≤ (2 * s) ^ 2 := by
  let c := latticeMass K Λ 0 S (fun _ => true) * latticeMass K Λ 0 D (fun _ => true)
  have hc : 0 < c := mul_pos
    (AppA2OrderPropA14.assignmentMass_couplingLaw_eq K Λ S 0 _ hS).2
    (AppA2OrderPropA14.assignmentMass_couplingLaw_eq K Λ D 0 _ hD).2
  have hl (j : Bool) : |Real.log (Z j / (P * c))| ≤ s := by
    have hs : latticeMass K Λ 0 S (shellSigns S j) = latticeMass K Λ 0 S (fun _ => true) :=
      mass_agree fun x hx => by simp [shellSigns, hx]
    have hδ : latticeMass K Λ 0 D (shellSigns S j) = latticeMass K Λ 0 D (fun _ => j) :=
      mass_agree fun x hx => by simp [shellSigns, Finset.disjoint_right.mp hd hx]
    have h := hlog (shellSigns S j)
    change |Real.log (latticeMass K Λ 0 (S ∪ D) (shellSigns S j) /
      (latticeMass K Λ 0 S (shellSigns S j) * latticeMass K Λ 0 D (shellSigns S j)))| ≤ s at h
    rw [hm, hs, hδ, free_patch_flip K hD j, ← div_mul_eq_div_div] at h
    exact h
  have h := patch_bias_le (hZ true) (hZ false) (mul_pos hP hc) (hl true) (hl false)
  have hp := add_pos (hZ true) (hZ false)
  rw [← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [abs_div, abs_of_pos hp]
  exact (div_le_iff₀ hp).mpr h

private lemma collapsed_le_shell (J : FiniteGraph V) (e : Λ ≃ U)
    {B : Finset V} {S D : Finset Site} (hLU : L ⊆ U) (hB : B ⊆ U \ L)
    (hS : S ⊆ Λ) (hD : D ⊆ Λ) (hd : Disjoint S D)
    (heS : ∀ x : Λ, x.1 ∈ S ↔ (e x).1 ∈ B)
    (heD : ∀ x : Λ, x.1 ∈ D ↔ (e x).1 ∈ L)
    {s : ℝ} (hlog : ∀ τ, |logOdds (couplingLaw (pullCoupling (interiorGraph J U L) e)
      Λ 0 : Measure _) S D τ| ≤ s) :
    (fgEdgeGraph J).collapsedConnectProb U L B ≤ (2 * s) ^ 2 := by
  let G := fgEdgeGraph J
  let W := (U \ L) \ B
  let K := pullCoupling (interiorGraph J U L) e
  let δ (j : Bool) (v : V) := if v ∈ B then true else j
  let Z (j : Bool) := G.partFnOn (G.interiorEdges U L) W (δ j)
  have hW : W ⊆ U := Finset.sdiff_subset.trans Finset.sdiff_subset
  have hTW (x : Λ) : x.1 ∈ S ∪ D ↔ (e x).1 ∉ W := by
    simp only [W, Finset.mem_union, Finset.mem_sdiff, (e x).2, heS x, heD x]
    tauto
  have hm (j : Bool) : latticeMass K Λ 0 (S ∪ D) (shellSigns S j) =
      Z j / partitionFn (fun x y : Λ => K x.1 y.1) 0 := by
    refine interior_mass J L e (Finset.union_subset hS hD) hW hTW _ (δ j) ?_
    intro x _
    simp only [shellSigns, δ, heS x]
  have hs := shell_partition_bias K hS hD hd Z
    (fun _ => G.partFnOn_pos _ _ _) (partitionFn_pos _ _) hm hlog
  have he : δ true = fun _ => true := by funext v; simp [δ]
  dsimp only [Z] at hs
  rw [he] at hs
  exact (edgeGraph_collapsedConnectProb_le_sq_bias G hLU hB).trans hs

/-! ### The embedded cube and its inner boundary -/

variable {F J : FiniteGraph V} {ι : Site → Option V} {z : Site} {β : ℝ}
  {R b : ℕ} {B : Finset V}

private lemma disjoint_inner_shell {S : Finset Site} (hS : S ⊆ closedCube z b)
    (hbR : b < R) : Disjoint S (closedCube z R \ openCube z R) := by
  refine Finset.disjoint_left.mpr fun x hx hxD => (Finset.mem_sdiff.mp hxD).2 ?_
  exact (mem_openCube_iff_supDist_lt z x R).mpr
    (((AppA2OrderPropA14.mem_closedCube_iff_supDist z x b).mp (hS hx)).trans_lt hbR)

omit [Fintype V] [LinearOrder V] in
theorem embedded_shell_subset (ι : Site → Option V) (z : Site) (R : ℕ) :
    embeddedFinset ι (closedCube z R \ openCube z R) ⊆ embeddedFinset ι (closedCube z R) := by
  intro v hv
  obtain ⟨x, hx, hi⟩ := (mem_embeddedFinset _ _ _).mp hv
  exact (mem_embeddedFinset _ _ _).mpr ⟨x, (Finset.mem_sdiff.mp hx).1, hi⟩

omit [LinearOrder V] in
theorem embedded_cube_interior (hhom : IsHomogeneousInCube F ι β z (20 * R)) (hbR : b < R) :
    embeddedFinset ι (closedCube z b) ⊆
      embeddedFinset ι (closedCube z R) \ embeddedFinset ι (closedCube z R \ openCube z R) := by
  intro v hv
  obtain ⟨x, hx, hi⟩ := (mem_embeddedFinset _ _ _).mp hv
  have hxR := closedCube_mono z hbR.le hx
  refine Finset.mem_sdiff.mpr ⟨(mem_embeddedFinset _ _ _).mpr ⟨x, hxR, hi⟩, ?_⟩
  intro hvD
  obtain ⟨y, hy, hj⟩ := (mem_embeddedFinset _ _ _).mp hvD
  obtain ⟨hyR, hyout⟩ := Finset.mem_sdiff.mp hy
  have hsub := closedCube_mono z (show R ≤ 20 * R by omega)
  have he := hhom.emb_inj x (hsub hxR) y (hsub hyR) (hi.trans hj.symm)
  apply hyout
  rw [← he, mem_openCube_iff_supDist_lt]
  exact ((AppA2OrderPropA14.mem_closedCube_iff_supDist z x b).mp hx).trans_lt hbR

/-- The single-shell log estimate suffices for the collapsed probability.
The set of marked vertices can be an arbitrary subset of the small cube. -/
theorem collapsedConnectProb_le_of_shell_log (hβ : 0 ≤ β)
    (hhom : IsHomogeneousInCube F ι β z (20 * R)) (hJF : J.IsSubgraph F)
    (hbR : b < R) (hB : B ⊆ embeddedFinset ι (closedCube z b))
    {s : ℝ} (hlog : ∀ K, IsCoupling 0 β K → ∀ S ⊆ closedCube z b, ∀ τ,
      |logOdds (couplingLaw K (closedCube z R) 0 : Measure _)
        S (closedCube z R \ openCube z R) τ| ≤ s) :
    (fgEdgeGraph J).collapsedConnectProb (embeddedFinset ι (closedCube z R))
      (embeddedFinset ι (closedCube z R \ openCube z R)) B ≤ (2 * s) ^ 2 := by
  let Λ := closedCube z R
  let D := Λ \ openCube z R
  let U := embeddedFinset ι Λ
  let L := embeddedFinset ι D
  have hΛ : Λ ⊆ closedCube z (20 * R) := closedCube_mono z (by omega)
  let f : Λ → U := fun x =>
    let h := hhom.emb_some x.1 (hΛ x.2)
    ⟨(ι x.1).get h, (mem_embeddedFinset _ _ _).mpr ⟨x.1, x.2, (Option.some_get h).symm⟩⟩
  have hf (x : Λ) : ι x.1 = some (f x).1 := (Option.some_get _).symm
  have hbij : Function.Bijective f := by
    constructor
    · intro x y h
      apply Subtype.ext
      apply hhom.emb_inj x.1 (hΛ x.2) y.1 (hΛ y.2)
      rw [hf x, hf y, h]
    · intro v
      obtain ⟨x, hx, hi⟩ := (mem_embeddedFinset ι Λ v.1).mp v.2
      exact ⟨⟨x, hx⟩, Subtype.ext (Option.some.inj ((hf ⟨x, hx⟩).symm.trans hi))⟩
  let e := Equiv.ofBijective f hbij
  have he (x : Λ) : ι x.1 = some (e x).1 := hf x
  have heq (x : Λ) (y : Site) (hy : y ∈ Λ) (hi : ι y = some (e x).1) : x.1 = y :=
    hhom.emb_inj _ (hΛ x.2) _ (hΛ hy) ((he x).trans hi.symm)
  let S := (closedCube z b).filter fun x => ∃ v ∈ B, ι x = some v
  have hS : S ⊆ closedCube z b := Finset.filter_subset _ _
  have hsmall : closedCube z b ⊆ Λ := closedCube_mono z hbR.le
  have hd : Disjoint S D := disjoint_inner_shell hS hbR
  have heS (x : Λ) : x.1 ∈ S ↔ (e x).1 ∈ B := by
    constructor
    · intro hx
      obtain ⟨v, hv, hi⟩ := (Finset.mem_filter.mp hx).2
      exact Option.some.inj (hi.symm.trans (he x)) ▸ hv
    · intro hv
      obtain ⟨y, hy, hi⟩ := (mem_embeddedFinset _ _ _).mp (hB hv)
      exact Finset.mem_filter.mpr ⟨(heq x y (hsmall hy) hi).symm ▸ hy, _, hv, he x⟩
  have heD (x : Λ) : x.1 ∈ D ↔ (e x).1 ∈ L := by
    rw [show L = embeddedFinset ι D from rfl, mem_embeddedFinset]
    refine ⟨fun h => ⟨_, h, he x⟩, ?_⟩
    rintro ⟨y, hy, hi⟩
    exact (heq x y (Finset.mem_sdiff.mp hy).1 hi).symm ▸ hy
  have hInt (x : Site) (hx : x ∈ Λ) : supDist x z < 20 * R := by
    have := (AppA2OrderPropA14.mem_closedCube_iff_supDist z x R).mp hx
    omega
  have hsub : (interiorGraph J U L).IsSubgraph F :=
    fun u v => (interiorGraph_sub J U L u v).trans (hJF u v)
  have hK := pullCoupling_valid hβ hhom hsub hInt e he
  exact collapsed_le_shell J e (embedded_shell_subset ι z R)
    (hB.trans (embedded_cube_interior hhom hbR)) (hS.trans hsmall) Finset.sdiff_subset
    hd heS heD (hlog _ hK S hS)

/-! ### Quantitative bound -/

private lemma collapsed_le_one (J : FiniteGraph V) (hLU : L ⊆ U) (hB : B ⊆ U \ L) :
    (fgEdgeGraph J).collapsedConnectProb U L B ≤ 1 := by
  have aux {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ((a - b) / (a + b)) ^ 2 ≤ 1 := by
    rw [← sq_abs, abs_div, abs_of_pos (add_pos ha hb)]
    have h : |a - b| / (a + b) ≤ 1 := by
      rw [div_le_iff₀ (add_pos ha hb), one_mul]
      exact (abs_sub a b).trans_eq (by rw [abs_of_pos ha, abs_of_pos hb])
    exact pow_le_one₀ (div_nonneg (abs_nonneg _) (add_pos ha hb).le) h
  exact (edgeGraph_collapsedConnectProb_le_sq_bias (fgEdgeGraph J) hLU hB).trans
    (aux (EdgeGraph.partFnOn_pos _ _ _ _) (EdgeGraph.partFnOn_pos _ _ _ _))

/-- Uniform in the finite graph, exterior, subgraph and marked subset at
one temperature. The threshold H bounds the radius of the homogeneous cube. -/
def CollapsedConnectBound (β H C C' p : ℝ) : Prop :=
  ∀ {W : Type*} [Fintype W] [DecidableEq W] [LinearOrder W] {F J : FiniteGraph W}
    {ι : Site → Option W} {z : Site} {R b : ℕ} {B : Finset W},
    IsHomogeneousInCube F ι β z (20 * R) → J.IsSubgraph F →
    ((20 * R : ℕ) : ℝ) ≤ H → 1 ≤ b → b < R → B ⊆ embeddedFinset ι (closedCube z b) →
    (fgEdgeGraph J).collapsedConnectProb (embeddedFinset ι (closedCube z R))
      (embeddedFinset ι (closedCube z R \ openCube z R)) B ≤ C * criticalA R / criticalA b ∧
    C * criticalA R / criticalA b ≤ C' * ((b : ℝ) / R) ^ p

/-- The lower exponent in the critical comparison can be chosen jointly
with other estimates. For comparable radii the upper comparison suffices. -/
theorem collapsedConnectProb_bound_of_exponent {Δ E δ p : ℝ}
    (hcrit : CriticalTheoryInputs Δ E) (hloc : LocalOrderedInputs δ)
    (hp : 1 < p) (hpΔ : p < 2 * Δ) :
    ∃ cstar C C' : ℝ, 0 < cstar ∧ 0 < C ∧ 0 < C' ∧
      ∀ᶠ β in 𝓝[>] criticalCoupling,
        CollapsedConnectBound β (cstar * (firstExcessScale β δ : ℝ)) C C' p := by
  obtain ⟨q, hΔq, hq⟩ := exists_between (show 2 * Δ < 3 / 2 by linarith [hcrit.delta_lt])
  obtain ⟨c, A, hc, hA, _, hratio⟩ := hcrit.critical_pair_bounds p q hp hpΔ hΔq hq
  obtain ⟨cstar, _, M, hstar, _, hM, hev⟩ := hloc.exists_cstar
  let C := max ((2 * M) ^ 2) (A * M ^ q)
  have hC : 0 < C := (by positivity : 0 < (2 * M) ^ 2).trans_le (le_max_left _ _)
  have hβ₀ : ∀ᶠ β : ℝ in 𝓝[>] criticalCoupling, 0 ≤ β :=
    eventually_mem_nhdsWithin.mono fun _ hβ => criticalCoupling_nonneg.trans hβ.le
  refine ⟨cstar, C, C * c⁻¹, hstar, hC, by positivity, ?_⟩
  filter_upwards [hev, hβ₀] with β hβ hnn
  intro W _ _ _ F J ι z R b B hhom hJF hmax hb hbR hB
  have hb' : 0 < (b : ℝ) := by positivity
  have hR : 0 < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hAb := hcrit.criticalA_pos b
  have hAR := hcrit.criticalA_pos R
  obtain ⟨hlo, hhi⟩ := hratio b R hb hbR.le
  constructor
  · by_cases hscale : M * b ≤ (R : ℝ)
    · have hmaxR := (Nat.cast_le.mpr (show R ≤ 20 * R by omega) :
        (R : ℝ) ≤ ((20 * R : ℕ) : ℝ)).trans hmax
      refine (collapsedConnectProb_le_of_shell_log hnn hhom hJF hbR hB
        (s := M * √(criticalA R / criticalA b)) ?_).trans ?_
      · intro K hK S hS τ
        have hsub := hS.trans (closedCube_mono z hbR.le)
        have hd := disjoint_inner_shell hS hbR
        refine (hβ.2.2.2 K hK _ _ _ 0 τ hsub Finset.sdiff_subset hd).1 z b R
          hb hscale hmaxR hS ?_
        intro x hx
        exact le_of_not_gt fun h =>
          (Finset.mem_sdiff.mp hx).2 ((mem_openCube_iff_supDist_lt z x R).mpr h)
      · rw [← mul_assoc, mul_pow, Real.sq_sqrt (div_nonneg hAR.le hAb.le), ← mul_div_assoc]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hAR.le) hAb.le
    · have hnear : (R : ℝ) / b ≤ M := (div_le_iff₀ hb').mpr (le_of_not_ge hscale)
      have hq₀ := (zero_lt_one.trans (hp.trans (hpΔ.trans hΔq))).le
      have hcomp : criticalA b / criticalA R ≤ C :=
        hhi.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hnear hq₀)
          hA.le).trans (le_max_right _ _))
      exact (collapsed_le_one J (embedded_shell_subset ι z R)
        (hB.trans (embedded_cube_interior hhom hbR))).trans
        ((one_le_div hAb).mpr ((div_le_iff₀ hAR).mp hcomp))
  · have hinv := one_div_le_one_div_of_le
      (by positivity : 0 < c * ((R : ℝ) / b) ^ p) hlo
    rw [one_div, inv_div, one_div, mul_inv, ← Real.inv_rpow (by positivity), inv_div] at hinv
    rw [mul_div_assoc, mul_assoc C]
    exact mul_le_mul_of_nonneg_left hinv hC.le

/-- Local collapsed connection estimate from the critical comparison and
the ordered local estimates alone. In particular it holds for 2 * b ≤ R. -/
theorem collapsedConnectProb_bound {Δ E δ : ℝ} (hcrit : CriticalTheoryInputs Δ E)
    (hloc : LocalOrderedInputs δ) :
    ∃ cstar C C' p : ℝ, 0 < cstar ∧ 0 < C ∧ 0 < C' ∧ 1 < p ∧ p < 2 * Δ ∧
      ∀ᶠ β in 𝓝[>] criticalCoupling,
        CollapsedConnectBound β (cstar * (firstExcessScale β δ : ℝ)) C C' p := by
  obtain ⟨p, hp, hpΔ⟩ := exists_between (show 1 < 2 * Δ by linarith [hcrit.delta_gt])
  obtain ⟨cstar, C, C', hstar, hC, hC', hev⟩ :=
    collapsedConnectProb_bound_of_exponent hcrit hloc hp hpΔ
  exact ⟨cstar, C, C', p, hstar, hC, hC', hp, hpΔ, hev⟩

end IsingOrderedGap.AppAB4
