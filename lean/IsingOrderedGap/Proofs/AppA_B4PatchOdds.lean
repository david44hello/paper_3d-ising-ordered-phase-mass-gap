-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_A6GhostBounds
public import IsingOrderedGap.Proofs.AppA2_OrderPropA14
import IsingOrderedGap.Proofs.Sec3_ThreeLawsComparison
import all IsingOrderedGap.Proofs.AppA2_OrderPropA14
import all IsingOrderedGap.Proofs.AppA_A6GhostBounds

@[expose] public section

open scoped Classical
open Filter Topology MeasureTheory

namespace IsingOrderedGap.AppAB4

open AppAFull AppA1Local261GProof AppA2OrderPropA14

/-! ### Spin-flip cancellation in a mixture of two-patch laws

`patchZ_ratio_bound` gives the normalized difference for arbitrary
subgraphs and `patchZ_log_bound` gives the log estimate for small patches.
Apply either with `h.critical` and `h.upstream.local_est`.

In each conditional law the two single-patch masses are allowed to differ
from their spin-symmetric reference values at first order. In the signed
sum of the four joint masses these two errors enter as a product. -/

private lemma patch_diff_le {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : |Real.log (a / b)| ≤ t) : |a - b| ≤ t * (a + b) := by
  have ht := (abs_nonneg _).trans h
  have aux (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hxy : -t ≤ Real.log (y / x)) :
      x - y ≤ t * (x + y) := by
    have h₁ := hxy.trans (Real.log_le_sub_one_of_pos (div_pos hy hx))
    have h₂ := (le_div_iff₀ hx).mp (show -t + 1 ≤ y / x by linarith only [h₁])
    linarith only [h₂, mul_nonneg ht hy.le]
  rw [abs_le] at h ⊢
  constructor
  · have := aux b a hb ha h.1
    linarith only [this]
  · apply aux a b ha hb
    rw [← inv_div, Real.log_inv]
    exact neg_le_neg h.2

private lemma patch_bias_le {a b c s : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h₁ : |Real.log (a / c)| ≤ s) (h₂ : |Real.log (b / c)| ≤ s) :
    |a - b| ≤ 2 * s * (a + b) := by
  apply patch_diff_le ha hb
  rw [← div_div_div_cancel_right₀ hc.ne' a b,
    Real.log_div (div_pos ha hc).ne' (div_pos hb hc).ne', two_mul]
  exact (abs_sub _ _).trans (add_le_add h₁ h₂)

/-- Four conditional masses with joint log errors at most `t` and
single-patch log errors at most `s` relative to sign-independent references.
The bound holds for all error sizes. -/
theorem patch_four_mass_bound (P : Bool → Bool → ℝ) (X Y : Bool → ℝ) (x y s t : ℝ)
    (hp : ∀ i j, 0 < P i j) (hx : ∀ i, 0 < X i) (hy : ∀ j, 0 < Y j)
    (hx₀ : 0 < x) (hy₀ : 0 < y)
    (hbX : ∀ i, |Real.log (X i / x)| ≤ s) (hbY : ∀ j, |Real.log (Y j / y)| ≤ s)
    (hxy : ∀ i j, |Real.log (P i j / (X i * Y j))| ≤ t) :
    |(P true true + P false false) - (P true false + P false true)| ≤
      (4 * t + 12 * s ^ 2) * (P true true + P false false + (P true false + P false true)) := by
  let A := P true true + P false false
  let B := P true false + P false true
  let M := (X true + X false) * (Y true + Y false)
  have hA : 0 ≤ A := (add_pos (hp _ _) (hp _ _)).le
  have hB : 0 ≤ B := (add_pos (hp _ _) (hp _ _)).le
  have hM : 0 ≤ M := (mul_pos (add_pos (hx _) (hx _)) (add_pos (hy _) (hy _))).le
  have ht := (abs_nonneg _).trans (hxy true true)
  change |A - B| ≤ (4 * t + 12 * s ^ 2) * (A + B)
  by_cases ht' : 1 / 2 ≤ t
  · have h₁ : 1 ≤ 4 * t + 12 * s ^ 2 := by linarith only [ht', sq_nonneg s]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hA, abs_of_nonneg hB]
    exact le_mul_of_one_le_left (add_nonneg hA hB) h₁
  have herr i j := abs_le.mp (patch_diff_le (hp i j) (mul_pos (hx i) (hy j)) (hxy i j))
  have h₁ := herr true true
  have h₂ := herr false false
  have h₃ := herr true false
  have h₄ := herr false true
  have hsum : M - (A + B) ≤ t * (A + B + M) := by
    unfold A B M
    linarith only [h₁.1, h₂.1, h₃.1, h₄.1]
  have hM' : M ≤ 3 * (A + B) := by
    have := mul_le_mul_of_nonneg_right (le_of_not_ge ht') (add_nonneg (add_nonneg hA hB) hM)
    linarith only [this, hsum]
  have hprod : |(X true - X false) * (Y true - Y false)| ≤ 4 * s ^ 2 * M := by
    rw [abs_mul]
    have hX := patch_bias_le (hx true) (hx false) hx₀ (hbX true) (hbX false)
    have hY := patch_bias_le (hy true) (hy false) hy₀ (hbY true) (hbY false)
    exact (mul_le_mul hX hY (abs_nonneg _) ((abs_nonneg _).trans hX)).trans_eq (by unfold M; ring)
  have he : |A - B| ≤ t * (A + B + M) + 4 * s ^ 2 * M := by
    unfold A B M
    unfold M at hprod
    rw [abs_le] at hprod ⊢
    constructor
    · linarith only [h₁.1, h₂.1, h₃.2, h₄.2, hprod.1]
    · linarith only [h₁.2, h₂.2, h₃.1, h₄.1, hprod.2]
  exact he.trans (by linarith only [mul_le_mul_of_nonneg_left hM' ht,
    mul_le_mul_of_nonneg_left hM' (sq_nonneg s)])

/-! ### Marginalize the complete assignment identity of A6 -/

private noncomputable abbrev latticeMass (K : Site → Site → ℝ) (Λ : Finset Site)
    (g : Site → ℝ) := assignmentMass (couplingLaw K Λ g : Measure (Site → Bool))

private def pasteOn (B : Finset Site) (α δ : Site → Bool) : Site → Bool :=
  fun x => if x ∈ B then α x else δ x

private lemma mass_agree {μ : Measure (Site → Bool)} {S : Finset Site} {α δ : Site → Bool}
    (h : ∀ x ∈ S, α x = δ x) : assignmentMass μ S α = assignmentMass μ S δ := by
  unfold assignmentMass
  congr 1
  ext σ
  exact forall_congr' fun x => imp_congr_right fun hx => by rw [h x hx]

private lemma latticeMass_expand (K : Site → Site → ℝ) (Λ : Finset Site) (g : Site → ℝ)
    {S B D : Finset Site} (hS : S ⊆ B) (hB : B ⊆ Λ) (hD : D ⊆ Λ) (hBD : Disjoint B D)
    (α : Site → Bool) :
    latticeMass K Λ g (S ∪ D) α =
      ∑ a ∈ Finset.univ.filter (fun a : B → Bool => ∀ x ∈ S, extend B a x = α x),
        latticeMass K Λ g (B ∪ D) (pasteOn B (extend B a) α) := by
  unfold latticeMass
  rw [(assignmentMass_couplingLaw_eq K Λ _ g α (Finset.union_subset (hS.trans hB) hD)).1]
  simp_rw [fun τ => (assignmentMass_couplingLaw_eq K Λ _ g τ (Finset.union_subset hB hD)).1]
  unfold gibbsMean
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  let a₀ : B → Bool := fun x => extend Λ σ x.val
  have h₀ (x : Site) (hx : x ∈ B) : extend B a₀ x = extend Λ σ x := by
    simp only [extend, hx, dite_true, a₀]
  have he (a : B → Bool) :
      (∀ x ∈ B ∪ D, extend Λ σ x = pasteOn B (extend B a) α x) ↔
        a = a₀ ∧ ∀ x ∈ D, extend Λ σ x = α x := by
    constructor
    · intro h
      constructor
      · funext ⟨x, hx⟩
        have h' := h x (Finset.mem_union_left _ hx)
        rw [pasteOn, ite_eq_left hx, ← h₀ x hx] at h'
        simpa [extend, hx] using h'.symm
      · intro x hx
        simpa only [pasteOn, ite_eq_right (Finset.disjoint_right.mp hBD hx)] using
          h x (Finset.mem_union_right _ hx)
    · rintro ⟨rfl, hd⟩ x hx
      rcases Finset.mem_union.mp hx with hb | hd'
      · rw [pasteOn, ite_eq_left hb, h₀ x hb]
      · rw [pasteOn, ite_eq_right (Finset.disjoint_right.mp hBD hd'), hd x hd']
  have hsd :
      (∀ x ∈ S ∪ D, extend Λ σ x = α x) ↔
      (∀ x ∈ S, extend B a₀ x = α x) ∧ (∀ x ∈ D, extend Λ σ x = α x) := by
    rw [Finset.forall_mem_union]
    exact and_congr (forall_congr' fun x => imp_congr_right fun hx => by rw [h₀ x (hS hx)]) Iff.rfl
  simp only [he, hsd]
  rw [Finset.sum_filter, Finset.sum_eq_single a₀]
  · simp only [true_and, mul_ite, mul_one, mul_zero, ite_and]
  · intro a _ ha
    simp [ha]
  · simp

/-- Equality on every assignment to B determines every subpatch law, including
when the second law is conditioned on a fixed assignment to D. -/
private lemma marginalize_shell (K : Site → Site → ℝ) (Λ U : Finset Site) (g : Site → ℝ)
    {S B D : Finset Site} (hS : S ⊆ B) (hB : B ⊆ U) (hU : U ⊆ Λ)
    (hD : D ⊆ Λ) (hBD : Disjoint B D) (δ : Site → Bool)
    (h : ∀ α, latticeMass K U g B α =
      latticeMass K Λ 0 (B ∪ D) (pasteOn B α δ) / latticeMass K Λ 0 D δ)
    (α : Site → Bool) :
    latticeMass K U g S α =
      latticeMass K Λ 0 (S ∪ D) (pasteOn B α δ) / latticeMass K Λ 0 D δ := by
  have h1 := latticeMass_expand K U g hS hB (Finset.empty_subset U) (by simp) α
  rw [Finset.union_empty, Finset.union_empty] at h1
  have h2 := latticeMass_expand K Λ 0 hS (hB.trans hU) hD hBD (pasteOn B α δ)
  have hfilter : (fun a : B → Bool => ∀ x ∈ S, extend B a x = pasteOn B α δ x) =
      (fun a : B → Bool => ∀ x ∈ S, extend B a x = α x) := by
    funext a
    exact propext (forall_congr' fun x => imp_congr_right fun hx => by rw [pasteOn, ite_eq_left (hS hx)])
  rw [h1, h2, Finset.sum_div]
  refine Finset.sum_congr (Finset.filter_congr (fun a _ => ?_)) ?_
  · exact (iff_of_eq (congrFun hfilter a)).symm
  intro a _
  rw [h]
  congr 2
  funext x
  by_cases hx : x ∈ B <;> simp [pasteOn, hx]

/-! ### The conditional field in the open cube -/

variable {V : Type} [Fintype V] [DecidableEq V]

private abbrev patchInterior (ι : Site → Option V) (U : Finset Site) (v : V) : Prop :=
  ∃ x ∈ U, ι x = some v

private noncomputable def patchCoupling (J : FiniteGraph V) (ι : Site → Option V)
    (Λ : Finset Site) (x y : Site) : ℝ :=
  if Adjacent x y ∧ x ∈ Λ ∧ y ∈ Λ then
    match ι x, ι y with
    | some u, some v => J.J u v
    | _, _ => 0
  else 0

/-- Relabel the actual interior of the graph, retaining its induced field.
No restrictions are needed on the spins or bonds of the exterior. -/
private lemma patch_conditional_field (F J : FiniteGraph V) (ι : Site → Option V)
    {β : ℝ} {z : Site} {r : ℕ} (hJF : J.IsSubgraph F) (hHom : IsHomogeneousInCube F ι β z r)
    {U Λ : Finset Site} (hU : U ⊆ Λ) (hΛ : Λ ⊆ closedCube z r)
    (hInt : ∀ x ∈ U, supDist x z < r)
    (η : {v : V // ¬ patchInterior ι U v} → Bool) :
    ∃ g : Site → ℝ, ∀ S ⊆ U, ∀ α : Site → Bool,
      condMeanOn J (patchInterior ι U) (fun σ => if innerCubeEvent ι S α σ then 1 else 0) η =
        latticeMass (patchCoupling J ι Λ) U g S α := by
  let p := patchInterior ι U
  let f : U → {v : V // p v} := fun x =>
    let h := hHom.emb_some x.1 (hΛ (hU x.2))
    ⟨(ι x.1).get h, ⟨x.1, x.2, (Option.some_get h).symm⟩⟩
  have hf (x : U) : ι x.1 = some (f x).1 := (Option.some_get _).symm
  have hbij : Function.Bijective f := by
    constructor
    · intro x y he
      apply Subtype.ext
      apply hHom.emb_inj x.1 (hΛ (hU x.2)) y.1 (hΛ (hU y.2))
      rw [hf x, hf y, he]
    · rintro ⟨v, x, hx, he⟩
      exact ⟨⟨x, hx⟩, Subtype.ext (Option.some.inj ((hf ⟨x, hx⟩).symm.trans he))⟩
  let e := Equiv.ofBijective f hbij
  have he (x : U) : ι x.1 = some (e x).1 := hf x
  have hK (x y : U) : J.J (e x).1 (e y).1 = patchCoupling J ι Λ x.1 y.1 := by
    unfold patchCoupling
    by_cases ha : Adjacent x.1 y.1
    · rw [ite_eq_left ⟨ha, hU x.2, hU y.2⟩, he x, he y]
    rw [ite_eq_right (fun h => ha h.1)]
    refine le_antisymm ((hJF _ _).trans ?_) (J.nonneg _ _)
    rw [hHom.interior_bonds x.1 (hInt _ x.2) _ (he x)]
    refine le_of_eq (ite_eq_right ?_)
    rintro ⟨y', hy', hι, hadj⟩
    have hy := hHom.emb_inj y' hy' y.1 (hΛ (hU y.2)) (hι.trans (he y).symm)
    exact ha (hy ▸ hadj)
  let G := inducedField p J.J (fun _ => 0) η
  let g : Site → ℝ := fun x => if hx : x ∈ U then G (e ⟨x, hx⟩) else 0
  have hg (x : U) : G (e x) = g x.1 := by simp [g, x.2]
  refine ⟨g, ?_⟩
  intro S hS α
  unfold latticeMass
  rw [(assignmentMass_couplingLaw_eq _ U _ g α hS).1]
  let join := (Equiv.piEquivPiSubtypeProd p (fun _ => Bool)).symm
  have hjoin (ξ : {v : V // p v} → Bool) (x : U) :
      join (ξ, η) (e x).1 = ξ (e x) := by
    simp [join, Equiv.piEquivPiSubtypeProd, (e x).2]
  refine gibbsMean_iso_field e _ _ _ _
    (fun σ => if ∀ x ∈ S, extend U σ x = α x then 1 else 0)
    (fun ξ => if innerCubeEvent ι S α (join (ξ, η)) then 1 else 0) hK hg ?_
  intro ξ
  have hiff : innerCubeEvent ι S α (join (ξ, η)) ↔
      ∀ x ∈ S, extend U (fun a => ξ (e a)) x = α x := by
    constructor
    · intro h x hx
      have h' := h x hx _ (he ⟨x, hS hx⟩)
      rw [hjoin] at h'
      simpa only [extend, dite_eq_left (hS hx)] using h'
    · intro h x hx v hv
      have h' : v = (e ⟨x, hS hx⟩).1 := Option.some.inj (hv.symm.trans (he ⟨x, hS hx⟩))
      rw [h', hjoin]
      simpa only [extend, dite_eq_left (hS hx)] using h x hx
  simp only [hiff]

private lemma free_patch_flip (K : Site → Site → ℝ) {Λ S : Finset Site} (hS : S ⊆ Λ)
    (i : Bool) :
    latticeMass K Λ 0 S (fun _ => i) = latticeMass K Λ 0 S (fun _ => true) := by
  cases i with
  | true => rfl
  | false =>
    unfold latticeMass
    rw [(assignmentMass_couplingLaw_eq_local _ _ _ _ hS).1,
      (assignmentMass_couplingLaw_eq_local _ _ _ _ hS).1]
    let flip : (Λ → Bool) → (Λ → Bool) := fun σ v => !σ v
    have hf : Function.Involutive flip := fun σ => by funext v; simp [flip]
    unfold gibbsMean
    congr 1
    rw [← Equiv.sum_comp hf.toPerm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hw : weight (fun u v : Λ => K u.1 v.1) (fun _ => 0) (flip σ) =
        weight (fun u v : Λ => K u.1 v.1) (fun _ => 0) σ := by
      simpa [flip] using weight_flip (fun u v : Λ => K u.1 v.1) (fun _ => (0 : ℝ)) σ
    have he : (∀ x ∈ S, extend Λ (flip σ) x = false) ↔ (∀ x ∈ S, extend Λ σ x = true) :=
      forall_congr' fun x => imp_congr_right fun hx => by simp [extend, hS hx, flip]
    simp only [Function.Involutive.coe_toPerm, hw, he]

private lemma patch_shell_bias {K : Site → Site → ℝ} {Λ U B D : Finset Site}
    (hB : B ⊆ U) (hU : U ⊆ Λ) (hD : D ⊆ Λ) (hBD : Disjoint B D) (δ : Site → Bool)
    (g : Site → ℝ) (hmarkov : ∀ α, latticeMass K U g B α =
      latticeMass K Λ 0 (B ∪ D) (pasteOn B α δ) / latticeMass K Λ 0 D δ)
    {S : Finset Site} (hS : S ⊆ B) {s : ℝ}
    (hlog : ∀ τ, |logOdds (couplingLaw K Λ 0 : Measure _) S D τ| ≤ s)
    (i : Bool) :
    |Real.log (latticeMass K U g S (fun _ => i) /
      latticeMass K Λ 0 S (fun _ => true))| ≤ s := by
  let τ := pasteOn B (fun _ => i) δ
  have h₁ : latticeMass K Λ 0 S τ = latticeMass K Λ 0 S (fun _ => i) :=
    mass_agree fun x hx => by simp [τ, pasteOn, hS hx]
  have h₂ : latticeMass K Λ 0 D τ = latticeMass K Λ 0 D δ :=
    mass_agree fun x hx => by simp [τ, pasteOn, Finset.disjoint_right.mp hBD hx]
  have h := hlog τ
  change |Real.log (latticeMass K Λ 0 (S ∪ D) τ /
    (latticeMass K Λ 0 S τ * latticeMass K Λ 0 D τ))| ≤ s at h
  rw [h₁, h₂, free_patch_flip K (hS.trans (hB.trans hU)) i, mul_comm] at h
  rw [marginalize_shell K Λ U g hS hB hU hD hBD δ hmarkov, ← div_mul_eq_div_div]
  exact h

private def signPair (S : Finset Site) (i j : Bool) : Site → Bool :=
  fun q => if q ∈ S then i else j

private lemma patch_joint_error {K : Site → Site → ℝ} {U X Y : Finset Site}
    {g : Site → ℝ} {t : ℝ} (hd : Disjoint X Y)
    (h : ∀ τ, |logOdds (couplingLaw K U g : Measure _) X Y τ| ≤ t)
    (i j : Bool) :
    |Real.log (latticeMass K U g (X ∪ Y) (signPair X i j) /
      (latticeMass K U g X (fun _ => i) * latticeMass K U g Y (fun _ => j)))| ≤ t := by
  have hx : latticeMass K U g X (signPair X i j) = latticeMass K U g X (fun _ => i) :=
    mass_agree fun x hx => by simp [signPair, hx]
  have hy : latticeMass K U g Y (signPair X i j) = latticeMass K U g Y (fun _ => j) :=
    mass_agree fun x hy => by simp [signPair, Finset.disjoint_right.mp hd hy]
  rw [← hx, ← hy]
  exact h (signPair X i j)

/-! ### Summing over exterior configurations -/

/-- Unnormalized mass with the specified constant signs on X and Y. -/
noncomputable def patchZ (J : FiniteGraph V) (X Y : Finset V) (i j : Bool) : ℝ :=
  ∑ σ : V → Bool, if (∀ v ∈ X, σ v = i) ∧ (∀ w ∈ Y, σ w = j) then
    weight J.J 0 σ else 0

/-- The corresponding probability after the exterior of p is fixed. -/
noncomputable def condPatch (J : FiniteGraph V) (X Y : Finset V) (p : V → Prop)
    [DecidablePred p] (η : {v // ¬ p v} → Bool) (i j : Bool) : ℝ :=
  condMeanOn J p (fun σ => if (∀ v ∈ X, σ v = i) ∧ (∀ w ∈ Y, σ w = j) then 1 else 0) η

theorem patchZ_flip (J : FiniteGraph V) (X Y : Finset V) (i j : Bool) :
    patchZ J X Y i j = patchZ J X Y (!i) (!j) := by
  have hflip : Function.Involutive (fun (σ : V → Bool) v => !σ v) :=
    fun σ => by funext v; simp
  unfold patchZ
  rw [← Equiv.sum_comp hflip.toPerm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hw : weight J.J 0 (fun v => !σ v) = weight J.J 0 σ := by
    have h := weight_flip J.J (fun _ => (0 : ℝ)) σ
    simp only [neg_zero] at h
    exact h
  have hs (v : V) (b : Bool) : ((!σ v) = b) ↔ (σ v = !b) := by cases σ v <;> cases b <;> decide
  simp only [Function.Involutive.coe_toPerm, hs, hw]

theorem patchZ_nonneg (J : FiniteGraph V) (X Y : Finset V) (i j : Bool) :
    0 ≤ patchZ J X Y i j := by
  apply Finset.sum_nonneg
  intro σ _
  split
  · exact (weight_pos _ _ _).le
  · exact le_rfl

theorem patchZ_pp_pos (J : FiniteGraph V) (X Y : Finset V) : 0 < patchZ J X Y true true := by
  unfold patchZ
  refine Finset.sum_pos' (fun σ _ => ?_) ⟨fun _ => true, Finset.mem_univ _, ?_⟩
  · split
    · exact (weight_pos _ _ _).le
    · exact le_rfl
  · rw [ite_eq_left ⟨fun _ _ => rfl, fun _ _ => rfl⟩]
    exact weight_pos _ _ _

private noncomputable def shellWeight (J : FiniteGraph V) (p : V → Prop) [DecidablePred p]
    (η : {v // ¬ p v} → Bool) : ℝ :=
  outerWeight p J.J 0 η *
    partitionFn (fun u v : {v // p v} => J.J u.1 v.1) (inducedField p J.J (fun _ => 0) η)

private lemma patchZ_split (J : FiniteGraph V) (X Y : Finset V) (p : V → Prop) [DecidablePred p]
    (i j : Bool) :
    patchZ J X Y i j = ∑ η, shellWeight J p η * condPatch J X Y p η i j := by
  let join := (Equiv.piEquivPiSubtypeProd p (fun _ => Bool)).symm
  let K := fun u v : {v // p v} => J.J u.1 v.1
  have hin (ξ η) (u : {v // p v}) : join (ξ, η) u = ξ u := by
    simp [join, Equiv.piEquivPiSubtypeProd, u.2]
  have hout (ξ η) (u : {v // ¬ p v}) : join (ξ, η) u = η u := by
    simp [join, Equiv.piEquivPiSubtypeProd, u.2]
  have hw (ξ η) : weight J.J 0 (join (ξ, η)) = outerWeight p J.J 0 η *
      weight K (inducedField p J.J (fun _ => 0) η) ξ := by
    have h := quadratic_split p J.J J.symm 0 (fun v => spin (join (ξ, η) v))
    simp only [hin, hout] at h
    rw [weight, interaction, h, Real.exp_add, mul_comm]
    rfl
  unfold patchZ
  rw [← Equiv.sum_comp join, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun η _ => ?_
  unfold shellWeight condPatch condMeanOn gibbsMean
  dsimp only
  rw [mul_assoc, mul_div_cancel₀ _ (partitionFn_pos K (inducedField p J.J (fun _ => 0) η)).ne',
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [hw]
  simp only [mul_ite, mul_one, mul_zero]
  rfl

/-- Average the signed four-mass bound and use spin-flip symmetry only
after summing over the actual exterior weights. -/
theorem patchZ_le_of_conditional (J : FiniteGraph V) (X Y : Finset V)
    (p : V → Prop) [DecidablePred p] (C : ℝ)
    (h : ∀ η : {v // ¬ p v} → Bool, let P := condPatch J X Y p η
      |(P true true + P false false) - (P true false + P false true)| ≤
        C * (P true true + P false false + (P true false + P false true))) :
    |patchZ J X Y true true - patchZ J X Y true false| /
      (patchZ J X Y true true + patchZ J X Y true false) ≤ C := by
  let Z := patchZ J X Y
  have he : |(Z true true + Z false false) - (Z true false + Z false true)| ≤
      C * (Z true true + Z false false + (Z true false + Z false true)) := by
    unfold Z
    simp only [patchZ_split J X Y p, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun η _ => ?_)
    have hw : 0 ≤ shellWeight J p η :=
      mul_nonneg (Real.exp_pos _).le (partitionFn_pos _ _).le
    simp only [← mul_add, ← mul_sub, abs_mul, abs_of_nonneg hw]
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (h η) hw
  have hf : Z false false = Z true true := patchZ_flip J X Y false false
  have hg : Z false true = Z true false := patchZ_flip J X Y false true
  rw [hf, hg, abs_le] at he
  rw [div_le_iff₀ (add_pos_of_pos_of_nonneg (patchZ_pp_pos J X Y) (patchZ_nonneg J X Y _ _)),
    abs_le]
  change -(C * (Z true true + Z true false)) ≤ Z true true - Z true false ∧
    Z true true - Z true false ≤ C * (Z true true + Z true false)
  constructor <;> linarith only [he.1, he.2]

private lemma condPatch_event {X Y : Finset V} {S T : Finset Site} (J : FiniteGraph V)
    (ι : Site → Option V) (hX : ∀ v, v ∈ X ↔ ∃ x ∈ S, ι x = some v)
    (hY : ∀ v, v ∈ Y ↔ ∃ y ∈ T, ι y = some v) (hd : Disjoint S T)
    (p : V → Prop) [DecidablePred p] (η : {v // ¬ p v} → Bool) (i j : Bool) :
    condPatch J X Y p η i j =
      condMeanOn J p (fun σ =>
        if innerCubeEvent ι (S ∪ T) (signPair S i j) σ then 1 else 0) η := by
  unfold condPatch
  congr 1
  funext σ
  have hiff : innerCubeEvent ι (S ∪ T) (signPair S i j) σ ↔
      (∀ v ∈ X, σ v = i) ∧ (∀ w ∈ Y, σ w = j) := by
    constructor
    · intro h
      constructor
      · intro v hv
        obtain ⟨x, hx, he⟩ := (hX v).mp hv
        simpa [signPair, hx] using h x (Finset.mem_union_left _ hx) v he
      · intro w hw
        obtain ⟨y, hy, he⟩ := (hY w).mp hw
        simpa [signPair, Finset.disjoint_right.mp hd hy] using h y (Finset.mem_union_right _ hy) w he
    · rintro ⟨hx, hy⟩ u hu v hv
      rcases Finset.mem_union.mp hu with hs | ht
      · simpa [signPair, hs] using hx v ((hX v).mpr ⟨u, hs, hv⟩)
      · simpa [signPair, Finset.disjoint_right.mp hd ht] using hy v ((hY v).mpr ⟨u, ht, hv⟩)
  simp only [hiff]

/-- Direct finite form of the double-patch estimate. The two shell log
bounds are evaluated in the free cube. The mutual log bound is evaluated
on the open cube and may use any external field. -/
theorem patchZ_le_of_local_odds {F J : FiniteGraph V} {ι : Site → Option V}
    {β : ℝ} {z : Site} {R : ℕ} (hR : 1 ≤ R) (hJF : J.IsSubgraph F)
    (hHom : IsHomogeneousInCube F ι β z (20 * R))
    {X Y : Finset V} {S T : Finset Site}
    (hX : ∀ v, v ∈ X ↔ ∃ x ∈ S, ι x = some v)
    (hY : ∀ v, v ∈ Y ↔ ∃ y ∈ T, ι y = some v)
    (hS : S ⊆ closedCube z (8 * R)) (hT : T ⊆ closedCube z (8 * R))
    (hd : Disjoint S T) {s t : ℝ}
    (hlog : ∀ K, IsCoupling 0 β K →
      let Λ := closedCube z (16 * R)
      let U := openCube z (16 * R)
      let D := Λ \ U
      (∀ τ, |logOdds (couplingLaw K Λ 0 : Measure _) S D τ| ≤ s) ∧
      (∀ τ, |logOdds (couplingLaw K Λ 0 : Measure _) T D τ| ≤ s) ∧
      (∀ g τ, |logOdds (couplingLaw K U g : Measure _) S T τ| ≤ t)) :
    |patchZ J X Y true true - patchZ J X Y true false| /
      (patchZ J X Y true true + patchZ J X Y true false) ≤ 4 * t + 12 * s ^ 2 := by
  let Λ := closedCube z (16 * R)
  let U := openCube z (16 * R)
  let B := closedCube z (8 * R)
  let D := Λ \ U
  let K := patchCoupling J ι Λ
  let p := patchInterior ι U
  have hB : B ⊆ U := by
    intro x hx
    have := (AppA2OrderPropA14.mem_closedCube_iff_supDist z x (8 * R)).mp hx
    exact (mem_openCube_iff_supDist_lt z x _).mpr (by omega)
  have hU : U ⊆ Λ := fun x hx =>
    mem_closedCube_of_supDist_le ((mem_openCube_iff_supDist_lt z x _).mp hx).le
  have hΛ : Λ ⊆ closedCube z (20 * R) := closedCube_mono z (by omega)
  have hInt : ∀ x ∈ U, supDist x z < 20 * R := fun x hx =>
    ((mem_openCube_iff_supDist_lt z x (16 * R)).mp hx).trans (by omega)
  have hBD : Disjoint B D := Finset.disjoint_left.mpr fun _ hx hd' =>
    (Finset.mem_sdiff.mp hd').2 (hB hx)
  obtain ⟨hK, hmarkov⟩ := subgraph_condMeanOn_eq_assignmentMass_ratio F J ι β z R hR hJF hHom
  obtain ⟨h₁, h₂, h₃⟩ := hlog K hK
  apply patchZ_le_of_conditional J X Y p
  intro η P
  obtain ⟨g, hg⟩ := patch_conditional_field F J ι hJF hHom hU hΛ hInt η
  let δ := extSiteConfig ι p η
  have hm (α : Site → Bool) : latticeMass K U g B α =
      latticeMass K Λ 0 (B ∪ D) (pasteOn B α δ) / latticeMass K Λ 0 D δ := by
    have he : latticeMass K Λ 0 D (pasteOn B α δ) = latticeMass K Λ 0 D δ :=
      mass_agree fun x hx => by simp [pasteOn, Finset.disjoint_right.mp hBD hx]
    rw [← he, ← hg B hB α]
    exact hmarkov α η
  have hSU := hS.trans hB
  have hTU := hT.trans hB
  have hST := Finset.union_subset hSU hTU
  have hP (i j : Bool) :
      P i j = latticeMass K U g (S ∪ T) (signPair S i j) :=
    (condPatch_event J ι hX hY hd p η i j).trans (hg _ hST _)
  refine patch_four_mass_bound P (fun i => latticeMass K U g S (fun _ => i))
    (fun j => latticeMass K U g T (fun _ => j))
    (latticeMass K Λ 0 S (fun _ => true)) (latticeMass K Λ 0 T (fun _ => true)) s t
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j
    rw [hP]
    exact (assignmentMass_couplingLaw_eq K U _ g _ hST).2
  · exact fun i => (assignmentMass_couplingLaw_eq K U _ g _ hSU).2
  · exact fun j => (assignmentMass_couplingLaw_eq K U _ g _ hTU).2
  · exact (assignmentMass_couplingLaw_eq K Λ _ 0 _ (hSU.trans hU)).2
  · exact (assignmentMass_couplingLaw_eq K Λ _ 0 _ (hTU.trans hU)).2
  · exact patch_shell_bias hB hU Finset.sdiff_subset hBD δ g hm hS h₁
  · exact patch_shell_bias hB hU Finset.sdiff_subset hBD δ g hm hT h₂
  · intro i j
    rw [hP]
    exact patch_joint_error hd (h₃ g) i j

/-! ### Embedded patches and the quantitative estimate -/

/-- Each vertex has a lattice representative in both the working cube
and the radius-b patch. The patch may be any subset, including empty. -/
def EmbeddedPatch (ι : Site → Option V) (z x : Site) (R b : ℕ) (X : Finset V) : Prop :=
  ∀ v ∈ X, ∃ q ∈ closedCube z (8 * R), q ∈ closedCube x b ∧ ι q = some v

variable {ι : Site → Option V} {z x y : Site} {R b : ℕ} {X Y : Finset V}

omit [Fintype V] [DecidableEq V] in
theorem EmbeddedPatch.mono {A : Finset V} (h : EmbeddedPatch ι z x R b X) (ha : A ⊆ X) :
    EmbeddedPatch ι z x R b A := fun v hv => h v (ha hv)

omit [Fintype V] in
private lemma EmbeddedPatch.representatives (h : EmbeddedPatch ι z x R b X) :
    ∃ S : Finset Site, S ⊆ closedCube z (8 * R) ∧ S ⊆ closedCube x b ∧
      ∀ v, v ∈ X ↔ ∃ u ∈ S, ι u = some v := by
  let S := (closedCube z (8 * R)).filter (fun q => q ∈ closedCube x b ∧ ∃ v ∈ X, ι q = some v)
  refine ⟨S, Finset.filter_subset _ _, fun _ hq => (Finset.mem_filter.mp hq).2.1, ?_⟩
  intro v
  constructor
  · intro hv
    obtain ⟨q, hq, hqx, he⟩ := h v hv
    exact ⟨q, Finset.mem_filter.mpr ⟨hq, hqx, v, hv, he⟩, he⟩
  · rintro ⟨q, hq, he⟩
    obtain ⟨w, hw, he'⟩ := (Finset.mem_filter.mp hq).2.2
    exact Option.some.inj (he'.symm.trans he) ▸ hw

omit [Fintype V] [DecidableEq V] in
private lemma EmbeddedPatch.center (h : EmbeddedPatch ι z x R b X)
    (hne : X.Nonempty) (hb : b ≤ R) : supDist x z ≤ 9 * R := by
  obtain ⟨v, hv⟩ := hne
  obtain ⟨q, hq, hqx, _⟩ := h v hv
  have h₁ := (AppA2OrderPropA14.mem_closedCube_iff_supDist z q _).mp hq
  have h₂ := (AppA2OrderPropA14.mem_closedCube_iff_supDist x q _).mp hqx
  rw [AppA2OrderPropA14.supDist_symm] at h₂
  have h₃ := AppA2OrderPropA14.supDist_triangle x q z
  omega

private lemma patch_shell_dist (hx : supDist x z ≤ 9 * R) :
    ∀ d ∈ closedCube z (16 * R) \ openCube z (16 * R), R ≤ supDist d x := by
  intro d hd
  have h₁ := (Finset.mem_sdiff.mp hd).2
  rw [mem_openCube_iff_supDist_lt] at h₁
  have h₂ := AppA2OrderPropA14.supDist_triangle d x z
  omega

private lemma patch_disjoint {S T : Finset Site}
    (hS : S ⊆ closedCube x b) (hT : T ⊆ closedCube y b)
    (hsep : 2 * b < supDist x y) : Disjoint S T := by
  apply Finset.disjoint_left.mpr
  intro q hs ht
  have h₁ := (AppA2OrderPropA14.mem_closedCube_iff_supDist x q b).mp (hS hs)
  have h₂ := (AppA2OrderPropA14.mem_closedCube_iff_supDist y q b).mp (hT ht)
  rw [AppA2OrderPropA14.supDist_symm] at h₁
  have h₃ := AppA2OrderPropA14.supDist_triangle x q y
  omega

theorem patchZ_ratio_le_one (J : FiniteGraph V) (X Y : Finset V) :
    |patchZ J X Y true true - patchZ J X Y true false| /
      (patchZ J X Y true true + patchZ J X Y true false) ≤ 1 := by
  rw [div_le_iff₀ (add_pos_of_pos_of_nonneg (patchZ_pp_pos J X Y)
    (patchZ_nonneg J X Y _ _)), one_mul]
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (patchZ_nonneg J X Y true true),
    abs_of_nonneg (patchZ_nonneg J X Y true false)])

private lemma patchZ_empty (J : FiniteGraph V) (he : X = ∅ ∨ Y = ∅) :
    patchZ J X Y true true = patchZ J X Y true false := by
  rcases he with rfl | rfl
  · rw [patchZ_flip J ∅ Y true true]
    simp [patchZ]
  · simp [patchZ]

private lemma patch_scales {C M : ℝ} (hC : 0 < C) (hM : 1 ≤ M)
    (hb : 1 ≤ b) (hsmall : M * (C + 3) * b < (R : ℝ))
    (hsep : (R : ℝ) ≤ M * supDist x y) :
    b ≤ R ∧ 2 * b < supDist x y ∧ C * b ≤ (R : ℝ) ∧ C * b ≤ (supDist x y : ℝ) := by
  have hM' : 0 < M := zero_lt_one.trans_le hM
  rw [mul_assoc] at hsmall
  have h₁ := (mul_lt_mul_iff_right₀ hM').mp (hsmall.trans_le hsep)
  have h₂ := (le_mul_of_one_le_left (by positivity : 0 ≤ (C + 3) * (b : ℝ)) hM).trans hsmall.le
  have h₃ : 0 < (b : ℝ) := by positivity
  have h₄ := mul_pos hC h₃
  refine ⟨?_, ?_, by linarith only [h₂, h₃], by linarith only [h₁, h₃]⟩
  · exact_mod_cast (show (b : ℝ) ≤ R by linarith only [h₂, h₃, h₄])
  · exact_mod_cast (show 2 * (b : ℝ) < supDist x y by linarith only [h₁, h₃, h₄])

/-- Uniformity at a single temperature. The threshold H controls the
homogeneous cube, and M is a fixed allowance in the lower bound on
the centre separation. -/
def PatchOddsBound (β H M C : ℝ) : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] {F J : FiniteGraph W} {ι : Site → Option W}
    {z x y : Site} {R b : ℕ} {X Y : Finset W},
    IsHomogeneousInCube F ι β z (20 * R) → J.IsSubgraph F →
    1 ≤ R → ((20 * R : ℕ) : ℝ) ≤ H → 1 ≤ b → (R : ℝ) ≤ M * supDist x y →
    EmbeddedPatch ι z x R b X → EmbeddedPatch ι z y R b Y →
    |patchZ J X Y true true - patchZ J X Y true false| /
      (patchZ J X Y true true + patchZ J X Y true false) ≤ C * criticalA R / criticalA b

/-- Quantitative double-patch odds of Appendix A (J3) on arbitrary subgraphs.
Only critical scale comparison and the two finite-graph estimates of
Ordered, Theorem 2.5(iv), enter. For radii comparable to R or larger,
the elementary bound by one already suffices. -/
theorem patchZ_ratio_bound {Δ E δ : ℝ} (hcrit : CriticalTheoryInputs Δ E)
    (hloc : LocalOrderedInputs δ) (M : ℝ) (hM : 1 ≤ M) :
    ∃ cstar C : ℝ, 0 < cstar ∧ 0 < C ∧
      ∀ᶠ β in 𝓝[>] criticalCoupling,
        PatchOddsBound β (cstar * (firstExcessScale β δ : ℝ)) M C := by
  obtain ⟨cstar, _, C, hcstar, _, hC, hev⟩ := hloc.exists_cstar
  obtain ⟨p, a, A, _, _, ha, _, _, hcomp⟩ :=
    Sec3ThreeLawsComparison.exists_criticalA_ratio_bound hcrit
  let m := M * (C + 3)
  have hMm : M ≤ m := le_mul_of_one_le_right (zero_le_one.trans hM) (by linarith)
  have hm := hM.trans hMm
  let K := max a⁻¹ (A * m ^ p)
  have hK : 0 < K := (inv_pos.mpr ha).trans_le (le_max_left _ _)
  let D := K + (4 * C * K + 12 * C ^ 2)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨cstar, D, hcstar, hD, ?_⟩
  filter_upwards [hev] with β hβ
  intro W _ _ F J ι z x y R b X Y hhom hJF hR hmax hb hdist hX hY
  have hRpos := hcrit.criticalA_pos R
  have hbpos := hcrit.criticalA_pos b
  by_cases hsmall : m * b < (R : ℝ)
  swap
  · have hcmp : criticalA b ≤ K * criticalA R := hcomp m hm R b hR hb (le_of_not_gt hsmall)
    refine (patchZ_ratio_le_one J X Y).trans ((one_le_div hbpos).mpr ?_)
    exact hcmp.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) hRpos.le)
  by_cases hne : X.Nonempty ∧ Y.Nonempty
  swap
  · have he : X = ∅ ∨ Y = ∅ := by
      simpa only [Finset.nonempty_iff_ne_empty, not_and_or, not_not] using hne
    rw [patchZ_empty J he, sub_self, abs_zero, zero_div]
    positivity
  obtain ⟨hbR, hsep, hCbR, hCbL⟩ := patch_scales hC hM hb hsmall hdist
  have hx := hX.center hne.1 hbR
  have hy := hY.center hne.2 hbR
  have hL : supDist x y ≤ 20 * R := by
    rw [AppA2OrderPropA14.supDist_symm] at hy
    have := AppA2OrderPropA14.supDist_triangle x z y
    omega
  have hcmp : criticalA (supDist x y) ≤ K * criticalA R :=
    hcomp m hm R _ hR (by omega) (hdist.trans (mul_le_mul_of_nonneg_right hMm (by positivity)))
  obtain ⟨S, hSB, hS, heX⟩ := hX.representatives
  obtain ⟨T, hTB, hT, heY⟩ := hY.representatives
  have hd := patch_disjoint hS hT hsep
  refine (patchZ_le_of_local_odds hR hJF hhom heX heY hSB hTB hd
    (s := C * √(criticalA R / criticalA b)) (t := C * criticalA (supDist x y) / criticalA b)
    ?_).trans ?_
  · intro K' hK' Λ U shell
    have hlocal := hβ.2.2.2 K' hK'
    have hBU : closedCube z (8 * R) ⊆ U := by
      intro q hq
      have := (AppA2OrderPropA14.mem_closedCube_iff_supDist z q _).mp hq
      exact (mem_openCube_iff_supDist_lt z q _).mpr (by omega)
    have hU : U ⊆ Λ := fun q hq =>
      mem_closedCube_of_supDist_le ((mem_openCube_iff_supDist_lt z q _).mp hq).le
    have hmaxR := (Nat.cast_le.mpr (show R ≤ 20 * R by omega) :
      (R : ℝ) ≤ ((20 * R : ℕ) : ℝ)).trans hmax
    have hmaxL := (Nat.cast_le.mpr hL).trans hmax
    have hsingle (P : Finset Site) (w : Site) (hP : P ⊆ U) (hw : supDist w z ≤ 9 * R)
        (hPw : P ⊆ closedCube w b) (τ : Site → Bool) :
        |logOdds (couplingLaw K' Λ 0 : Measure _) P shell τ| ≤
          C * √(criticalA R / criticalA b) := by
      have hd' : Disjoint P shell := Finset.disjoint_left.mpr fun _ hq hq' =>
        (Finset.mem_sdiff.mp hq').2 (hP hq)
      exact (hlocal Λ P shell 0 τ (hP.trans hU) Finset.sdiff_subset hd').1
        w b R hb hCbR hmaxR hPw (patch_shell_dist hw)
    have hSU := hSB.trans hBU
    have hTU := hTB.trans hBU
    refine ⟨hsingle S x hSU hx hS, hsingle T y hTU hy hT, ?_⟩
    intro g τ
    have hj := (hlocal U S T g τ hSU hTU hd).2 x y b b (supDist x y) hb hb rfl
      (by simpa only [max_self] using hCbL) hmaxL hS hT
    rwa [Real.sqrt_mul_self hbpos.le] at hj
  · rw [mul_pow, Real.sq_sqrt (div_nonneg hRpos.le hbpos.le)]
    calc
      _ = (4 * C * criticalA (supDist x y) + 12 * C ^ 2 * criticalA R) / criticalA b := by ring
      _ ≤ D * criticalA R / criticalA b := by
        apply div_le_div_of_nonneg_right _ hbpos.le
        unfold D
        linarith only [mul_le_mul_of_nonneg_left hcmp (by positivity : 0 ≤ 4 * C),
          mul_pos hK hRpos]

/-- In particular one can delete any prescribed vertices, including any
vertices of the patches. The sums are still over the original vertex type. -/
theorem PatchOddsBound.deleteVertices {β H M C : ℝ} (h : PatchOddsBound β H M C)
    {F : FiniteGraph V} (D : Finset V) (hhom : IsHomogeneousInCube F ι β z (20 * R))
    (hR : 1 ≤ R) (hmax : ((20 * R : ℕ) : ℝ) ≤ H) (hb : 1 ≤ b)
    (hdist : (R : ℝ) ≤ M * supDist x y)
    (hX : EmbeddedPatch ι z x R b X) (hY : EmbeddedPatch ι z y R b Y) :
    let J := F.deleteVertices D
    |patchZ J X Y true true - patchZ J X Y true false| /
      (patchZ J X Y true true + patchZ J X Y true false) ≤ C * criticalA R / criticalA b := by
  have hsub : (F.deleteVertices D).IsSubgraph F := by
    intro u v
    simp only [FiniteGraph.deleteVertices]
    split
    · exact F.nonneg u v
    · exact le_rfl
  exact h hhom hsub hR hmax hb hdist hX hY

/-! ### Logarithmic form for small patches -/

private lemma patch_log_of_ratio {a b u : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hr : |a - b| / (a + b) ≤ u) (hu : u ≤ 1 / 2) :
    0 < b ∧ |Real.log (a / b)| ≤ 4 * u := by
  have hp := add_pos_of_pos_of_nonneg ha hb
  have hu₀ := (div_nonneg (abs_nonneg _) hp.le).trans hr
  have h₁ := (div_le_iff₀ hp).mp hr
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right hu hp.le)
  rw [abs_le] at h₁ h₂
  have hb' : 0 < b := by linarith only [ha, h₂.2]
  refine ⟨hb', abs_le.mpr ⟨?_, ?_⟩⟩
  · rw [← neg_le_neg_iff, neg_neg, ← Real.log_inv, inv_div]
    refine (Real.log_le_sub_one_of_pos (div_pos hb' ha)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ ha]
    have h₃ : a + b ≤ 4 * a := by linarith only [h₂.1]
    linarith only [h₁.1, mul_le_mul_of_nonneg_left h₃ hu₀]
  · refine (Real.log_le_sub_one_of_pos (div_pos ha hb')).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hb']
    have h₃ : a + b ≤ 4 * b := by linarith only [h₂.2]
    linarith only [h₁.2, mul_le_mul_of_nonneg_left h₃ hu₀]

private lemma patch_critical_small {Δ E : ℝ} (h : CriticalTheoryInputs Δ E) (C : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ b R : ℕ, 1 ≤ b → K * b ≤ (R : ℝ) →
      C * criticalA R / criticalA b ≤ 1 / 2 := by
  obtain ⟨c, _, hc, _, _, hcomp⟩ := h.critical_pair_bounds
    ((1 + 2 * Δ) / 2) ((2 * Δ + 3 / 2) / 2)
    (by linarith [h.delta_gt]) (by linarith [h.delta_gt])
    (by linarith [h.delta_lt]) (by linarith [h.delta_lt])
  refine ⟨max 1 (2 * C / c), le_max_left _ _, ?_⟩
  intro b R hb hR
  have hb' : 0 < (b : ℝ) := by positivity
  have hle := (le_div_iff₀ hb').mpr hR
  have hone := (le_max_left _ _).trans hle
  have hbR : b ≤ R := Nat.cast_le.mp ((one_le_div hb').mp hone)
  have h₁ := (div_le_iff₀ hc).mp ((le_max_right _ _).trans hle)
  have h₂ : (R : ℝ) / b ≤ ((R : ℝ) / b) ^ ((1 + 2 * Δ) / 2) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hone (show 1 ≤ (1 + 2 * Δ) / 2 by linarith [h.delta_gt])
  have h₃ : 2 * C ≤ criticalA b / criticalA R :=
    h₁.trans ((mul_comm _ _).trans_le ((mul_le_mul_of_nonneg_left h₂ hc.le).trans
      (hcomp b R hb hbR).1))
  rw [div_le_iff₀ (h.criticalA_pos b)]
  linarith only [(le_div_iff₀ (h.criticalA_pos R)).mp h₃]

/-- If the patch radius is sufficiently small compared with R, the
opposite-sign mass is positive and the log of the partition-sum ratio
has the same order as the normalized difference. -/
theorem patchZ_log_bound {Δ E δ : ℝ} (hcrit : CriticalTheoryInputs Δ E)
    (hloc : LocalOrderedInputs δ) (M : ℝ) (hM : 1 ≤ M) :
    ∃ cstar C K : ℝ, 0 < cstar ∧ 0 < C ∧ 1 ≤ K ∧
      ∀ᶠ β in 𝓝[>] criticalCoupling,
        ∀ {W : Type} [Fintype W] [DecidableEq W] {F J : FiniteGraph W}
          {ι : Site → Option W} {z x y : Site} {R b : ℕ} {X Y : Finset W},
          IsHomogeneousInCube F ι β z (20 * R) → J.IsSubgraph F →
          1 ≤ R → ((20 * R : ℕ) : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ) →
          1 ≤ b → K * b ≤ (R : ℝ) → (R : ℝ) ≤ M * supDist x y →
          EmbeddedPatch ι z x R b X → EmbeddedPatch ι z y R b Y →
          0 < patchZ J X Y true false ∧
          |Real.log (patchZ J X Y true true / patchZ J X Y true false)| ≤
            C * criticalA R / criticalA b := by
  obtain ⟨cstar, C, hcstar, hC, hev⟩ := patchZ_ratio_bound hcrit hloc M hM
  obtain ⟨K, hK, hsmall⟩ := patch_critical_small hcrit C
  refine ⟨cstar, 4 * C, K, hcstar, by positivity, hK, ?_⟩
  filter_upwards [hev] with β hβ
  intro W _ _ F J ι z x y R b X Y hhom hJF hR hmax hb hbR hdist hX hY
  have hr := hβ hhom hJF hR hmax hb hdist hX hY
  obtain ⟨hp, hl⟩ := patch_log_of_ratio (patchZ_pp_pos J X Y) (patchZ_nonneg J X Y true false)
    hr (hsmall b R hb hbR)
  exact ⟨hp, hl.trans_eq (by ring)⟩

end IsingOrderedGap.AppAB4
