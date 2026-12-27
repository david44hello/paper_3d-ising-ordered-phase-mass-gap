-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B6Fourier

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB6

open IsingOrderedGap.AppAFull
open IsingOrderedGap.RandomCurrentMeet
open IsingOrderedGap.AppBB3Collapsed

section TwoCurrentModel

variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]

/-- With the spins on B and at g fixed, the remaining deleted spins
contribute the same multiplicity for either value of the spin at g. -/
private lemma pinnedWeight_deleteVertices (F : FiniteGraph V) (g : V) (D B : Finset V)
    (hgD : g ∉ D) (hgB : g ∉ B) (b : Bool) :
    let G := fgEdgeGraph F
    let S := edgesOut G Finset.univ D
    let I := ((Finset.univ \ D) \ {g}) \ (B \ D)
    (∑ σ : V → Bool, if (∀ x ∈ B, σ x = true) ∧ σ g = b then
        weight (F.deleteVertices D).J 0 σ else 0) =
      (Fintype.card (↥(D \ B) → Bool) : ℝ) *
        G.partFnOn S I (fun x => if x ∈ B \ D then true else b) := by
  intro G S I
  let J := D \ B
  have hID {x : V} (hx : x ∈ I) : x ∉ D :=
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1).2
  let glue (p : (J → Bool) × (I → Bool)) (x : V) :=
    if hx : x ∈ J then p.1 ⟨x, hx⟩
    else if hx : x ∈ I then p.2 ⟨x, hx⟩
    else if x ∈ B then true else b
  let core (τ : I → Bool) (x : V) :=
    if hx : x ∈ I then τ ⟨x, hx⟩ else if x ∈ B \ D then true else b
  calc
    _ = ∑ p : (J → Bool) × (I → Bool), Real.exp (G.hamOn S (core p.2)) := by
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun p _ => glue p) ?_ ?_ ?_ ?_
      · intro p _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_, ?_⟩
        · have hxI : x ∉ I := by
            intro h
            exact (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mpr ⟨hx, hID h⟩)
          simp [glue, J, hxI, hx]
        · simp [glue, J, I, hgD, hgB]
      · intro p _ q _ heq
        apply Prod.ext
        · funext x
          simpa [glue, x.property] using congrFun heq x.val
        · funext x
          have hxJ : x.val ∉ J := fun h => hID x.property (Finset.mem_sdiff.mp h).1
          simpa [glue, hxJ, x.property] using congrFun heq x.val
      · intro σ hσ
        obtain ⟨hB, hgb⟩ := (Finset.mem_filter.mp hσ).2
        refine ⟨(fun x => σ x.val, fun x => σ x.val), Finset.mem_univ _, ?_⟩
        funext x
        dsimp only [glue]
        split_ifs with hxJ hxI hxB
        · rfl
        · rfl
        · exact (hB x hxB).symm
        · have hxD : x ∉ D := fun h => hxJ (Finset.mem_sdiff.mpr ⟨h, hxB⟩)
          have hxg : x = g := by
            by_contra h
            exact hxI (by simp [I, hxD, h, hxB])
          exact hxg.symm ▸ hgb.symm
      · intro p _
        have hcore (x : V) (hxD : x ∉ D) : glue p x = core p.2 x := by
          simp [glue, core, J, hxD]
        rw [fgEdgeGraph_weight_deleteVertices_eq]
        apply congrArg Real.exp
        refine Finset.sum_congr rfl fun e he => ?_
        have heD := (Finset.mem_filter.mp he).2
        unfold EdgeGraph.edgeSpin
        rw [hcore (G.u e) heD.1, hcore (G.v e) heD.2]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rfl

/-- The bias in the collapsed graph is the conditional spin mean in the deleted graph. -/
private lemma deleted_spin_bias (F : FiniteGraph V) (g : V) (D B : Finset V)
    (hgD : g ∉ D) (hgB : g ∉ B) :
    let G := fgEdgeGraph F
    let S := edgesOut G Finset.univ D
    let I := ((Finset.univ \ D) \ {g}) \ (B \ D)
    let Zp := G.partFnOn S I (fun _ => true)
    let Zm := G.partFnOn S I (fun x => if x ∈ B \ D then true else false)
    (Zp - Zm) / (Zp + Zm) =
      (F.deleteVertices D).condMeanOnConst B true (fun σ => spin (σ g)) := by
  intro G S I Zp Zm
  let Z (b : Bool) := ∑ σ : V → Bool,
    if (∀ x ∈ B, σ x = true) ∧ σ g = b then weight (F.deleteVertices D).J 0 σ else 0
  let c := (Fintype.card (↥(D \ B) → Bool) : ℝ)
  have hc : 0 < c := Nat.cast_pos.mpr Fintype.card_pos
  have hp : Z true = c * Zp := by
    simpa only [ite_self] using pinnedWeight_deleteVertices F g D B hgD hgB true
  have hm : Z false = c * Zm := pinnedWeight_deleteVertices F g D B hgD hgB false
  have hnum : (∑ σ : V → Bool, if ∀ x ∈ B, σ x = true then
      weight (F.deleteVertices D).J 0 σ * spin (σ g) else 0) = Z true - Z false := by
    dsimp only [Z]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    cases σ g <;> simp [spin]
    split <;> simp
  have hden : (∑ σ : V → Bool, if ∀ x ∈ B, σ x = true then
      weight (F.deleteVertices D).J 0 σ else 0) = Z true + Z false := by
    dsimp only [Z]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    cases σ g <;> simp
  unfold FiniteGraph.condMeanOnConst
  rw [hnum, hden, hp, hm, ← mul_sub, ← mul_add, mul_div_mul_left _ _ hc.ne']

/-- Deleted vertices have zero degree. The even total degree thus forces
even degree at g whenever all other surviving vertices have even degree. -/
private lemma validCurr_delete_singleton (G : EdgeGraph V (FgEdge V)) (g : V)
    (D : Finset V) (n : CurrentConfig (FgEdge V)) :
    let S := edgesOut G Finset.univ D
    validCurr G S ((Finset.univ \ D) \ {g}) n ↔ isSourceless G S n := by
  intro S
  unfold validCurr isSourceless
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h v _ => h v⟩
  have hother (v : V) (hne : v ≠ g) : ¬ Odd (G.degOdd S n v) := by
    by_cases hvD : v ∈ D
    · have hzero : G.degOdd S n v = 0 := by
        unfold EdgeGraph.degOdd
        rw [degBool_eq_sum]
        refine Finset.sum_eq_zero fun e he => ?_
        have hmem := (Finset.mem_filter.mp he).2
        simp [show G.u e ≠ v from fun heq => hmem.1 (heq ▸ hvD),
              show G.v e ≠ v from fun heq => hmem.2 (heq ▸ hvD)]
      rw [hzero]
      exact Nat.not_odd_zero
    · exact h v (by simp [hvD, hne])
  intro v
  by_cases hvg : v = g
  · subst v
    have hsum : Even (∑ w : V, G.degOdd S n w) :=
      degBool_sum_even G S (fun e => (n e).isOdd)
    have hrest : Even (∑ w ∈ Finset.univ.erase g, G.degOdd S n w) :=
      Finset.even_sum _ fun w hw => Nat.not_odd_iff_even.mp (hother w (Finset.mem_erase.mp hw).1)
    rw [← Finset.add_sum_erase Finset.univ (fun w : V => G.degOdd S n w) (Finset.mem_univ g),
      Nat.even_add] at hsum
    exact Nat.not_odd_iff_even.mpr (hsum.mpr hrest)
  · exact hother v hvg

/-- Collapsing the singleton boundary leaves the two-current event unchanged. -/
private lemma deleted_twoCurr_eq_collapsed (F : FiniteGraph V) (g : V) (D B : Finset V)
    (hgD : g ∉ D) :
    let G := fgEdgeGraph F
    let U := Finset.univ \ D
    let L : Finset V := {g}
    let S := edgesOut G Finset.univ D
    G.interiorEdges U L = S ∧
      twoCurrConnectProb F g D B = G.collapsedConnectProb U L (B \ D) := by
  intro G U L S
  have hS : G.interiorEdges U L = S := by
    ext e
    simp only [EdgeGraph.interiorEdges, S, edgesOut, U, L, Finset.mem_filter,
      Finset.mem_univ, Finset.mem_sdiff, Finset.mem_singleton, true_and]
    have hne : G.u e ≠ G.v e := ne_of_lt e.2
    constructor
    · rintro ⟨hu, hv, _⟩
      exact ⟨hu, hv⟩
    · rintro ⟨hu, hv⟩
      refine ⟨hu, hv, ?_⟩
      by_cases hug : G.u e = g
      · exact Or.inr (fun hvg => hne (hug.trans hvg.symm))
      · exact Or.inl hug
  refine ⟨hS, ?_⟩
  have hZ : (∑ n : CurrentConfig (FgEdge V),
      if isSourceless G S n then G.currWeight S n else 0) =
      (2 : ℝ) ^ (-(Fintype.card V : ℤ)) * partitionFn (F.deleteVertices D).J 0 := by
    rw [sum_currWeight_sourceless_eq G S]
    congr 1
    unfold partitionFn
    exact Finset.sum_congr rfl fun σ _ => (fgEdgeGraph_weight_deleteVertices_eq F D σ).symm
  have hconn (n₁ n₂ : CurrentConfig (FgEdge V)) :
      G.setsConnectedIn S n₁ n₂ {g} (B \ D) ↔ G.setsConnectedIn S n₁ n₂ (B \ D) L := by
    constructor <;> rintro ⟨a, ha, b, hb, h⟩ <;>
      exact ⟨b, hb, a, ha, G.connectedIn_symm S n₁ n₂ h⟩
  have hext (n : CurrentConfig (FgEdge V)) : extSign G (U \ L) S n (fun _ => true) = 1 :=
    Finset.prod_eq_one fun _ _ => by simp [spin]
  have hvalid (n : CurrentConfig (FgEdge V)) :
      validCurr G S (U \ L) n ↔ isSourceless G S n := validCurr_delete_singleton G g D n
  unfold twoCurrConnectProb
  rw [ite_eq_right hgD, collapsedConnectProb_eq, hS]
  unfold M_local Z_local
  dsimp only
  rw [← hZ, G.partFnOn_eq_sum_curr]
  simp only [hext, mul_one, hvalid, ← hconn]
  rfl

/-- The two-current connection probability after vertex deletion lies in the unit
interval and is bounded by the squared conditional spin mean. -/
lemma twoCurrConnectProb_bounds (F : FiniteGraph V) (g : V) (D B : Finset V) (hgB : g ∉ B) :
    0 ≤ twoCurrConnectProb F g D B ∧ twoCurrConnectProb F g D B ≤ 1 ∧
    twoCurrConnectProb F g D B ≤
      ((F.deleteVertices D).condMeanOnConst B true (fun σ => spin (σ g))) ^ 2 := by
  by_cases hgD : g ∈ D
  · simp only [twoCurrConnectProb, ite_eq_left hgD]
    exact ⟨le_rfl, zero_le_one, sq_nonneg _⟩
  let G := fgEdgeGraph F
  let U := Finset.univ \ D
  let L : Finset V := {g}
  let S := edgesOut G Finset.univ D
  let I := (U \ L) \ (B \ D)
  let Zp := G.partFnOn S I (fun _ => true)
  let Zm := G.partFnOn S I (fun x => if x ∈ B \ D then true else false)
  have hLU : L ⊆ U := Finset.singleton_subset_iff.mpr (by simp [U, hgD])
  have hB : B \ D ⊆ U \ L := by
    intro v hv
    obtain ⟨hvB, hvD⟩ := Finset.mem_sdiff.mp hv
    have hvg : v ≠ g := fun h => hgB (h ▸ hvB)
    simp [U, L, hvD, hvg]
  have hle : twoCurrConnectProb F g D B ≤ ((Zp - Zm) / (Zp + Zm)) ^ 2 := by
    obtain ⟨hS, hcol⟩ := deleted_twoCurr_eq_collapsed F g D B hgD
    rw [hcol]
    have hbias := edgeGraph_collapsedConnectProb_le_sq_bias G hLU hB
    dsimp only at hbias
    rw [hS] at hbias
    exact hbias
  refine ⟨?_, hle.trans ?_, ?_⟩
  · unfold twoCurrConnectProb
    rw [ite_eq_right hgD]
    refine div_nonneg (Finset.sum_nonneg fun n₁ _ => Finset.sum_nonneg fun n₂ _ => ?_) (sq_nonneg _)
    split_ifs
    · exact mul_nonneg (G.currWeight_nonneg _ _) (G.currWeight_nonneg _ _)
    · exact le_rfl
  · have hp : 0 < Zp := G.partFnOn_pos _ _ _
    have hm : 0 < Zm := G.partFnOn_pos _ _ _
    rw [div_pow, div_le_one (sq_pos_of_pos (add_pos hp hm)), sub_sq, add_sq]
    linarith only [mul_pos hp hm]
  · rw [← deleted_spin_bias F g D B hgD hgB]
    exact hle

end TwoCurrentModel
end IsingOrderedGap.AppAB6
