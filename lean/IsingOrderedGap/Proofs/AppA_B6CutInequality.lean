-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_A3DSS
public import IsingOrderedGap.Proofs.AppB_B3Switch
import all IsingOrderedGap.Proofs.AppA_Identities
import all IsingOrderedGap.Proofs.AppA_LossMatrix
import all IsingOrderedGap.Proofs.AppA_A3BandCut

/-!
# Appendix A.2 (`B6`) Deterministic Cut Inequality & Far-Cluster Band-Loss Bound

Unconditional finite-graph tools used to discharge `ordered_lem_4_1_cluster_separator` (`B6`):
1. `fgEdgeGraph`: canonical `EdgeGraph` on ordered pairs `{p : V × V // p.1 < p.2}` with exact
   Hamiltonian and vertex-deletion correspondence.
2. `fg_cut_pair_le_sum_pin`: for any finite ferromagnetic graph `F`, subgraph `J` agreeing with
   `F` on all edges incident to `U`, and separating set `S = ⋃_{w ∈ idx} P w` (`x ∈ U`, `g ∉ U ∪ S`,
   no edge of `F` between `U` and `(U ∪ S)ᶜ`),
   `F.pair x g ≤ ∑ w ∈ idx, F.condMeanOnConst (P w) true (fun σ => spin (σ g)) * J.condMeanOnConst (P w) true (fun σ => spin (σ x))`.
   Proved via exact Edwards–Sokal expansion + `fkg` supermodularity of wired component count +
   `dingSongSunComparison` + `dss_condMeanOnConst_biUnion_le`.
3. `bandLoss_le_const_of_disjoint_cube`: if `C` is disjoint from `Q_{18 s}(w)` in `plusBoxGhostGraph`,
   then `bandLoss F (F.deleteVertices C) ι w s ν₀ ≤ C_loss` uniformly, via `dss_cov_le_pair` +
   `LocalOrderedInputs` (i).
-/

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB6

open IsingOrderedGap.AppAFull
open IsingOrderedGap.RandomCurrentMeet
open IsingOrderedGap.AppBB3Collapsed

/-! ### 1. Canonical `EdgeGraph` for any `FiniteGraph V` -/

abbrev FgEdge (V : Type*) [LinearOrder V] := { p : V × V // p.1 < p.2 }

def fgEdgeGraph {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
    (F : FiniteGraph V) : EdgeGraph V (FgEdge V) where
  u e := e.1.1
  v e := e.1.2
  K e := F.J e.1.1 e.1.2
  K_nonneg e := F.nonneg e.1.1 e.1.2

lemma fgEdgeGraph_hamOn_univ {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
    (F : FiniteGraph V) (σ : V → Bool) :
    (fgEdgeGraph F).hamOn Finset.univ σ = interaction F.J 0 σ := by
  unfold EdgeGraph.hamOn EdgeGraph.edgeSpin fgEdgeGraph interaction
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  have hsum_all : (∑ a : V, ∑ b : V, F.J a b * (spin (σ a) * spin (σ b))) =
      (∑ p : V × V, F.J p.1 p.2 * (spin (σ p.1) * spin (σ p.2))) :=
    (Fintype.sum_prod_type (fun p : V × V => F.J p.1 p.2 * (spin (σ p.1) * spin (σ p.2)))).symm
  rw [hsum_all]
  let f : V × V → ℝ := fun p => F.J p.1 p.2 * (spin (σ p.1) * spin (σ p.2))
  have hlt : ∑ p ∈ Finset.univ.filter (fun p : V × V => p.1 < p.2), f p =
      ∑ e : FgEdge V, f e.1 :=
    Finset.sum_subtype (Finset.univ.filter fun p : V × V => p.1 < p.2)
      (p := fun p : V × V => p.1 < p.2) (fun p => by simp) f
  have hgt : ∑ p ∈ Finset.univ.filter (fun p : V × V => p.2 < p.1), f p =
      ∑ e : FgEdge V, f e.1 := by
    rw [← hlt]
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; ext <;> [exact congrArg Prod.snd h; exact congrArg Prod.fst h]
    · intro p hp
      exact ⟨(p.2, p.1), by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp, rfl⟩
    · intro p _; dsimp [f]; rw [F.symm]; ring
  have heq : ∑ p ∈ Finset.univ.filter (fun p : V × V => p.1 = p.2), f p = 0 :=
    Finset.sum_eq_zero fun p hp => by
      have h := (Finset.mem_filter.mp hp).2
      dsimp [f]; rw [h, F.diag, zero_mul]
  have hpart : (∑ p : V × V, f p) =
      (∑ p ∈ Finset.univ.filter (fun p : V × V => p.1 < p.2), f p) +
      (∑ p ∈ Finset.univ.filter (fun p : V × V => p.2 < p.1), f p) +
      (∑ p ∈ Finset.univ.filter (fun p : V × V => p.1 = p.2), f p) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : V × V => p.1 < p.2) f).symm
    have h2 : ∑ p ∈ Finset.univ.filter (fun p : V × V => ¬ p.1 < p.2), f p =
        (∑ p ∈ Finset.univ.filter (fun p : V × V => p.2 < p.1), f p) +
        (∑ p ∈ Finset.univ.filter (fun p : V × V => p.1 = p.2), f p) := by
      rw [← Finset.sum_union]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext p; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
        exact ⟨fun h => lt_or_eq_of_le (not_lt.mp h) |>.imp id Eq.symm,
          fun h => h.elim (fun hlt => not_lt.mpr hlt.le) (fun heq => heq ▸ lt_irrefl _)⟩
      · rw [Finset.disjoint_filter]
        intro p _ h1 h2; exact ne_of_lt h1 h2.symm
    rw [h1, h2, add_assoc]
  rw [hpart, hlt, hgt, heq, add_zero]
  ring

lemma fgEdgeGraph_hamOn_edgesOut {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
    (F : FiniteGraph V) (D : Finset V) (σ : V → Bool) :
    (fgEdgeGraph F).hamOn (edgesOut (fgEdgeGraph F) Finset.univ D) σ =
      interaction (F.deleteVertices D).J 0 σ := by
  rw [← fgEdgeGraph_hamOn_univ (F.deleteVertices D) σ]
  unfold EdgeGraph.hamOn EdgeGraph.edgeSpin fgEdgeGraph edgesOut FiniteGraph.deleteVertices
  dsimp only
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : e.1.1 ∉ D ∧ e.1.2 ∉ D
  · have hnot : ¬ (e.1.1 ∈ D ∨ e.1.2 ∈ D) := fun hc => hc.elim h.1 h.2
    simp [h, hnot]
  · have hor : e.1.1 ∈ D ∨ e.1.2 ∈ D := by tauto
    simp [h, hor]

lemma fgEdgeGraph_weight_eq {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
    (F : FiniteGraph V) (σ : V → Bool) :
    weight F.J 0 σ = Real.exp ((fgEdgeGraph F).hamOn Finset.univ σ) := by
  rw [fgEdgeGraph_hamOn_univ]; rfl

lemma fgEdgeGraph_weight_deleteVertices_eq {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
    (F : FiniteGraph V) (D : Finset V) (σ : V → Bool) :
    weight (F.deleteVertices D).J 0 σ =
      Real.exp ((fgEdgeGraph F).hamOn (edgesOut (fgEdgeGraph F) Finset.univ D) σ) := by
  rw [fgEdgeGraph_hamOn_edgesOut]; rfl

/-! ### 2. Edwards–Sokal Coupling & FK (`q = 2`) Monotonicity -/

section EdwardsSokal

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Open adjacency in bond configuration `ω : E → Bool`. -/
def esAdj (G : EdgeGraph V E) (ω : E → Bool) (x y : V) : Prop :=
  ∃ e : E, ω e = true ∧ ((G.u e = x ∧ G.v e = y) ∨ (G.u e = y ∧ G.v e = x))

/-- Reachability in bond configuration `ω`. -/
def esConn (G : EdgeGraph V E) (ω : E → Bool) (x y : V) : Prop :=
  Relation.ReflTransGen (esAdj G ω) x y

lemma esAdj_symm (G : EdgeGraph V E) (ω : E → Bool) {x y : V} (h : esAdj G ω x y) :
    esAdj G ω y x := by
  rcases h with ⟨e, he, h1 | h2⟩
  · exact ⟨e, he, Or.inr h1⟩
  · exact ⟨e, he, Or.inl h2⟩

lemma esConn_symm (G : EdgeGraph V E) (ω : E → Bool) {x y : V} (h : esConn G ω x y) :
    esConn G ω y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hadj ih => exact (Relation.ReflTransGen.single (esAdj_symm G ω hadj)).trans ih

lemma esConn_mono (G : EdgeGraph V E) {ω₁ ω₂ : E → Bool} (hω : ω₁ ≤ ω₂) {x y : V}
    (h : esConn G ω₁ x y) : esConn G ω₂ x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hadj ih =>
    rcases hadj with ⟨e, he, hends⟩
    have he2 : ω₂ e = true := by
      have h := hω e; rw [he] at h
      cases h2 : ω₂ e
      · rw [h2] at h; exact absurd h (by decide : ¬ (true ≤ false))
      · rfl
    exact ih.tail ⟨e, he2, hends⟩

/-- Connected component of `x` in `ω`. -/
noncomputable def esComp (G : EdgeGraph V E) (ω : E → Bool) (x : V) : Finset V :=
  Finset.univ.filter fun y => esConn G ω x y

lemma mem_esComp_iff (G : EdgeGraph V E) (ω : E → Bool) (x y : V) :
    y ∈ esComp G ω x ↔ esConn G ω x y := by
  simp [esComp]

lemma esComp_eq_iff (G : EdgeGraph V E) (ω : E → Bool) (x y : V) :
    esComp G ω x = esComp G ω y ↔ esConn G ω x y := by
  constructor
  · intro h
    have hy : y ∈ esComp G ω x := by rw [h, mem_esComp_iff]; exact Relation.ReflTransGen.refl
    exact (mem_esComp_iff G ω x y).mp hy
  · intro h
    ext z; simp only [mem_esComp_iff]
    exact ⟨fun hxz => (esConn_symm G ω h).trans hxz, fun hyz => h.trans hyz⟩

/-- Number of connected components of `(V, ω)`. -/
noncomputable def esNumComp (G : EdgeGraph V E) (ω : E → Bool) : ℕ :=
  (Finset.univ.image (esComp G ω)).card

/-- Number of connected components of `(V, ω)` disjoint from `P`. -/
noncomputable def esNumFreeComp (G : EdgeGraph V E) (P : Finset V) (ω : E → Bool) : ℕ :=
  ((Finset.univ.filter fun x => ∀ p ∈ P, ¬ esConn G ω x p).image (esComp G ω)).card

/-- Number of connected components of `(V, ω)` meeting `P`. -/
noncomputable def esNumTouchComp (G : EdgeGraph V E) (P : Finset V) (ω : E → Bool) : ℕ :=
  ((Finset.univ.filter fun x => ∃ p ∈ P, esConn G ω x p).image (esComp G ω)).card

lemma esNumComp_eq_free_add_touch (G : EdgeGraph V E) (P : Finset V) (ω : E → Bool) :
    esNumComp G ω = esNumFreeComp G P ω + esNumTouchComp G P ω := by
  unfold esNumComp esNumFreeComp esNumTouchComp
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext C
    simp only [Finset.mem_image, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases h : ∃ p ∈ P, esConn G ω x p
      · exact Or.inr ⟨x, h, rfl⟩
      · push Not at h; exact Or.inl ⟨x, h, rfl⟩
    · rintro (⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) <;> exact ⟨x, rfl⟩
  · rw [Finset.disjoint_left]
    intro C h1 h2
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨y, hy, hyC⟩ := Finset.mem_image.mp h2
    have hxy : esConn G ω x y := (esComp_eq_iff G ω x y).mp hyC.symm
    obtain ⟨p, hp, hyp⟩ := (Finset.mem_filter.mp hy).2
    exact (Finset.mem_filter.mp hx).2 p hp (hxy.trans hyp)

lemma esNumTouchComp_antitone (G : EdgeGraph V E) (P : Finset V) :
    Antitone (esNumTouchComp G P) := by
  intro ω₁ ω₂ hω
  unfold esNumTouchComp
  have heq : ∀ ω : E → Bool,
      (Finset.univ.filter fun x => ∃ p ∈ P, esConn G ω x p).image (esComp G ω) =
        P.image (esComp G ω) := by
    intro ω; ext C
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, ⟨p, hp, hxp⟩, rfl⟩
      exact ⟨p, hp, (esComp_eq_iff G ω p x).mpr (esConn_symm G ω hxp)⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, ⟨p, hp, Relation.ReflTransGen.refl⟩, rfl⟩
  rw [heq ω₁, heq ω₂]
  -- Map `C ↦ esComp G ω₂ (rep C)` surjects `P.image (esComp G ω₁)` onto `P.image (esComp G ω₂)`.
  let f : Finset V → Finset V := fun C =>
    if h : ∃ p ∈ P, esComp G ω₁ p = C then esComp G ω₂ h.choose else ∅
  have hsub : P.image (esComp G ω₂) ⊆ (P.image (esComp G ω₁)).image f := by
    intro C hC
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hC
    refine Finset.mem_image.mpr ⟨esComp G ω₁ p, Finset.mem_image.mpr ⟨p, hp, rfl⟩, ?_⟩
    have hex : ∃ q ∈ P, esComp G ω₁ q = esComp G ω₁ p := ⟨p, hp, rfl⟩
    dsimp [f]; rw [dif_pos hex]
    have hconn1 : esConn G ω₁ hex.choose p := (esComp_eq_iff G ω₁ _ _).mp hex.choose_spec.2
    exact (esComp_eq_iff G ω₂ _ _).mpr (esConn_mono G hω hconn1)
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Adding one open edge `e₀` to `ω` merges `esComp G ω (G.u e₀)` and `esComp G ω (G.v e₀)`.
So `esNumFreeComp` drops by `1` iff the two endpoints are NOT already equivalent modulo `P`,
and drops by `0` otherwise. -/
private lemma esConn_update_true_iff (G : EdgeGraph V E) (ω : E → Bool) (e₀ : E) (x y : V) :
    esConn G (Function.update ω e₀ true) x y ↔
      esConn G ω x y ∨
      (esConn G ω x (G.u e₀) ∧ esConn G ω (G.v e₀) y) ∨
      (esConn G ω x (G.v e₀) ∧ esConn G ω (G.u e₀) y) := by
  have hle : ω ≤ Function.update ω e₀ true := fun e => by
    by_cases h : e = e₀
    · subst h; simp
    · simp [h]
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl Relation.ReflTransGen.refl
    | @tail b c _ hadj ih =>
      rcases hadj with ⟨e, he, hends⟩
      by_cases he0 : e = e₀
      · subst he0
        rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inl ⟨h1, Relation.ReflTransGen.refl⟩)
          · exact Or.inr (Or.inl ⟨h1, Relation.ReflTransGen.refl⟩)
          · exact Or.inl h1
        · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inr ⟨h1, Relation.ReflTransGen.refl⟩)
          · exact Or.inl h1
          · exact Or.inr (Or.inr ⟨h1, Relation.ReflTransGen.refl⟩)
      · rw [Function.update_of_ne he0] at he
        have hadj' : esAdj G ω b c := ⟨e, he, hends⟩
        rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (h1.tail hadj')
        · exact Or.inr (Or.inl ⟨h1, h2.tail hadj'⟩)
        · exact Or.inr (Or.inr ⟨h1, h2.tail hadj'⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact esConn_mono G hle h
    · exact ((esConn_mono G hle h1).tail ⟨e₀, by simp, Or.inl ⟨rfl, rfl⟩⟩).trans
        (esConn_mono G hle h2)
    · exact ((esConn_mono G hle h1).tail ⟨e₀, by simp, Or.inr ⟨rfl, rfl⟩⟩).trans
        (esConn_mono G hle h2)

/-- Exact change in `esNumFreeComp` when setting edge `e₀` to `true`:
it drops by `0` if `u e₀, v e₀` are already connected or both touch `P`, and by `1` otherwise. -/
private lemma esNumFreeComp_update_true (G : EdgeGraph V E) (P : Finset V) (ω : E → Bool) (e₀ : E) :
    esNumFreeComp G P (Function.update ω e₀ true) +
      (if esConn G ω (G.u e₀) (G.v e₀) ∨
          ((∃ p ∈ P, esConn G ω (G.u e₀) p) ∧ (∃ p ∈ P, esConn G ω (G.v e₀) p))
       then 0 else 1) =
    esNumFreeComp G P ω := by
  set ω' := Function.update ω e₀ true
  set F0 := (Finset.univ.filter fun x => ∀ p ∈ P, ¬ esConn G ω x p).image (esComp G ω)
  set F1 := (Finset.univ.filter fun x => ∀ p ∈ P, ¬ esConn G ω' x p).image (esComp G ω')
  have hle : ω ≤ ω' := fun e => by
    by_cases h : e = e₀
    · subst h; simp [ω']
    · simp [ω', h]
  have hfree_sub : ∀ x, (∀ p ∈ P, ¬ esConn G ω' x p) → (∀ p ∈ P, ¬ esConn G ω x p) :=
    fun x hx p hp hxp => hx p hp (esConn_mono G hle hxp)
  have hu_touch_iff : ∀ x, (∃ p ∈ P, esConn G ω' x p) ↔
      (∃ p ∈ P, esConn G ω x p) ∨
      (esConn G ω x (G.u e₀) ∧ ∃ p ∈ P, esConn G ω (G.v e₀) p) ∨
      (esConn G ω x (G.v e₀) ∧ ∃ p ∈ P, esConn G ω (G.u e₀) p) := by
    intro x
    dsimp only [ω']
    simp_rw [esConn_update_true_iff]
    constructor
    · rintro ⟨p, hp, h | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact Or.inl ⟨p, hp, h⟩
      · exact Or.inr (Or.inl ⟨h1, p, hp, h2⟩)
      · exact Or.inr (Or.inr ⟨h1, p, hp, h2⟩)
    · rintro (⟨p, hp, h⟩ | ⟨h1, p, hp, h2⟩ | ⟨h1, p, hp, h2⟩)
      · exact ⟨p, hp, Or.inl h⟩
      · exact ⟨p, hp, Or.inr (Or.inl ⟨h1, h2⟩)⟩
      · exact ⟨p, hp, Or.inr (Or.inr ⟨h1, h2⟩)⟩
  by_cases hsame : esConn G ω (G.u e₀) (G.v e₀) ∨
      ((∃ p ∈ P, esConn G ω (G.u e₀) p) ∧ (∃ p ∈ P, esConn G ω (G.v e₀) p))
  · rw [if_pos hsame, add_zero]
    -- Every free component of `ω` is identical in `ω'` and still free!
    have hEq : F1 = F0 := by
      ext C; simp only [F1, F0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      have hsame_free : ∀ x, (∀ p ∈ P, ¬ esConn G ω' x p) ↔ (∀ p ∈ P, ¬ esConn G ω x p) := by
        intro x
        constructor
        · exact hfree_sub x
        · intro hx p hp hxp
          have ht := (hu_touch_iff x).mp ⟨p, hp, hxp⟩
          rcases ht with ⟨q, hq, hxq⟩ | ⟨hxu, q, hq, hvq⟩ | ⟨hxv, q, hq, huq⟩
          · exact hx q hq hxq
          · rcases hsame with huv | ⟨⟨r, hr, hur⟩, _⟩
            · exact hx q hq ((hxu.trans huv).trans hvq)
            · exact hx r hr (hxu.trans hur)
          · rcases hsame with huv | ⟨_, ⟨r, hr, hvr⟩⟩
            · exact hx q hq ((hxv.trans (esConn_symm G ω huv)).trans huq)
            · exact hx r hr (hxv.trans hvr)
      have hsame_comp : ∀ x, (∀ p ∈ P, ¬ esConn G ω x p) → esComp G ω' x = esComp G ω x := by
        intro x hx; ext y; simp only [mem_esComp_iff, ω', esConn_update_true_iff]
        refine ⟨fun h => ?_, Or.inl⟩
        rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h
        · rcases hsame with huv | ⟨⟨p, hp, hup⟩, _⟩
          · exact (h1.trans huv).trans h2
          · exact absurd (h1.trans hup) (hx p hp)
        · rcases hsame with huv | ⟨_, ⟨p, hp, hvp⟩⟩
          · exact (h1.trans (esConn_symm G ω huv)).trans h2
          · exact absurd (h1.trans hvp) (hx p hp)
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx0 := (hsame_free x).mp hx
        exact ⟨x, hx0, (hsame_comp x hx0).symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, (hsame_free x).mpr hx, hsame_comp x hx⟩
    exact congrArg Finset.card hEq
  · rw [if_neg hsame]
    push Not at hsame
    rcases hsame with ⟨huv_ne, hnot_both⟩
    -- At least one of `u e₀, v e₀` is free in `ω`.
    by_cases hu_touch : ∃ p ∈ P, esConn G ω (G.u e₀) p
    · -- `u e₀` touches `P`, `v e₀` is free: `esComp G ω (G.v e₀)` disappears from `F0`, all others stay!
      have hv_free : ∀ p ∈ P, ¬ esConn G ω (G.v e₀) p := hnot_both hu_touch
      have hv_mem : esComp G ω (G.v e₀) ∈ F0 :=
        Finset.mem_image.mpr ⟨G.v e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_free⟩, rfl⟩
      have hEq : F1 = F0.erase (esComp G ω (G.v e₀)) := by
        ext C
        simp only [F1, F0, Finset.mem_erase, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        have hcomp_other : ∀ x, (∀ p ∈ P, ¬ esConn G ω x p) → ¬ esConn G ω x (G.v e₀) →
            (∀ p ∈ P, ¬ esConn G ω' x p) ∧ esComp G ω' x = esComp G ω x := by
          intro x hx hxv
          have hxu : ¬ esConn G ω x (G.u e₀) := fun h => by
            obtain ⟨p, hp, hup⟩ := hu_touch; exact hx p hp (h.trans hup)
          refine ⟨fun p hp hxp => ?_, ?_⟩
          · rcases (hu_touch_iff x).mp ⟨p, hp, hxp⟩ with ⟨q, hq, hxq⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hx q hq hxq
            · exact hxu h1
            · exact hxv h1
          · ext y; simp only [mem_esComp_iff, ω', esConn_update_true_iff]
            exact ⟨fun h => h.elim id (fun h => h.elim (fun h1 => absurd h1.1 hxu)
              (fun h1 => absurd h1.1 hxv)), Or.inl⟩
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hx0 := hfree_sub x hx
          have hxv : ¬ esConn G ω x (G.v e₀) := fun h => by
            obtain ⟨p, hp, hup⟩ := hu_touch
            exact hx p hp ((esConn_update_true_iff G ω e₀ x p).mpr (Or.inr (Or.inr ⟨h, hup⟩)))
          have hne : esComp G ω' x ≠ esComp G ω (G.v e₀) := by
            rw [(hcomp_other x hx0 hxv).2]; intro heq
            exact hxv ((esComp_eq_iff G ω _ _).mp heq)
          exact ⟨hne, x, hx0, (hcomp_other x hx0 hxv).2.symm⟩
        · rintro ⟨hne, x, hx0, rfl⟩
          have hxv : ¬ esConn G ω x (G.v e₀) := fun h =>
            hne ((esComp_eq_iff G ω _ _).mpr h)
          exact ⟨x, (hcomp_other x hx0 hxv).1, (hcomp_other x hx0 hxv).2⟩
      change F1.card + 1 = F0.card
      rw [hEq, Finset.card_erase_add_one hv_mem]
    · -- `u e₀` is free in `ω`.
      have hu_free : ∀ p ∈ P, ¬ esConn G ω (G.u e₀) p := by push Not at hu_touch; exact hu_touch
      by_cases hv_touch : ∃ p ∈ P, esConn G ω (G.v e₀) p
      · -- Symmetric case: `v e₀` touches `P`, `u e₀` is free.
        have hu_mem : esComp G ω (G.u e₀) ∈ F0 :=
          Finset.mem_image.mpr ⟨G.u e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_free⟩, rfl⟩
        have hEq : F1 = F0.erase (esComp G ω (G.u e₀)) := by
          ext C
          simp only [F1, F0, Finset.mem_erase, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          have hcomp_other : ∀ x, (∀ p ∈ P, ¬ esConn G ω x p) → ¬ esConn G ω x (G.u e₀) →
              (∀ p ∈ P, ¬ esConn G ω' x p) ∧ esComp G ω' x = esComp G ω x := by
            intro x hx hxu
            have hxv : ¬ esConn G ω x (G.v e₀) := fun h => by
              obtain ⟨p, hp, hvp⟩ := hv_touch; exact hx p hp (h.trans hvp)
            refine ⟨fun p hp hxp => ?_, ?_⟩
            · rcases (hu_touch_iff x).mp ⟨p, hp, hxp⟩ with ⟨q, hq, hxq⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hx q hq hxq
              · exact hxu h1
              · exact hxv h1
            · ext y; simp only [mem_esComp_iff, ω', esConn_update_true_iff]
              exact ⟨fun h => h.elim id (fun h => h.elim (fun h1 => absurd h1.1 hxu)
                (fun h1 => absurd h1.1 hxv)), Or.inl⟩
          constructor
          · rintro ⟨x, hx, rfl⟩
            have hx0 := hfree_sub x hx
            have hxu : ¬ esConn G ω x (G.u e₀) := fun h => by
              obtain ⟨p, hp, hvp⟩ := hv_touch
              exact hx p hp ((esConn_update_true_iff G ω e₀ x p).mpr (Or.inr (Or.inl ⟨h, hvp⟩)))
            have hne : esComp G ω' x ≠ esComp G ω (G.u e₀) := by
              rw [(hcomp_other x hx0 hxu).2]; intro heq
              exact hxu ((esComp_eq_iff G ω _ _).mp heq)
            exact ⟨hne, x, hx0, (hcomp_other x hx0 hxu).2.symm⟩
          · rintro ⟨hne, x, hx0, rfl⟩
            have hxu : ¬ esConn G ω x (G.u e₀) := fun h =>
              hne ((esComp_eq_iff G ω _ _).mpr h)
            exact ⟨x, (hcomp_other x hx0 hxu).1, (hcomp_other x hx0 hxu).2⟩
        change F1.card + 1 = F0.card
        rw [hEq, Finset.card_erase_add_one hu_mem]
      · -- Both `u e₀` and `v e₀` are free and disconnected in `ω`: their two components merge into one!
        have hv_free : ∀ p ∈ P, ¬ esConn G ω (G.v e₀) p := by push Not at hv_touch; exact hv_touch
        have hu_mem : esComp G ω (G.u e₀) ∈ F0 :=
          Finset.mem_image.mpr ⟨G.u e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_free⟩, rfl⟩
        have hv_mem : esComp G ω (G.v e₀) ∈ F0 :=
          Finset.mem_image.mpr ⟨G.v e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_free⟩, rfl⟩
        have huv_comp_ne : esComp G ω (G.u e₀) ≠ esComp G ω (G.v e₀) := fun h =>
          huv_ne ((esComp_eq_iff G ω _ _).mp h)
        have hfree_iff : ∀ x, (∀ p ∈ P, ¬ esConn G ω' x p) ↔ (∀ p ∈ P, ¬ esConn G ω x p) := by
          intro x; constructor
          · exact hfree_sub x
          · intro hx p hp hxp
            rcases (hu_touch_iff x).mp ⟨p, hp, hxp⟩ with ⟨q, hq, hxq⟩ | ⟨_, q, hq, hvq⟩ | ⟨_, q, hq, huq⟩
            · exact hx q hq hxq
            · exact hv_free q hq hvq
            · exact hu_free q hq huq
        have hmerged_mem : esComp G ω' (G.u e₀) ∈ F1 :=
          Finset.mem_image.mpr ⟨G.u e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfree_iff _).mpr hu_free⟩, rfl⟩
        -- `F1.erase (esComp ω' u) = (F0.erase (esComp ω u)).erase (esComp ω v)`!
        have hEq : F1.erase (esComp G ω' (G.u e₀)) =
            (F0.erase (esComp G ω (G.u e₀))).erase (esComp G ω (G.v e₀)) := by
          ext C
          simp only [F1, F0, Finset.mem_erase, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          have hother : ∀ x, ¬ esConn G ω x (G.u e₀) → ¬ esConn G ω x (G.v e₀) →
              esComp G ω' x = esComp G ω x := by
            intro x hxu hxv; ext y; simp only [mem_esComp_iff, ω', esConn_update_true_iff]
            exact ⟨fun h => h.elim id (fun h => h.elim (fun h1 => absurd h1.1 hxu)
              (fun h1 => absurd h1.1 hxv)), Or.inl⟩
          constructor
          · rintro ⟨hne, x, hx, rfl⟩
            have hx0 := (hfree_iff x).mp hx
            have hxu : ¬ esConn G ω x (G.u e₀) := fun h =>
              hne ((esComp_eq_iff G ω' _ _).mpr (esConn_mono G hle h))
            have hxv : ¬ esConn G ω x (G.v e₀) := fun h =>
              hne ((esComp_eq_iff G ω' _ _).mpr
                ((esConn_update_true_iff G ω e₀ x (G.u e₀)).mpr
                  (Or.inr (Or.inr ⟨h, Relation.ReflTransGen.refl⟩))))
            rw [hother x hxu hxv]
            exact ⟨fun h => hxv ((esComp_eq_iff G ω _ _).mp h),
              fun h => hxu ((esComp_eq_iff G ω _ _).mp h), x, hx0, rfl⟩
          · rintro ⟨hnev, hneu, x, hx0, rfl⟩
            have hxu : ¬ esConn G ω x (G.u e₀) := fun h => hneu ((esComp_eq_iff G ω _ _).mpr h)
            have hxv : ¬ esConn G ω x (G.v e₀) := fun h => hnev ((esComp_eq_iff G ω _ _).mpr h)
            have hne' : esComp G ω x ≠ esComp G ω' (G.u e₀) := by
              rw [← hother x hxu hxv]; intro heq
              have hc := (esComp_eq_iff G ω' _ _).mp heq
              rcases (esConn_update_true_iff G ω e₀ x (G.u e₀)).mp hc with h | ⟨h, _⟩ | ⟨h, _⟩
              · exact hxu h
              · exact hxu h
              · exact hxv h
            exact ⟨hne', x, (hfree_iff x).mpr hx0, hother x hxu hxv⟩
        change F1.card + 1 = F0.card
        have hc1 := Finset.card_erase_add_one hmerged_mem
        have hc2 := Finset.card_erase_add_one
          (Finset.mem_erase.mpr ⟨huv_comp_ne.symm, hv_mem⟩)
        have hc3 := Finset.card_erase_add_one hu_mem
        have hce : (F1.erase (esComp G ω' (G.u e₀))).card =
            ((F0.erase (esComp G ω (G.u e₀))).erase (esComp G ω (G.v e₀))).card :=
          congrArg Finset.card hEq
        omega

/-- **Supermodularity of `esNumFreeComp`:**
`esNumFreeComp G P ω₁ + esNumFreeComp G P ω₂ ≤ esNumFreeComp G P (ω₁ ⊔ ω₂) + esNumFreeComp G P (ω₁ ⊓ ω₂)`. -/
lemma esNumFreeComp_supermodular (G : EdgeGraph V E) (P : Finset V) (ω₁ ω₂ : E → Bool) :
    esNumFreeComp G P ω₁ + esNumFreeComp G P ω₂ ≤
      esNumFreeComp G P (ω₁ ⊔ ω₂) + esNumFreeComp G P (ω₁ ⊓ ω₂) := by
  let S : Finset E := Finset.univ.filter fun e => ω₁ e = true ∧ ω₂ e = false
  -- Induct on `S`: turn edges in `S` from `false` to `true` simultaneously on `ω₁ ⊓ ω₂` and `ω₂`.
  suffices h : ∀ (T : Finset E) (a b : E → Bool), a ≤ b →
      (∀ e ∈ T, a e = false ∧ b e = false) →
      let a' : E → Bool := fun e => if e ∈ T then true else a e
      let b' : E → Bool := fun e => if e ∈ T then true else b e
      esNumFreeComp G P a' + esNumFreeComp G P b ≤
        esNumFreeComp G P b' + esNumFreeComp G P a by
    have hspec := h S (ω₁ ⊓ ω₂) ω₂ inf_le_right (fun e he => by
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp he).2
      simp [h2])
    have ha' : (fun e => if e ∈ S then true else (ω₁ ⊓ ω₂) e) = ω₁ := by
      funext e; dsimp [S]; cases h1 : ω₁ e <;> cases h2 : ω₂ e <;> simp [h1, h2]
    have hb' : (fun e => if e ∈ S then true else ω₂ e) = ω₁ ⊔ ω₂ := by
      funext e; dsimp [S]; cases h1 : ω₁ e <;> cases h2 : ω₂ e <;> simp [h1, h2]
    dsimp only at hspec
    rw [ha', hb'] at hspec
    exact hspec
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro a b _ _
    simp only [Finset.notMem_empty, ↓reduceIte]
    change esNumFreeComp G P a + esNumFreeComp G P b ≤ esNumFreeComp G P b + esNumFreeComp G P a
    omega
  | @insert e₀ T he₀ ih =>
    intro a b hab hT
    have hT' : ∀ e ∈ T, a e = false ∧ b e = false := fun e he => hT e (Finset.mem_insert_of_mem he)
    have hstep := ih a b hab hT'
    dsimp only at hstep ⊢
    set aT : E → Bool := fun e => if e ∈ T then true else a e
    set bT : E → Bool := fun e => if e ∈ T then true else b e
    have haT_le_bT : aT ≤ bT := fun e => by
      dsimp [aT, bT]; split_ifs; exact le_rfl; exact hab e
    have ha_upd : (fun e => if e ∈ insert e₀ T then true else a e) = Function.update aT e₀ true := by
      funext e; by_cases he : e = e₀
      · subst he; simp
      · simp [aT, he]
    have hb_upd : (fun e => if e ∈ insert e₀ T then true else b e) = Function.update bT e₀ true := by
      funext e; by_cases he : e = e₀
      · subst he; simp
      · simp [bT, he]
    rw [ha_upd, hb_upd]
    have hd_a := esNumFreeComp_update_true G P aT e₀
    have hd_b := esNumFreeComp_update_true G P bT e₀
    have hmono_cond :
        (esConn G aT (G.u e₀) (G.v e₀) ∨
          ((∃ p ∈ P, esConn G aT (G.u e₀) p) ∧ (∃ p ∈ P, esConn G aT (G.v e₀) p))) →
        (esConn G bT (G.u e₀) (G.v e₀) ∨
          ((∃ p ∈ P, esConn G bT (G.u e₀) p) ∧ (∃ p ∈ P, esConn G bT (G.v e₀) p))) := by
      rintro (h | ⟨⟨p, hp, hup⟩, ⟨q, hq, hvq⟩⟩)
      · exact Or.inl (esConn_mono G haT_le_bT h)
      · exact Or.inr ⟨⟨p, hp, esConn_mono G haT_le_bT hup⟩, ⟨q, hq, esConn_mono G haT_le_bT hvq⟩⟩
    split_ifs at hd_a hd_b with h1 h2 h2
    · omega
    · exact absurd (hmono_cond h1) h2
    · omega
    · omega

/-- Edwards–Sokal edge product weight `∏_{e : ω e = true} (exp(2 K_e) - 1)`. -/
noncomputable def esWeight (G : EdgeGraph V E) (ω : E → Bool) : ℝ :=
  ∏ e : E, if ω e = true then Real.exp (2 * G.K e) - 1 else 1

lemma esWeight_nonneg (G : EdgeGraph V E) (ω : E → Bool) : 0 ≤ esWeight G ω :=
  Finset.prod_nonneg fun e _ => by
    split_ifs
    · have := Real.one_le_exp (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (G.K_nonneg e))
      linarith
    · exact zero_le_one

lemma esWeight_mul_eq (G : EdgeGraph V E) (ω₁ ω₂ : E → Bool) :
    esWeight G ω₁ * esWeight G ω₂ = esWeight G (ω₁ ⊔ ω₂) * esWeight G (ω₁ ⊓ ω₂) := by
  unfold esWeight
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  cases h1 : ω₁ e <;> cases h2 : ω₂ e <;> simp [h1, h2, mul_comm]

/-- Key Edwards–Sokal spin expansion:
`exp (hamOn G univ σ + ∑ e, K e) = ∑ ω, esWeight G ω * 1_{σ compat ω}`. -/
lemma exp_hamOn_add_sumK_eq_es (G : EdgeGraph V E) (σ : V → Bool) :
    Real.exp (G.hamOn Finset.univ σ + ∑ e : E, G.K e) =
      ∑ ω : E → Bool, esWeight G ω *
        (if ∀ e : E, ω e = true → σ (G.u e) = σ (G.v e) then 1 else 0) := by
  unfold EdgeGraph.hamOn EdgeGraph.edgeSpin
  rw [← Finset.sum_add_distrib, Real.exp_sum]
  have hfactor : ∀ e : E,
      Real.exp (G.K e * (spin (σ (G.u e)) * spin (σ (G.v e))) + G.K e) =
        ∑ b : Bool, (if b = true then Real.exp (2 * G.K e) - 1 else 1) *
          (if b = true → σ (G.u e) = σ (G.v e) then 1 else 0) := by
    intro e
    rw [Fintype.sum_bool]
    cases hu : σ (G.u e) <;> cases hv : σ (G.v e) <;> simp [spin] <;> ring_nf
  simp_rw [hfactor]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  by_cases h : ∀ e : E, ω e = true → σ (G.u e) = σ (G.v e)
  · rw [if_pos h]
    exact Finset.prod_eq_one fun e _ => by rw [if_pos (h e)]
  · rw [if_neg h]
    push Not at h
    obtain ⟨e₀, he₀, hne⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp [he₀, hne])

/-- Counting spin configurations compatible with `ω` (`2^{κ(ω)}`), or with `σ|_P = true`
(`2^{κ_P(ω)}`), or weighted by `spin (σ g)`. -/
private lemma compat_iff_const_on_comp (G : EdgeGraph V E) (ω : E → Bool) (σ : V → Bool) :
    (∀ e : E, ω e = true → σ (G.u e) = σ (G.v e)) ↔
      ∀ x y : V, esConn G ω x y → σ x = σ y := by
  constructor
  · intro h x y hxy
    induction hxy with
    | refl => rfl
    | tail _ hadj ih =>
      rcases hadj with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ih.trans (h e he)
      · exact ih.trans (h e he).symm
  · intro h e he
    exact h (G.u e) (G.v e) (Relation.ReflTransGen.single ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩)

lemma sum_compat_eq_pow (G : EdgeGraph V E) (ω : E → Bool) :
    (∑ σ : V → Bool, if ∀ e : E, ω e = true → σ (G.u e) = σ (G.v e) then (1 : ℝ) else 0) =
      (2 : ℝ) ^ (esNumComp G ω) := by
  let Cset := Finset.univ.image (esComp G ω)
  have hbij : (∑ σ : V → Bool, if ∀ e : E, ω e = true → σ (G.u e) = σ (G.v e) then (1 : ℝ) else 0) =
      ∑ _η : ↥Cset → Bool, (1 : ℝ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun σ _ C => σ (C.1.nonempty_of_ne_empty (by
        obtain ⟨x, _, hxC⟩ := Finset.mem_image.mp C.2
        rw [← hxC]
        exact Finset.Nonempty.ne_empty ⟨x, (mem_esComp_iff G ω x x).mpr Relation.ReflTransGen.refl⟩)).choose)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro σ₁ hσ₁ σ₂ hσ₂ heq
      have hc1 := (compat_iff_const_on_comp G ω σ₁).mp (Finset.mem_filter.mp hσ₁).2
      have hc2 := (compat_iff_const_on_comp G ω σ₂).mp (Finset.mem_filter.mp hσ₂).2
      funext x
      let C : ↥Cset := ⟨esComp G ω x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
      have hCne : C.1 ≠ ∅ := Finset.Nonempty.ne_empty
        ⟨x, (mem_esComp_iff G ω x x).mpr Relation.ReflTransGen.refl⟩
      have hrep := congrFun heq C
      have hmem : (C.1.nonempty_of_ne_empty hCne).choose ∈ esComp G ω x :=
        (C.1.nonempty_of_ne_empty hCne).choose_spec
      have hconn := (mem_esComp_iff G ω x _).mp hmem
      rw [hc1 x _ hconn, hc2 x _ hconn]
      exact hrep
    · intro η _
      let σ : V → Bool := fun x => η ⟨esComp G ω x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
      refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (compat_iff_const_on_comp G ω σ).mpr fun x y hxy => ?_⟩, ?_⟩
      · dsimp [σ]; congr 1; exact Subtype.ext ((esComp_eq_iff G ω x y).mpr hxy)
      · funext C; dsimp [σ]
        obtain ⟨x, _, hxC⟩ := Finset.mem_image.mp C.2
        have hCne : C.1 ≠ ∅ := by
          rw [← hxC]; exact Finset.Nonempty.ne_empty ⟨x, (mem_esComp_iff G ω x x).mpr Relation.ReflTransGen.refl⟩
        set r := (C.1.nonempty_of_ne_empty hCne).choose
        have hmem : r ∈ esComp G ω x := by
          rw [hxC]; exact (C.1.nonempty_of_ne_empty hCne).choose_spec
        have hconn : esConn G ω x r := (mem_esComp_iff G ω x r).mp hmem
        congr 1; apply Subtype.ext
        rw [← hxC]; exact (esComp_eq_iff G ω r x).mpr (esConn_symm G ω hconn)
  rw [hbij, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  rfl

lemma sum_compat_pin_eq_pow (G : EdgeGraph V E) (P : Finset V) (ω : E → Bool) :
    (∑ σ : V → Bool, if (∀ v ∈ P, σ v = true) ∧ (∀ e : E, ω e = true → σ (G.u e) = σ (G.v e))
      then (1 : ℝ) else 0) = (2 : ℝ) ^ (esNumFreeComp G P ω) := by
  let Fset := (Finset.univ.filter fun x => ∀ p ∈ P, ¬ esConn G ω x p).image (esComp G ω)
  have hbij : (∑ σ : V → Bool,
        if (∀ v ∈ P, σ v = true) ∧ (∀ e : E, ω e = true → σ (G.u e) = σ (G.v e)) then (1 : ℝ) else 0) =
      ∑ _η : ↥Fset → Bool, (1 : ℝ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun σ _ C => σ (C.1.nonempty_of_ne_empty (by
        obtain ⟨x, _, hxC⟩ := Finset.mem_image.mp C.2
        rw [← hxC]
        exact Finset.Nonempty.ne_empty ⟨x, (mem_esComp_iff G ω x x).mpr Relation.ReflTransGen.refl⟩)).choose)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro σ₁ hσ₁ σ₂ hσ₂ heq
      have hp1 := (Finset.mem_filter.mp hσ₁).2.1
      have hc1 := (compat_iff_const_on_comp G ω σ₁).mp (Finset.mem_filter.mp hσ₁).2.2
      have hp2 := (Finset.mem_filter.mp hσ₂).2.1
      have hc2 := (compat_iff_const_on_comp G ω σ₂).mp (Finset.mem_filter.mp hσ₂).2.2
      funext x
      by_cases htouch : ∃ p ∈ P, esConn G ω x p
      · obtain ⟨p, hp, hxp⟩ := htouch
        rw [hc1 x p hxp, hc2 x p hxp, hp1 p hp, hp2 p hp]
      · push Not at htouch
        let C : ↥Fset := ⟨esComp G ω x, Finset.mem_image.mpr
          ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htouch⟩, rfl⟩⟩
        have hCne : C.1 ≠ ∅ := Finset.Nonempty.ne_empty
          ⟨x, (mem_esComp_iff G ω x x).mpr Relation.ReflTransGen.refl⟩
        have hrep := congrFun heq C
        have hmem : (C.1.nonempty_of_ne_empty hCne).choose ∈ esComp G ω x :=
          (C.1.nonempty_of_ne_empty hCne).choose_spec
        have hconn := (mem_esComp_iff G ω x _).mp hmem
        rw [hc1 x _ hconn, hc2 x _ hconn]
        exact hrep
    · intro η _
      let σ : V → Bool := fun x =>
        if h : ∀ p ∈ P, ¬ esConn G ω x p then
          η ⟨esComp G ω x, Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩⟩
        else true
      refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨fun v hv => by dsimp [σ]; rw [dif_neg (fun h => h v hv Relation.ReflTransGen.refl)],
         (compat_iff_const_on_comp G ω σ).mpr fun x y hxy => ?_⟩⟩, ?_⟩
      · dsimp [σ]
        by_cases hx : ∀ p ∈ P, ¬ esConn G ω x p
        · have hy : ∀ p ∈ P, ¬ esConn G ω y p := fun p hp hyp => hx p hp (hxy.trans hyp)
          rw [dif_pos hx, dif_pos hy]; congr 1; exact Subtype.ext ((esComp_eq_iff G ω x y).mpr hxy)
        · have hy : ¬ ∀ p ∈ P, ¬ esConn G ω y p := fun hy' =>
            hx (fun p hp hxp => hy' p hp ((esConn_symm G ω hxy).trans hxp))
          rw [dif_neg hx, dif_neg hy]
      · funext C; dsimp [σ]
        obtain ⟨x, hx, hxC⟩ := Finset.mem_image.mp C.2
        have hx0 := (Finset.mem_filter.mp hx).2
        have hCne : C.1 ≠ ∅ := by
          rw [← hxC]; exact Finset.Nonempty.ne_empty ⟨x, (mem_esComp_iff G ω x x).mpr Relation.ReflTransGen.refl⟩
        set r := (C.1.nonempty_of_ne_empty hCne).choose
        have hmem : r ∈ esComp G ω x := by
          rw [hxC]; exact (C.1.nonempty_of_ne_empty hCne).choose_spec
        have hconn : esConn G ω x r := (mem_esComp_iff G ω x r).mp hmem
        have hrep0 : ∀ p ∈ P, ¬ esConn G ω r p :=
          fun p hp hcp => hx0 p hp (hconn.trans hcp)
        rw [dif_pos hrep0]
        congr 1; apply Subtype.ext
        rw [← hxC]; exact (esComp_eq_iff G ω r x).mpr (esConn_symm G ω hconn)
  rw [hbij, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  rfl

lemma sum_compat_pin_spin_eq (G : EdgeGraph V E) (P : Finset V) (g : V) (ω : E → Bool) :
    (∑ σ : V → Bool, if (∀ v ∈ P, σ v = true) ∧ (∀ e : E, ω e = true → σ (G.u e) = σ (G.v e))
      then spin (σ g) else 0) =
    if ∃ p ∈ P, esConn G ω g p then (2 : ℝ) ^ (esNumFreeComp G P ω) else 0 := by
  by_cases htouch : ∃ p ∈ P, esConn G ω g p
  · rw [if_pos htouch, ← sum_compat_pin_eq_pow G P ω]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs with h
    · obtain ⟨p, hp, hgp⟩ := htouch
      have hg : σ g = true := ((compat_iff_const_on_comp G ω σ).mp h.2 g p hgp).trans (h.1 p hp)
      rw [hg]; rfl
    · rfl
  · rw [if_neg htouch]
    -- Flip spins on `esComp G ω g`: preserves `σ|_P = true` and compatibility, negates `spin (σ g)`!
    let flipG : (V → Bool) → (V → Bool) := fun σ v => if v ∈ esComp G ω g then !σ v else σ v
    have hinv : Function.Involutive flipG := fun σ => by funext v; dsimp [flipG]; split_ifs <;> simp
    have hpres : ∀ σ : V → Bool,
        ((∀ v ∈ P, flipG σ v = true) ∧ (∀ e : E, ω e = true → flipG σ (G.u e) = flipG σ (G.v e))) ↔
        ((∀ v ∈ P, σ v = true) ∧ (∀ e : E, ω e = true → σ (G.u e) = σ (G.v e))) := by
      intro σ
      have hP : ∀ v ∈ P, v ∉ esComp G ω g := fun v hv hmem =>
        htouch ⟨v, hv, (mem_esComp_iff G ω g v).mp hmem⟩
      have hedge : ∀ e : E, ω e = true → (G.u e ∈ esComp G ω g ↔ G.v e ∈ esComp G ω g) := by
        intro e he; simp only [mem_esComp_iff]
        exact ⟨fun h => h.tail ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩,
               fun h => h.tail ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩⟩
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun v hv => by simpa [flipG, hP v hv] using h1 v hv, fun e he => ?_⟩
        have := h2 e he
        dsimp [flipG] at this
        by_cases hu : G.u e ∈ esComp G ω g
        · have hv := (hedge e he).mp hu
          simp only [hu, hv, ↓reduceIte, Bool.not_inj_iff] at this; exact this
        · have hv : G.v e ∉ esComp G ω g := fun h => hu ((hedge e he).mpr h)
          simp only [hu, hv, ↓reduceIte] at this; exact this
      · rintro ⟨h1, h2⟩
        refine ⟨fun v hv => by simp [flipG, hP v hv, h1 v hv], fun e he => ?_⟩
        dsimp [flipG]
        by_cases hu : G.u e ∈ esComp G ω g
        · have hv := (hedge e he).mp hu
          simp [hu, hv, h2 e he]
        · have hv : G.v e ∉ esComp G ω g := fun h => hu ((hedge e he).mpr h)
          simp [hu, hv, h2 e he]
    set S := ∑ σ : V → Bool,
      if (∀ v ∈ P, σ v = true) ∧ (∀ e : E, ω e = true → σ (G.u e) = σ (G.v e)) then spin (σ g) else 0
    suffices hS : S = -S by linarith
    conv_lhs => dsimp only [S]; rw [← Equiv.sum_comp hinv.toPerm]
    rw [show -S = ∑ σ : V → Bool, -(if (∀ v ∈ P, σ v = true) ∧
        (∀ e : E, ω e = true → σ (G.u e) = σ (G.v e)) then spin (σ g) else 0) from by
      dsimp [S]; rw [Finset.sum_neg_distrib]]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Function.Involutive.coe_toPerm, hpres σ]
    have hg : g ∈ esComp G ω g := (mem_esComp_iff G ω g g).mpr Relation.ReflTransGen.refl
    split_ifs
    · dsimp [flipG]; rw [if_pos hg, spin_not]
    · simp

/-- **FKG comparison for FK (`q = 2`) connectivity vs wired `+`-pin magnetization:**
`(∑_{ω : C_g(ω) ∩ P ≠ ∅} esWeight G ω * 2^{κ(ω)}) / (∑_ω esWeight G ω * 2^{κ(ω)}) ≤
 (∑_{ω : C_g(ω) ∩ P ≠ ∅} esWeight G ω * 2^{κ_P(ω)}) / (∑_ω esWeight G ω * 2^{κ_P(ω)})`. -/
lemma es_connectProb_le_wired (G : EdgeGraph V E) (P : Finset V) (g : V) :
    (∑ ω : E → Bool, if ∃ p ∈ P, esConn G ω g p
      then esWeight G ω * (2 : ℝ) ^ (esNumComp G ω) else 0) /
    (∑ ω : E → Bool, esWeight G ω * (2 : ℝ) ^ (esNumComp G ω)) ≤
    (∑ ω : E → Bool, if ∃ p ∈ P, esConn G ω g p
      then esWeight G ω * (2 : ℝ) ^ (esNumFreeComp G P ω) else 0) /
    (∑ ω : E → Bool, esWeight G ω * (2 : ℝ) ^ (esNumFreeComp G P ω)) := by
  let μ : (E → Bool) → ℝ := fun ω => esWeight G ω * (2 : ℝ) ^ (esNumFreeComp G P ω)
  let f : (E → Bool) → ℝ := fun ω => if ∃ p ∈ P, esConn G ω g p then 1 else 0
  let M : ℝ := (2 : ℝ) ^ (Fintype.card V)
  let g_inc : (E → Bool) → ℝ := fun ω => M - (2 : ℝ) ^ (esNumTouchComp G P ω)
  have hμ_nn : 0 ≤ μ := fun ω => mul_nonneg (esWeight_nonneg G ω) (by positivity)
  have hf_nn : 0 ≤ f := fun ω => by dsimp [f]; split_ifs <;> norm_num
  have htouch_le : ∀ ω, esNumTouchComp G P ω ≤ Fintype.card V := fun ω => by
    unfold esNumTouchComp
    exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))
  have hg_nn : 0 ≤ g_inc := fun ω => sub_nonneg.mpr
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (htouch_le ω))
  have hf_mono : Monotone f := fun ω₁ ω₂ hω => by
    dsimp [f]; split_ifs with h1 h2
    · exact le_rfl
    · obtain ⟨p, hp, hgp⟩ := h1; exact absurd ⟨p, hp, esConn_mono G hω hgp⟩ h2
    · exact zero_le_one
    · exact le_rfl
  have hg_mono : Monotone g_inc := fun ω₁ ω₂ hω =>
    sub_le_sub_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (esNumTouchComp_antitone G P hω)) M
  have hlog : ∀ a b : E → Bool, μ a * μ b ≤ μ (a ⊓ b) * μ (a ⊔ b) := fun a b => by
    dsimp [μ]
    have hpow : (2 : ℝ) ^ (esNumFreeComp G P a) * (2 : ℝ) ^ (esNumFreeComp G P b) ≤
        (2 : ℝ) ^ (esNumFreeComp G P (a ⊔ b)) * (2 : ℝ) ^ (esNumFreeComp G P (a ⊓ b)) := by
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (esNumFreeComp_supermodular G P a b)
    calc esWeight G a * (2 : ℝ) ^ (esNumFreeComp G P a) * (esWeight G b * (2 : ℝ) ^ (esNumFreeComp G P b))
        = (esWeight G a * esWeight G b) *
            ((2 : ℝ) ^ (esNumFreeComp G P a) * (2 : ℝ) ^ (esNumFreeComp G P b)) := by ring
      _ = (esWeight G (a ⊔ b) * esWeight G (a ⊓ b)) *
            ((2 : ℝ) ^ (esNumFreeComp G P a) * (2 : ℝ) ^ (esNumFreeComp G P b)) := by
          rw [esWeight_mul_eq]
      _ ≤ (esWeight G (a ⊔ b) * esWeight G (a ⊓ b)) *
            ((2 : ℝ) ^ (esNumFreeComp G P (a ⊔ b)) * (2 : ℝ) ^ (esNumFreeComp G P (a ⊓ b))) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg (esWeight_nonneg G _) (esWeight_nonneg G _))
      _ = _ := by ring
  have hfkg := fkg (μ := μ) (f := f) (g := g_inc) hμ_nn hf_nn hg_nn hf_mono hg_mono hlog
  -- Expand `g_inc = M - 2^{c_P}` and note `μ ω * 2^{c_P ω} = esWeight G ω * 2^{κ ω}`!
  have hμ_full : ∀ ω, μ ω * (2 : ℝ) ^ (esNumTouchComp G P ω) =
      esWeight G ω * (2 : ℝ) ^ (esNumComp G ω) := fun ω => by
    dsimp [μ]; rw [esNumComp_eq_free_add_touch G P ω, pow_add]; ring
  have hden1_pos : 0 < ∑ ω : E → Bool, esWeight G ω * (2 : ℝ) ^ (esNumComp G ω) := by
    refine Finset.sum_pos' (fun ω _ => mul_nonneg (esWeight_nonneg G ω) (by positivity))
      ⟨fun _ => false, Finset.mem_univ _, ?_⟩
    have h1 : esWeight G (fun _ => false) = 1 := Finset.prod_eq_one fun _ _ => by simp
    rw [h1, one_mul]; positivity
  have hden2_pos : 0 < ∑ ω : E → Bool, μ ω := by
    refine Finset.sum_pos' (fun ω _ => hμ_nn ω)
      ⟨fun _ => false, Finset.mem_univ _, ?_⟩
    dsimp [μ]
    have h1 : esWeight G (fun _ => false) = 1 := Finset.prod_eq_one fun _ _ => by simp
    rw [h1, one_mul]; positivity
  -- Rewrite sums in `hfkg` in terms of `Z1, N1` (full) and `Z2, N2` (wired).
  set Z1 := ∑ ω : E → Bool, esWeight G ω * (2 : ℝ) ^ (esNumComp G ω)
  set N1 := ∑ ω : E → Bool, if ∃ p ∈ P, esConn G ω g p
      then esWeight G ω * (2 : ℝ) ^ (esNumComp G ω) else 0
  set Z2 := ∑ ω : E → Bool, μ ω
  set N2 := ∑ ω : E → Bool, if ∃ p ∈ P, esConn G ω g p then μ ω else 0
  have h1 : (∑ ω : E → Bool, μ ω * f ω) = N2 :=
    Finset.sum_congr rfl fun ω _ => by dsimp [f]; split_ifs <;> simp
  have h2 : (∑ ω : E → Bool, μ ω * g_inc ω) = M * Z2 - Z1 := by
    have : ∀ ω, μ ω * g_inc ω = M * μ ω - esWeight G ω * (2 : ℝ) ^ (esNumComp G ω) := fun ω => by
      dsimp [g_inc]; rw [mul_sub, hμ_full ω]; ring
    simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
  have h3 : (∑ ω : E → Bool, μ ω * (f ω * g_inc ω)) = M * N2 - N1 := by
    have : ∀ ω, μ ω * (f ω * g_inc ω) =
        M * (if ∃ p ∈ P, esConn G ω g p then μ ω else 0) -
        (if ∃ p ∈ P, esConn G ω g p then esWeight G ω * (2 : ℝ) ^ (esNumComp G ω) else 0) := fun ω => by
      dsimp [f, g_inc]; split_ifs
      · rw [one_mul, mul_sub, hμ_full ω]; ring
      · simp
    simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
  rw [h1, h2, h3] at hfkg
  rw [div_le_div_iff₀ hden1_pos hden2_pos]
  nlinarith

end EdwardsSokal

/-! ### 3. Deterministic Cut Inequality (`fg_cut_pair_le_sum_pin`) -/

/-- **Exact Vertex-Cutset Markov Representation:**
if `x ∈ U`, `g ∉ U ∪ S`, and no edge of `F` connects `U` to `(U ∪ S)ᶜ`, then
`F.condMeanOnConst {g} b (fun σ => spin (σ x))` equals the expectation under `F` conditioned on
`σ g = b` of `spinMean J_U (h_ext σ) x`, where `J_U` is `F` restricted to `U` and
`h_ext σ u = ∑ s ∈ S, F.J u s * spin (σ s)`. -/
private lemma fg_condMean_eq_expect_inside {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (U S : Finset V) (x g : V) (b : Bool)
    (hdisj : Disjoint U S) (hx : x ∈ U) (hgU : g ∉ U)
    (hcut : ∀ u ∈ U, ∀ w : V, w ∉ U → w ∉ S → F.J u w = 0) :
    let J_U : ↥U → ↥U → ℝ := fun a c => F.J a.1 c.1
    let h_ext : (V → Bool) → ↥U → ℝ := fun σ u => ∑ s ∈ S, F.J u.1 s * spin (σ s)
    F.condMeanOnConst {g} b (fun σ => spin (σ x)) =
      F.condMeanOnConst {g} b (fun σ => spinMean J_U (h_ext σ) ⟨x, hx⟩) := by
  intro J_U h_ext
  let eqv : (V → Bool) ≃ ((↥U → Bool) × ({v : V // v ∉ U} → Bool)) :=
    { toFun := fun σ => (fun u => σ u.1, fun w => σ w.1)
      invFun := fun p v => if hv : v ∈ U then p.1 ⟨v, hv⟩ else p.2 ⟨v, hv⟩
      left_inv := fun σ => funext fun v => by dsimp only; split_ifs <;> rfl
      right_inv := fun p => Prod.ext (funext fun u => by dsimp only; exact dif_pos u.2)
        (funext fun w => by dsimp only; exact dif_neg w.2) }
  let W_out (ξ : {v : V // v ∉ U} → Bool) : ℝ :=
    Real.exp ((1 / 2 : ℝ) * ∑ w₁ : {v : V // v ∉ U}, ∑ w₂ : {v : V // v ∉ U},
      F.J w₁.1 w₂.1 * (spin (ξ w₁) * spin (ξ w₂)))
  let h_out (ξ : {v : V // v ∉ U} → Bool) : ↥U → ℝ :=
    fun u => ∑ s ∈ S, F.J u.1 s * spin (eqv.symm (fun _ => true, ξ) s)
  have hh_eq : ∀ (τ : ↥U → Bool) (ξ : {v : V // v ∉ U} → Bool),
      h_ext (eqv.symm (τ, ξ)) = h_out ξ := by
    intro τ ξ; funext u; dsimp [h_ext, h_out]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsU : s ∉ U := Finset.disjoint_right.mp hdisj hs
    simp [eqv, hsU]
  have hwt_split : ∀ (τ : ↥U → Bool) (ξ : {v : V // v ∉ U} → Bool),
      weight F.J 0 (eqv.symm (τ, ξ)) = W_out ξ * weight J_U (h_out ξ) τ := by
    intro τ ξ
    unfold weight W_out interaction
    rw [← Real.exp_add]
    congr 1
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    let σ := eqv.symm (τ, ξ)
    have hsplit : ∀ f : V → ℝ, (∑ v : V, f v) = (∑ u : ↥U, f u.1) + ∑ w : {v : V // v ∉ U}, f w.1 := by
      intro f
      have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : V => v ∈ U) f).symm
      rw [h1]; congr 1
      · rw [Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_coe_sort U]
      · exact Finset.sum_subtype (Finset.univ.filter fun v : V => v ∉ U) (p := fun v => v ∉ U) (fun v => by simp) f
    have hdouble : (∑ a : V, ∑ c : V, F.J a c * (spin (σ a) * spin (σ c))) =
        (∑ u₁ : ↥U, ∑ u₂ : ↥U, F.J u₁.1 u₂.1 * (spin (σ u₁.1) * spin (σ u₂.1))) +
        (∑ u : ↥U, ∑ w : {v : V // v ∉ U}, F.J u.1 w.1 * (spin (σ u.1) * spin (σ w.1))) +
        (∑ w : {v : V // v ∉ U}, ∑ u : ↥U, F.J w.1 u.1 * (spin (σ w.1) * spin (σ u.1))) +
        (∑ w₁ : {v : V // v ∉ U}, ∑ w₂ : {v : V // v ∉ U}, F.J w₁.1 w₂.1 * (spin (σ w₁.1) * spin (σ w₂.1))) := by
      rw [hsplit]; simp_rw [hsplit, Finset.sum_add_distrib]; ring
    have hcross1 : (∑ w : {v : V // v ∉ U}, ∑ u : ↥U, F.J w.1 u.1 * (spin (σ w.1) * spin (σ u.1))) =
        ∑ u : ↥U, ∑ w : {v : V // v ∉ U}, F.J u.1 w.1 * (spin (σ u.1) * spin (σ w.1)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by rw [F.symm]; ring
    have hcross2 : (∑ u : ↥U, ∑ w : {v : V // v ∉ U}, F.J u.1 w.1 * (spin (σ u.1) * spin (σ w.1))) =
        ∑ u : ↥U, h_out ξ u * spin (τ u) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have hσu : σ u.1 = τ u := dif_pos u.2
      have hinner : (∑ w : {v : V // v ∉ U}, F.J u.1 w.1 * (spin (σ u.1) * spin (σ w.1))) =
          (∑ s ∈ S, F.J u.1 s * spin (eqv.symm (fun _ => true, ξ) s)) * spin (τ u) := by
        rw [Finset.sum_mul]
        have hsub : (∑ w : {v : V // v ∉ U}, F.J u.1 w.1 * (spin (σ u.1) * spin (σ w.1))) =
            ∑ w ∈ Finset.univ.filter (fun v : V => v ∉ U), F.J u.1 w * (spin (σ u.1) * spin (σ w)) :=
          (Finset.sum_subtype (Finset.univ.filter fun v : V => v ∉ U) (p := fun v => v ∉ U)
            (fun v => by simp) (fun w => F.J u.1 w * (spin (σ u.1) * spin (σ w)))).symm
        rw [hsub]
        have hSsub : S ⊆ Finset.univ.filter (fun v : V => v ∉ U) := fun s hs =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ s, Finset.disjoint_right.mp hdisj hs⟩
        rw [← Finset.sum_subset hSsub]
        · refine Finset.sum_congr rfl fun s hs => ?_
          have hsU : s ∉ U := Finset.disjoint_right.mp hdisj hs
          have hσs : σ s = eqv.symm (fun _ => true, ξ) s := by simp [σ, eqv, hsU]
          rw [hσu, hσs]; ring
        · intro w hw hnotS
          have hwU := (Finset.mem_filter.mp hw).2
          rw [hcut u.1 u.2 w hwU hnotS, zero_mul]
      exact hinner
    have hin : (∑ u₁ : ↥U, ∑ u₂ : ↥U, F.J u₁.1 u₂.1 * (spin (σ u₁.1) * spin (σ u₂.1))) =
        ∑ u₁ : ↥U, ∑ u₂ : ↥U, J_U u₁ u₂ * (spin (τ u₁) * spin (τ u₂)) :=
      Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => by
        have h1 : σ u₁.1 = τ u₁ := dif_pos u₁.2
        have h2 : σ u₂.1 = τ u₂ := dif_pos u₂.2
        rw [h1, h2]
    have hout : (∑ w₁ : {v : V // v ∉ U}, ∑ w₂ : {v : V // v ∉ U},
        F.J w₁.1 w₂.1 * (spin (σ w₁.1) * spin (σ w₂.1))) =
        ∑ w₁ : {v : V // v ∉ U}, ∑ w₂ : {v : V // v ∉ U},
          F.J w₁.1 w₂.1 * (spin (ξ w₁) * spin (ξ w₂)) :=
      Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => by
        have h1 : σ w₁.1 = ξ w₁ := dif_neg w₁.2
        have h2 : σ w₂.1 = ξ w₂ := dif_neg w₂.2
        rw [h1, h2]
    rw [hdouble, hcross1, hcross2, hin, hout]; ring
  unfold FiniteGraph.condMeanOnConst
  congr 1
  rw [← Equiv.sum_comp eqv.symm, ← Equiv.sum_comp eqv.symm,
      Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  have hg_iff : ∀ τ : ↥U → Bool, (∀ v ∈ ({g} : Finset V), eqv.symm (τ, ξ) v = b) ↔
      ξ ⟨g, hgU⟩ = b := fun τ => by
    simp only [Finset.mem_singleton, forall_eq]
    change (if h : g ∈ U then τ ⟨g, h⟩ else ξ ⟨g, h⟩) = b ↔ _
    rw [dif_neg hgU]
  by_cases hξ : ξ ⟨g, hgU⟩ = b
  · have h1 : (∑ τ : ↥U → Bool, if ∀ v ∈ ({g} : Finset V), eqv.symm (τ, ξ) v = b
        then weight F.J 0 (eqv.symm (τ, ξ)) * spin (eqv.symm (τ, ξ) x) else 0) =
        W_out ξ * ∑ τ : ↥U → Bool, weight J_U (h_out ξ) τ * spin (τ ⟨x, hx⟩) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [if_pos ((hg_iff τ).mpr hξ), hwt_split τ ξ]; simp [eqv, hx, mul_assoc]
    have h2 : (∑ τ : ↥U → Bool, if ∀ v ∈ ({g} : Finset V), eqv.symm (τ, ξ) v = b
        then weight F.J 0 (eqv.symm (τ, ξ)) * spinMean J_U (h_ext (eqv.symm (τ, ξ))) ⟨x, hx⟩ else 0) =
        W_out ξ * ((∑ τ : ↥U → Bool, weight J_U (h_out ξ) τ) * spinMean J_U (h_out ξ) ⟨x, hx⟩) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [if_pos ((hg_iff τ).mpr hξ), hwt_split τ ξ, hh_eq τ ξ]; ring
    rw [h1, h2]; congr 1
    unfold spinMean gibbsMean partitionFn
    exact (mul_div_cancel₀ _ (partitionFn_pos J_U (h_out ξ)).ne').symm
  · refine Finset.sum_congr rfl fun τ _ => by
      rw [if_neg (fun h => hξ ((hg_iff τ).mp h)), if_neg (fun h => hξ ((hg_iff τ).mp h))]

/-- Restricting `J` to `U ∪ Δ` with `+` boundary on `Δ` gives `spinMean J_U h_diff x ≤ J.condMeanOnConst Δ true σ_x`. -/
private lemma spinMean_interior_le_condMeanOnConst {V : Type} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (U Δ : Finset V) (x : V) (hx : x ∈ U) (hΔU : Disjoint U Δ) :
    let J_U : ↥U → ↥U → ℝ := fun a c => J.J a.1 c.1
    let h_diff : ↥U → ℝ := fun u => ∑ s ∈ Δ, J.J u.1 s
    spinMean J_U h_diff ⟨x, hx⟩ ≤ J.condMeanOnConst Δ true (fun τ => spin (τ x)) := by
  intro J_U h_diff
  let J₀ : FiniteGraph V :=
    { J := fun a b => if (a ∈ U ∧ b ∈ U) ∨ (a ∈ U ∧ b ∈ Δ) ∨ (a ∈ Δ ∧ b ∈ U) then J.J a b else 0
      symm := fun a b => by
        by_cases h : (a ∈ U ∧ b ∈ U) ∨ (a ∈ U ∧ b ∈ Δ) ∨ (a ∈ Δ ∧ b ∈ U)
        · have h' : (b ∈ U ∧ a ∈ U) ∨ (b ∈ U ∧ a ∈ Δ) ∨ (b ∈ Δ ∧ a ∈ U) := by tauto
          simp [h, h', J.symm]
        · have h' : ¬ ((b ∈ U ∧ a ∈ U) ∨ (b ∈ U ∧ a ∈ Δ) ∨ (b ∈ Δ ∧ a ∈ U)) := by tauto
          simp [h, h']
      diag := fun a => by split_ifs; exact J.diag a; rfl
      nonneg := fun a b => by split_ifs; exact J.nonneg a b; exact le_rfl }
  have hJ₀_sub : J₀.IsSubgraph J := fun a b => by
    dsimp [J₀]; split_ifs; exact le_rfl; exact J.nonneg a b
  have hmono := fg_condMeanOnConst_mono hJ₀_sub (Finset.Subset.refl Δ) x
  suffices hJ₀_eq : J₀.condMeanOnConst Δ true (fun τ => spin (τ x)) = spinMean J_U h_diff ⟨x, hx⟩ by
    linarith
  let eqv : (V → Bool) ≃ ((↥U → Bool) × ({v : V // v ∉ U} → Bool)) :=
    { toFun := fun σ => (fun u => σ u.1, fun w => σ w.1)
      invFun := fun p v => if hv : v ∈ U then p.1 ⟨v, hv⟩ else p.2 ⟨v, hv⟩
      left_inv := fun σ => funext fun v => by dsimp only; split_ifs <;> rfl
      right_inv := fun p => Prod.ext (funext fun u => dif_pos u.2) (funext fun w => dif_neg w.2) }
  have hwt0 : ∀ (τ : ↥U → Bool) (ξ : {v : V // v ∉ U} → Bool),
      (∀ v ∈ Δ, eqv.symm (τ, ξ) v = true) →
      weight J₀.J 0 (eqv.symm (τ, ξ)) = weight J_U h_diff τ := by
    intro τ ξ hξΔ
    unfold weight interaction; congr 1
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    let σ := eqv.symm (τ, ξ)
    have hsplit : ∀ f : V → ℝ, (∑ v : V, f v) = (∑ u : ↥U, f u.1) + ∑ w : {v : V // v ∉ U}, f w.1 := by
      intro f
      have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : V => v ∈ U) f).symm
      rw [h1]; congr 1
      · rw [Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_coe_sort U]
      · exact Finset.sum_subtype (Finset.univ.filter fun v : V => v ∉ U) (p := fun v => v ∉ U) (fun v => by simp) f
    have hdouble : (∑ a : V, ∑ c : V, J₀.J a c * (spin (σ a) * spin (σ c))) =
        (∑ u₁ : ↥U, ∑ u₂ : ↥U, J₀.J u₁.1 u₂.1 * (spin (σ u₁.1) * spin (σ u₂.1))) +
        (∑ u : ↥U, ∑ w : {v : V // v ∉ U}, J₀.J u.1 w.1 * (spin (σ u.1) * spin (σ w.1))) +
        (∑ w : {v : V // v ∉ U}, ∑ u : ↥U, J₀.J w.1 u.1 * (spin (σ w.1) * spin (σ u.1))) +
        (∑ w₁ : {v : V // v ∉ U}, ∑ w₂ : {v : V // v ∉ U}, J₀.J w₁.1 w₂.1 * (spin (σ w₁.1) * spin (σ w₂.1))) := by
      rw [hsplit]; simp_rw [hsplit, Finset.sum_add_distrib]; ring
    have hout0 : (∑ w₁ : {v : V // v ∉ U}, ∑ w₂ : {v : V // v ∉ U},
        J₀.J w₁.1 w₂.1 * (spin (σ w₁.1) * spin (σ w₂.1))) = 0 :=
      Finset.sum_eq_zero fun w₁ _ => Finset.sum_eq_zero fun w₂ _ => by
        dsimp [J₀]; rw [ite_eq_right (by simp [w₁.2, w₂.2]), zero_mul]
    have hcross1 : (∑ w : {v : V // v ∉ U}, ∑ u : ↥U, J₀.J w.1 u.1 * (spin (σ w.1) * spin (σ u.1))) =
        ∑ u : ↥U, ∑ w : {v : V // v ∉ U}, J₀.J u.1 w.1 * (spin (σ u.1) * spin (σ w.1)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by rw [J₀.symm]; ring
    have hcross2 : (∑ u : ↥U, ∑ w : {v : V // v ∉ U}, J₀.J u.1 w.1 * (spin (σ u.1) * spin (σ w.1))) =
        ∑ u : ↥U, h_diff u * spin (τ u) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have hσu : σ u.1 = τ u := dif_pos u.2
      dsimp [h_diff]; rw [Finset.sum_mul]
      have hsub : (∑ w : {v : V // v ∉ U}, J₀.J u.1 w.1 * (spin (σ u.1) * spin (σ w.1))) =
          ∑ w ∈ Finset.univ.filter (fun v : V => v ∉ U), J₀.J u.1 w * (spin (σ u.1) * spin (σ w)) :=
        (Finset.sum_subtype (Finset.univ.filter fun v : V => v ∉ U) (p := fun v => v ∉ U)
          (fun v => by simp) (fun w => J₀.J u.1 w * (spin (σ u.1) * spin (σ w)))).symm
      rw [hsub]
      have hΔsub : Δ ⊆ Finset.univ.filter (fun v : V => v ∉ U) := fun s hs =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ s, Finset.disjoint_right.mp hΔU hs⟩
      rw [← Finset.sum_subset hΔsub]
      · refine Finset.sum_congr rfl fun s hs => ?_
        have hJeq : J₀.J u.1 s = J.J u.1 s := by dsimp [J₀]; rw [ite_eq_left (Or.inr (Or.inl ⟨u.2, hs⟩))]
        have hσs : σ s = true := hξΔ s hs
        rw [hJeq, hσu, hσs]; simp [spin]
      · intro w hw hnotΔ
        have hwU := (Finset.mem_filter.mp hw).2
        dsimp [J₀]; rw [ite_eq_right (by simp [hwU, hnotΔ]), zero_mul]
    have hin : (∑ u₁ : ↥U, ∑ u₂ : ↥U, J₀.J u₁.1 u₂.1 * (spin (σ u₁.1) * spin (σ u₂.1))) =
        ∑ u₁ : ↥U, ∑ u₂ : ↥U, J_U u₁ u₂ * (spin (τ u₁) * spin (τ u₂)) :=
      Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => by
        have hJeq : J₀.J u₁.1 u₂.1 = J.J u₁.1 u₂.1 := by dsimp [J₀]; rw [ite_eq_left (Or.inl ⟨u₁.2, u₂.2⟩)]
        have h1 : σ u₁.1 = τ u₁ := dif_pos u₁.2
        have h2 : σ u₂.1 = τ u₂ := dif_pos u₂.2
        rw [hJeq, h1, h2]
    rw [hdouble, hout0, add_zero, hcross1, hcross2, hin]; ring
  unfold FiniteGraph.condMeanOnConst spinMean gibbsMean partitionFn
  rw [← Equiv.sum_comp eqv.symm, ← Equiv.sum_comp eqv.symm,
      Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  have hcond : ∀ (τ : ↥U → Bool) (ξ : {v : V // v ∉ U} → Bool),
      (∀ v ∈ Δ, eqv.symm (τ, ξ) v = true) ↔ (∀ v ∈ Δ, eqv.symm (fun _ => true, ξ) v = true) :=
    fun τ ξ => forall₂_congr fun v hv => by
      have hvU : v ∉ U := Finset.disjoint_right.mp hΔU hv; simp [eqv, hvU]
  let Sξ := Finset.univ.filter fun ξ : {v : V // v ∉ U} → Bool =>
    ∀ v ∈ Δ, eqv.symm (fun _ => true, ξ) v = true
  have hnum : (∑ ξ : {v : V // v ∉ U} → Bool, ∑ τ : ↥U → Bool,
      if ∀ v ∈ Δ, eqv.symm (τ, ξ) v = true
      then weight J₀.J 0 (eqv.symm (τ, ξ)) * spin (eqv.symm (τ, ξ) x) else 0) =
      (Sξ.card : ℝ) * (∑ τ : ↥U → Bool, weight J_U h_diff τ * spin (τ ⟨x, hx⟩)) := by
    have h1 : ∀ ξ : {v : V // v ∉ U} → Bool,
        (∑ τ : ↥U → Bool, if ∀ v ∈ Δ, eqv.symm (τ, ξ) v = true
          then weight J₀.J 0 (eqv.symm (τ, ξ)) * spin (eqv.symm (τ, ξ) x) else 0) =
        if ξ ∈ Sξ then ∑ τ : ↥U → Bool, weight J_U h_diff τ * spin (τ ⟨x, hx⟩) else 0 := by
      intro ξ
      by_cases hξ : ξ ∈ Sξ
      · rw [ite_eq_left hξ]
        have hξ' := (Finset.mem_filter.mp hξ).2
        refine Finset.sum_congr rfl fun τ _ => ?_
        have hτ := (hcond τ ξ).mpr hξ'
        rw [ite_eq_left hτ, hwt0 τ ξ hτ]; simp [eqv, hx]
      · rw [ite_eq_right hξ]
        refine Finset.sum_eq_zero fun τ _ => ite_eq_right fun h =>
          hξ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcond τ ξ).mp h⟩)
    rw [Finset.sum_congr rfl fun ξ _ => h1 ξ, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hden : (∑ ξ : {v : V // v ∉ U} → Bool, ∑ τ : ↥U → Bool,
      if ∀ v ∈ Δ, eqv.symm (τ, ξ) v = true
      then weight J₀.J 0 (eqv.symm (τ, ξ)) else 0) =
      (Sξ.card : ℝ) * (∑ τ : ↥U → Bool, weight J_U h_diff τ) := by
    have h1 : ∀ ξ : {v : V // v ∉ U} → Bool,
        (∑ τ : ↥U → Bool, if ∀ v ∈ Δ, eqv.symm (τ, ξ) v = true
          then weight J₀.J 0 (eqv.symm (τ, ξ)) else 0) =
        if ξ ∈ Sξ then ∑ τ : ↥U → Bool, weight J_U h_diff τ else 0 := by
      intro ξ
      by_cases hξ : ξ ∈ Sξ
      · rw [ite_eq_left hξ]
        have hξ' := (Finset.mem_filter.mp hξ).2
        refine Finset.sum_congr rfl fun τ _ => ?_
        have hτ := (hcond τ ξ).mpr hξ'
        rw [ite_eq_left hτ, hwt0 τ ξ hτ]
      · rw [ite_eq_right hξ]
        refine Finset.sum_eq_zero fun τ _ => ite_eq_right fun h =>
          hξ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcond τ ξ).mp h⟩)
    rw [Finset.sum_congr rfl fun ξ _ => h1 ξ, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hcard_pos : (0 : ℝ) < (Sξ.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨fun _ => true,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => by
        have hvU : v ∉ U := Finset.disjoint_right.mp hΔU hv; simp [eqv, hvU]⟩⟩)
  rw [hnum, hden, mul_div_mul_left _ _ hcard_pos.ne']

private lemma condMeanOnConst_filter_biUnion_le {V ι : Type} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (J : FiniteGraph V) (idx : Finset ι) (P : ι → Finset V) (C_g : Finset V) (x : V) :
    J.condMeanOnConst ((idx.biUnion P).filter fun s => s ∈ C_g) true (fun τ => spin (τ x)) ≤
      ∑ w ∈ idx, (if (P w ∩ C_g).Nonempty then 1 else 0) *
        J.condMeanOnConst (P w) true (fun τ => spin (τ x)) := by
  have hΔ_eq : (idx.biUnion P).filter (fun s => s ∈ C_g) = idx.biUnion (fun w => P w ∩ C_g) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_inter]
    exact ⟨fun ⟨⟨w, hw, hsw⟩, hc⟩ => ⟨w, hw, hsw, hc⟩, fun ⟨w, hw, hsw, hc⟩ => ⟨⟨w, hw, hsw⟩, hc⟩⟩
  rw [hΔ_eq]
  refine (dss_condMeanOnConst_biUnion_le J idx (fun w => P w ∩ C_g) x).trans ?_
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases hhit : (P w ∩ C_g).Nonempty
  · rw [ite_eq_left hhit, one_mul]
    exact fg_condMeanOnConst_mono (fun _ _ => le_rfl) Finset.inter_subset_left x
  · rw [ite_eq_right hhit, zero_mul]
    rw [Finset.not_nonempty_iff_eq_empty.mp hhit]
    have h0 : J.condMeanOnConst ∅ true (fun τ => spin (τ x)) = 0 := by
      unfold FiniteGraph.condMeanOnConst
      simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ↓reduceIte]
      exact spinMean_zero_field J.J x
    linarith

set_option maxHeartbeats 600000 in
/-- **Deterministic Vertex-Cutset Pin Inequality (`Ordered` Lemma 4.1 core):**
Let `F` be any finite ferromagnetic graph, `J` a subgraph of `F` agreeing with `F` on all edges
incident to `U`, and `S = idx.biUnion P` a separating set with `Disjoint U S`, `x ∈ U`,
`g ∉ U ∪ S`, and no edge of `F` from `U` to `(U ∪ S)ᶜ`. Then:
`F.pair x g ≤ ∑ w ∈ idx, F.condMeanOnConst (P w) true (fun σ => spin (σ g)) * J.condMeanOnConst (P w) true (fun σ => spin (σ x))`. -/
theorem fg_cut_pair_le_sum_pin {V ι : Type} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (F J : FiniteGraph V) (U : Finset V) (idx : Finset ι) (P : ι → Finset V) (x g : V)
    (hJF : J.IsSubgraph F)
    (hJ_eq_U : ∀ u ∈ U, ∀ w : V, J.J u w = F.J u w)
    (hdisj : Disjoint U (idx.biUnion P))
    (hx : x ∈ U) (hgU : g ∉ U) (hgS : g ∉ idx.biUnion P)
    (hcut : ∀ u ∈ U, ∀ w : V, w ∉ U → w ∉ idx.biUnion P → F.J u w = 0) :
    F.pair x g ≤ ∑ w ∈ idx,
      F.condMeanOnConst (P w) true (fun σ => spin (σ g)) *
      J.condMeanOnConst (P w) true (fun σ => spin (σ x)) := by
  letI : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let G := fgEdgeGraph F
  set S := idx.biUnion P
  let J_U : FiniteGraph ↥U :=
    { J := fun a c => F.J a.1 c.1
      symm := fun a c => F.symm a.1 c.1
      diag := fun a => F.diag a.1
      nonneg := fun a c => F.nonneg a.1 c.1 }
  let h_ext : (V → Bool) → ↥U → ℝ := fun σ u => ∑ s ∈ S, F.J u.1 s * spin (σ s)
  let φ : (V → Bool) → ℝ := fun σ => spinMean J_U.J (h_ext σ) ⟨x, hx⟩
  -- Step 1: `2 * F.pair x g = F.condMeanOnConst {g} true φ - F.condMeanOnConst {g} false φ`!
  have hpair_pos : F.pair x g = F.condMeanOnConst {g} true φ := by
    rw [show F.pair x g = F.pair g x by
      unfold FiniteGraph.pair FiniteGraph.expect; congr 1; funext σ; ring]
    rw [← fg_condMeanOnConst_singleton F g x]
    exact fg_condMean_eq_expect_inside F U S x g true hdisj hx hgU hcut
  have hpair_neg : -F.pair x g = F.condMeanOnConst {g} false φ := by
    rw [hpair_pos]
    unfold FiniteGraph.condMeanOnConst
    let flip : (V → Bool) → (V → Bool) := fun σ v => !σ v
    have hinv : Function.Involutive flip := fun σ => by funext v; simp [flip]
    have hwt : ∀ σ : V → Bool, weight F.J 0 (flip σ) = weight F.J 0 σ := fun σ => by
      have h := weight_flip F.J (fun _ : V => (0 : ℝ)) σ
      have h0 : (fun _ : V => -(0 : ℝ)) = (0 : V → ℝ) := funext fun _ => by norm_num
      rwa [h0] at h
    have hφ_flip : ∀ σ : V → Bool, φ (flip σ) = -φ σ := fun σ => by
      dsimp [φ]
      have hh : h_ext (flip σ) = fun u => -(h_ext σ u) := by
        funext u; dsimp [h_ext, flip]
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun s _ => by rw [spin_not]; ring
      rw [hh, spinMean_neg]
    have hnum : (∑ σ : V → Bool, if ∀ v ∈ ({g} : Finset V), σ v = false then weight F.J 0 σ * φ σ else 0) =
        -(∑ σ : V → Bool, if ∀ v ∈ ({g} : Finset V), σ v = true then weight F.J 0 σ * φ σ else 0) := by
      rw [← Equiv.sum_comp hinv.toPerm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Function.Involutive.coe_toPerm, Finset.mem_singleton, forall_eq, flip,
        Bool.not_eq_false', hwt σ, hφ_flip σ]
      split_ifs <;> ring
    have hden : (∑ σ : V → Bool, if ∀ v ∈ ({g} : Finset V), σ v = false then weight F.J 0 σ else 0) =
        (∑ σ : V → Bool, if ∀ v ∈ ({g} : Finset V), σ v = true then weight F.J 0 σ else 0) := by
      rw [← Equiv.sum_comp hinv.toPerm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Function.Involutive.coe_toPerm, Finset.mem_singleton, forall_eq, flip,
        Bool.not_eq_false', hwt σ]
    rw [hnum, hden, neg_div]
  -- Step 2: Edwards–Sokal expansion of `F.condMeanOnConst {g} true φ - F.condMeanOnConst {g} false φ`!
  set cK := Real.exp (∑ e : FgEdge V, G.K e)
  have hcK_pos : 0 < cK := Real.exp_pos _
  have hwt_es : ∀ σ : V → Bool, weight F.J 0 σ * cK =
      ∑ ω : FgEdge V → Bool, esWeight G ω *
        (if ∀ e : FgEdge V, ω e = true → σ (G.u e) = σ (G.v e) then 1 else 0) := fun σ => by
    rw [fgEdgeGraph_weight_eq F σ, ← Real.exp_add]
    exact exp_hamOn_add_sumK_eq_es G σ
  -- For each `ω` and `σ` compatible with `ω` with `σ g = true`, flipping `C_g(ω)` gives `σ'` with `σ' g = false`.
  let flipCg (ω : FgEdge V → Bool) (σ : V → Bool) : V → Bool :=
    fun v => if v ∈ esComp G ω g then !σ v else σ v
  have hflipCg_inv : ∀ ω, Function.Involutive (flipCg ω) := fun ω σ => by
    funext v; dsimp [flipCg]; split_ifs <;> simp
  have hflipCg_compat : ∀ ω σ,
      (∀ e : FgEdge V, ω e = true → flipCg ω σ (G.u e) = flipCg ω σ (G.v e)) ↔
      (∀ e : FgEdge V, ω e = true → σ (G.u e) = σ (G.v e)) := by
    intro ω σ
    have hedge : ∀ e : FgEdge V, ω e = true → (G.u e ∈ esComp G ω g ↔ G.v e ∈ esComp G ω g) := by
      intro e he; simp only [mem_esComp_iff]
      exact ⟨fun h => h.tail ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩, fun h => h.tail ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩⟩
    constructor <;> intro h e he
    · have := h e he; dsimp [flipCg] at this
      by_cases hu : G.u e ∈ esComp G ω g
      · have hv := (hedge e he).mp hu; simp only [hu, hv, ↓reduceIte, Bool.not_inj_iff] at this; exact this
      · have hv : G.v e ∉ esComp G ω g := fun hc => hu ((hedge e he).mpr hc)
        simp only [hu, hv, ↓reduceIte] at this; exact this
    · dsimp [flipCg]
      by_cases hu : G.u e ∈ esComp G ω g
      · have hv := (hedge e he).mp hu; simp [hu, hv, h e he]
      · have hv : G.v e ∉ esComp G ω g := fun hc => hu ((hedge e he).mpr hc)
        simp [hu, hv, h e he]
  -- Step 3: For each `ω` and `σ` compat with `ω` with `σ g = true`, DSS bounds `φ σ - φ (flipCg ω σ)`!
  have hdss_pointwise : ∀ (ω : FgEdge V → Bool) (σ : V → Bool),
      σ g = true → (∀ e : FgEdge V, ω e = true → σ (G.u e) = σ (G.v e)) →
      φ σ - φ (flipCg ω σ) ≤
        2 * ∑ w ∈ idx, (if ∃ p ∈ P w, esConn G ω g p then 1 else 0) *
          J.condMeanOnConst (P w) true (fun τ => spin (τ x)) := by
    intro ω σ hσg hcompat
    have hconst := (compat_iff_const_on_comp G ω σ).mp hcompat
    let Δ : Finset V := S.filter fun s => s ∈ esComp G ω g
    let g_same : ↥U → ℝ := fun u => ∑ s ∈ S \ Δ, F.J u.1 s * spin (σ s)
    let h_diff : ↥U → ℝ := fun u => ∑ s ∈ Δ, F.J u.1 s
    have hdiff_nn : ∀ u : ↥U, 0 ≤ h_diff u := fun u =>
      Finset.sum_nonneg fun s _ => F.nonneg u.1 s
    have hσ_on_Δ : ∀ s ∈ Δ, σ s = true := fun s hs => by
      have hmem := (Finset.mem_filter.mp hs).2
      rw [← hconst g s ((mem_esComp_iff G ω g s).mp hmem), hσg]
    have hS_split : S = (S \ Δ) ∪ Δ := (Finset.sdiff_union_of_subset (Finset.filter_subset _ S)).symm
    have h1 : h_ext σ = fun u => g_same u + h_diff u := by
      funext u; dsimp [h_ext, g_same, h_diff]
      conv_lhs => rw [hS_split]
      rw [Finset.sum_union Finset.sdiff_disjoint]
      congr 1
      refine Finset.sum_congr rfl fun s hs => by rw [hσ_on_Δ s hs]; simp [spin]
    have h2 : h_ext (flipCg ω σ) = fun u => g_same u - h_diff u := by
      funext u; dsimp [h_ext, g_same, h_diff]
      conv_lhs => rw [hS_split]
      rw [Finset.sum_union Finset.sdiff_disjoint, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun s hs => ?_
        have hnot : s ∉ esComp G ω g := fun hmem =>
          (Finset.mem_sdiff.mp hs).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hs).1, hmem⟩)
        simp [flipCg, hnot]
      · refine Finset.sum_congr rfl fun s hs => ?_
        have hmem := (Finset.mem_filter.mp hs).2
        simp [flipCg, hmem, hσ_on_Δ s hs, spin]
    have hdss1 : φ σ - φ (flipCg ω σ) ≤ 2 * spinMean J_U.J h_diff ⟨x, hx⟩ := by
      dsimp [φ]; rw [h1, h2]
      have hd := dingSongSunComparison ↥U J_U.J J_U.symm J_U.diag J_U.nonneg g_same h_diff hdiff_nn ⟨x, hx⟩
      have hneg := spinMean_neg J_U.J h_diff ⟨x, hx⟩
      linarith
    have hpin_U : spinMean J_U.J h_diff ⟨x, hx⟩ ≤
        J.condMeanOnConst Δ true (fun τ => spin (τ x)) := by
      have hΔU : Disjoint U Δ := Finset.disjoint_of_subset_right (Finset.filter_subset _ S) hdisj
      have hJ_U_eq : J_U.J = fun a c : ↥U => J.J a.1 c.1 := funext fun a => funext fun c => (hJ_eq_U a.1 a.2 c.1).symm
      have hh_eq : h_diff = fun u : ↥U => ∑ s ∈ Δ, J.J u.1 s := funext fun u =>
        Finset.sum_congr rfl fun s _ => (hJ_eq_U u.1 u.2 s).symm
      rw [hJ_U_eq, hh_eq]
      exact spinMean_interior_le_condMeanOnConst J U Δ x hx hΔU
    have hsubadd : J.condMeanOnConst Δ true (fun τ => spin (τ x)) ≤
        ∑ w ∈ idx, (if ∃ p ∈ P w, esConn G ω g p then 1 else 0) *
          J.condMeanOnConst (P w) true (fun τ => spin (τ x)) := by
      refine (condMeanOnConst_filter_biUnion_le J idx P (esComp G ω g) x).trans_eq ?_
      refine Finset.sum_congr rfl fun w _ => ?_
      have hiff : (P w ∩ esComp G ω g).Nonempty ↔ ∃ p ∈ P w, esConn G ω g p := by
        simp [Finset.Nonempty, mem_esComp_iff]
      simp [hiff]
    linarith
  -- Step 4: Sum over `(ω, σ)` and apply `es_connectProb_le_wired`!
  set Zpos := ∑ σ : V → Bool, if ∀ v ∈ ({g} : Finset V), σ v = true then weight F.J 0 σ else 0
  have hZpos : 0 < Zpos := by
    refine Finset.sum_pos' (fun σ _ => by split_ifs; exact (weight_pos F.J 0 σ).le; exact le_rfl)
      ⟨fun _ => true, Finset.mem_univ _, by simp [weight_pos]⟩
  have h2pair : 2 * F.pair x g =
      ((∑ σ : V → Bool, if σ g = true then weight F.J 0 σ * cK * φ σ else 0) -
       (∑ σ : V → Bool, if σ g = false then weight F.J 0 σ * cK * φ σ else 0)) / (Zpos * cK) := by
    have hdiff : 2 * F.pair x g =
        F.condMeanOnConst {g} true φ - F.condMeanOnConst {g} false φ := by linarith
    rw [hdiff]
    unfold FiniteGraph.condMeanOnConst
    have hden_eq : (∑ σ : V → Bool, if ∀ v ∈ ({g} : Finset V), σ v = false then weight F.J 0 σ else 0) = Zpos := by
      let flip : (V → Bool) → (V → Bool) := fun σ v => !σ v
      have hinv : Function.Involutive flip := fun σ => by funext v; simp [flip]
      have hwt : ∀ σ : V → Bool, weight F.J 0 (flip σ) = weight F.J 0 σ := fun σ => by
        have h := weight_flip F.J (fun _ : V => (0 : ℝ)) σ
        have h0 : (fun _ : V => -(0 : ℝ)) = (0 : V → ℝ) := funext fun _ => by norm_num
        rwa [h0] at h
      rw [← Equiv.sum_comp hinv.toPerm]
      refine Finset.sum_congr rfl fun σ _ => by
        simp [flip, hwt σ]
    rw [hden_eq, ← sub_div]
    have hmul_num : ∀ b : Bool,
        (∑ σ : V → Bool, if σ g = b then weight F.J 0 σ * cK * φ σ else 0) =
        cK * (∑ σ : V → Bool, if ∀ v ∈ ({g} : Finset V), σ v = b then weight F.J 0 σ * φ σ else 0) := by
      intro b; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => by simp only [Finset.mem_singleton, forall_eq]; split_ifs <;> ring
    rw [hmul_num true, hmul_num false, ← mul_sub, mul_comm Zpos cK, mul_div_mul_left _ _ hcK_pos.ne']
  -- Express `Zpos * cK` and the numerator in terms of `ω`!
  have hZpos_es : 2 * (Zpos * cK) = ∑ ω : FgEdge V → Bool, esWeight G ω * (2 : ℝ) ^ (esNumComp G ω) := by
    have h2Z : 2 * Zpos = ∑ σ : V → Bool, weight F.J 0 σ := by
      have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : V → Bool => σ g = true)
        (fun σ => weight F.J 0 σ)).symm
      rw [hpart, Finset.sum_filter, Finset.sum_filter]
      have h1 : (∑ σ : V → Bool, if σ g = true then weight F.J 0 σ else 0) = Zpos :=
        Finset.sum_congr rfl fun σ _ => by simp
      let flip : (V → Bool) → (V → Bool) := fun σ v => !σ v
      have hinv : Function.Involutive flip := fun σ => by funext v; simp [flip]
      have hwt : ∀ σ : V → Bool, weight F.J 0 (flip σ) = weight F.J 0 σ := fun σ => by
        have h := weight_flip F.J (fun _ : V => (0 : ℝ)) σ
        have h0 : (fun _ : V => -(0 : ℝ)) = (0 : V → ℝ) := funext fun _ => by norm_num
        rwa [h0] at h
      have h2 : (∑ σ : V → Bool, if ¬ σ g = true then weight F.J 0 σ else 0) = Zpos := by
        rw [← Equiv.sum_comp hinv.toPerm]
        refine Finset.sum_congr rfl fun σ _ => by
          simp [flip, hwt σ]
      rw [h1, h2]; ring
    calc 2 * (Zpos * cK) = (2 * Zpos) * cK := by ring
      _ = ∑ σ : V → Bool, weight F.J 0 σ * cK := by rw [h2Z, Finset.sum_mul]
      _ = ∑ σ : V → Bool, ∑ ω : FgEdge V → Bool, esWeight G ω *
            (if ∀ e : FgEdge V, ω e = true → σ (G.u e) = σ (G.v e) then 1 else 0) :=
          Finset.sum_congr rfl fun σ _ => hwt_es σ
      _ = ∑ ω : FgEdge V → Bool, esWeight G ω *
            ∑ σ : V → Bool, if ∀ e : FgEdge V, ω e = true → σ (G.u e) = σ (G.v e) then 1 else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun ω _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ ω : FgEdge V → Bool, esWeight G ω * (2 : ℝ) ^ (esNumComp G ω) :=
          Finset.sum_congr rfl fun ω _ => by rw [sum_compat_eq_pow]
  -- Count `σ` compat with `ω` having `σ g = true`: equals `2^{κ(ω)} / 2`!
  have hcount_true : ∀ ω : FgEdge V → Bool,
      2 * (∑ σ : V → Bool, if σ g = true ∧ (∀ e : FgEdge V, ω e = true → σ (G.u e) = σ (G.v e))
        then (1 : ℝ) else 0) = (2 : ℝ) ^ (esNumComp G ω) := by
    intro ω
    rw [← sum_compat_eq_pow G ω]
    have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : V → Bool => σ g = true)
      (fun σ => if ∀ e : FgEdge V, ω e = true → σ (G.u e) = σ (G.v e) then (1 : ℝ) else 0)).symm
    rw [hpart, Finset.sum_filter, Finset.sum_filter]
    have h1 : (∑ σ : V → Bool, if σ g = true then
        (if ∀ e : FgEdge V, ω e = true → σ (G.u e) = σ (G.v e) then (1 : ℝ) else 0) else 0) =
        ∑ σ : V → Bool, if σ g = true ∧ (∀ e : FgEdge V, ω e = true → σ (G.u e) = σ (G.v e)) then 1 else 0 :=
      Finset.sum_congr rfl fun σ _ => by by_cases h1 : σ g = true <;> simp [h1]
    have h2 : (∑ σ : V → Bool, if ¬ σ g = true then
        (if ∀ e : FgEdge V, ω e = true → σ (G.u e) = σ (G.v e) then (1 : ℝ) else 0) else 0) =
        ∑ σ : V → Bool, if σ g = true ∧ (∀ e : FgEdge V, ω e = true → σ (G.u e) = σ (G.v e)) then 1 else 0 := by
      rw [← Equiv.sum_comp (hflipCg_inv ω).toPerm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hg : g ∈ esComp G ω g := (mem_esComp_iff G ω g g).mpr Relation.ReflTransGen.refl
      simp only [Function.Involutive.coe_toPerm, hflipCg_compat ω σ]
      have hfg : flipCg ω σ g = !σ g := by dsimp [flipCg]; rw [ite_eq_left hg]
      simp only [hfg]
      by_cases h : σ g = true <;> simp [h]
    rw [h1, h2]; ring
  -- Rewrite numerator difference using `hwt_es` and `flipCg ω`!
  have hnum_le :
      (∑ σ : V → Bool, if σ g = true then weight F.J 0 σ * cK * φ σ else 0) -
      (∑ σ : V → Bool, if σ g = false then weight F.J 0 σ * cK * φ σ else 0) ≤
      ∑ w ∈ idx,
        (∑ ω : FgEdge V → Bool, if ∃ p ∈ P w, esConn G ω g p
          then esWeight G ω * (2 : ℝ) ^ (esNumComp G ω) else 0) *
        J.condMeanOnConst (P w) true (fun τ => spin (τ x)) := by
    have hrew : ∀ b : Bool,
        (∑ σ : V → Bool, if σ g = b then weight F.J 0 σ * cK * φ σ else 0) =
        ∑ ω : FgEdge V → Bool, esWeight G ω *
          ∑ σ : V → Bool, if σ g = b ∧ (∀ e : FgEdge V, ω e = true → σ (G.u e) = σ (G.v e))
            then φ σ else 0 := by
      intro b
      calc (∑ σ : V → Bool, if σ g = b then weight F.J 0 σ * cK * φ σ else 0)
          = ∑ σ : V → Bool, ∑ ω : FgEdge V → Bool, esWeight G ω *
              (if σ g = b ∧ (∀ e : FgEdge V, ω e = true → σ (G.u e) = σ (G.v e)) then φ σ else 0) := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            by_cases hσ : σ g = b
            · rw [if_pos hσ, hwt_es σ, Finset.sum_mul]
              refine Finset.sum_congr rfl fun ω _ => by
                split_ifs with h1 h2 <;> simp_all
            · rw [if_neg hσ]
              exact (Finset.sum_eq_zero fun ω _ => by simp [hσ]).symm
        _ = _ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun ω _ => (Finset.mul_sum _ _ _).symm
    rw [hrew true, hrew false, ← Finset.sum_sub_distrib]
    have hdiff_ω : ∀ ω : FgEdge V → Bool,
        esWeight G ω * (∑ σ : V → Bool,
          if σ g = true ∧ (∀ e : FgEdge V, ω e = true → σ (G.u e) = σ (G.v e)) then φ σ else 0) -
        esWeight G ω * (∑ σ : V → Bool,
          if σ g = false ∧ (∀ e : FgEdge V, ω e = true → σ (G.u e) = σ (G.v e)) then φ σ else 0) =
        esWeight G ω * (∑ σ : V → Bool,
          if σ g = true ∧ (∀ e : FgEdge V, ω e = true → σ (G.u e) = σ (G.v e))
          then φ σ - φ (flipCg ω σ) else 0) := by
      intro ω
      rw [← mul_sub]; congr 1
      have hfl : (∑ σ : V → Bool,
          if σ g = false ∧ (∀ e : FgEdge V, ω e = true → σ (G.u e) = σ (G.v e)) then φ σ else 0) =
          ∑ σ : V → Bool,
          if σ g = true ∧ (∀ e : FgEdge V, ω e = true → σ (G.u e) = σ (G.v e))
          then φ (flipCg ω σ) else 0 := by
        rw [← Equiv.sum_comp (hflipCg_inv ω).toPerm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hg : g ∈ esComp G ω g := (mem_esComp_iff G ω g g).mpr Relation.ReflTransGen.refl
        simp only [Function.Involutive.coe_toPerm, hflipCg_compat ω σ]
        have hfg : flipCg ω σ g = !σ g := by dsimp [flipCg]; rw [ite_eq_left hg]
        simp only [hfg, Bool.not_eq_false']
      rw [hfl, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ => by split_ifs <;> ring
    simp_rw [hdiff_ω]
    calc (∑ ω : FgEdge V → Bool, esWeight G ω *
            (∑ σ : V → Bool, if σ g = true ∧ (∀ e : FgEdge V, ω e = true → σ (G.u e) = σ (G.v e))
              then φ σ - φ (flipCg ω σ) else 0))
        ≤ ∑ ω : FgEdge V → Bool, esWeight G ω *
            (∑ σ : V → Bool, if σ g = true ∧ (∀ e : FgEdge V, ω e = true → σ (G.u e) = σ (G.v e))
              then (2 * ∑ w ∈ idx, (if ∃ p ∈ P w, esConn G ω g p then 1 else 0) *
                J.condMeanOnConst (P w) true (fun τ => spin (τ x))) else 0) := by
          refine Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => ?_) (esWeight_nonneg G ω)
          split_ifs with h
          · exact hdss_pointwise ω σ h.1 h.2
          · exact le_rfl
      _ = ∑ ω : FgEdge V → Bool, esWeight G ω * (2 : ℝ) ^ (esNumComp G ω) *
            (∑ w ∈ idx, (if ∃ p ∈ P w, esConn G ω g p then 1 else 0) *
              J.condMeanOnConst (P w) true (fun τ => spin (τ x))) := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          have hpull : (∑ σ : V → Bool,
              if σ g = true ∧ (∀ e : FgEdge V, ω e = true → σ (G.u e) = σ (G.v e))
              then (2 * ∑ w ∈ idx, (if ∃ p ∈ P w, esConn G ω g p then 1 else 0) *
                J.condMeanOnConst (P w) true (fun τ => spin (τ x))) else 0) =
              (2 * ∑ σ : V → Bool,
                if σ g = true ∧ (∀ e : FgEdge V, ω e = true → σ (G.u e) = σ (G.v e)) then 1 else 0) *
              (∑ w ∈ idx, (if ∃ p ∈ P w, esConn G ω g p then 1 else 0) *
                J.condMeanOnConst (P w) true (fun τ => spin (τ x))) := by
            conv_rhs => rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ => by split_ifs <;> ring
          rw [hpull, hcount_true ω]; ring
      _ = ∑ w ∈ idx,
            (∑ ω : FgEdge V → Bool, if ∃ p ∈ P w, esConn G ω g p
              then esWeight G ω * (2 : ℝ) ^ (esNumComp G ω) else 0) *
            J.condMeanOnConst (P w) true (fun τ => spin (τ x)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
  -- Step 5: Identify `F.condMeanOnConst (P w) true (σ_g)` via Edwards–Sokal and apply `es_connectProb_le_wired`!
  have hpin_es : ∀ w : ι,
      F.condMeanOnConst (P w) true (fun σ => spin (σ g)) =
      (∑ ω : FgEdge V → Bool, if ∃ p ∈ P w, esConn G ω g p
        then esWeight G ω * (2 : ℝ) ^ (esNumFreeComp G (P w) ω) else 0) /
      (∑ ω : FgEdge V → Bool, esWeight G ω * (2 : ℝ) ^ (esNumFreeComp G (P w) ω)) := by
    intro w
    unfold FiniteGraph.condMeanOnConst
    have hnum_w : cK * (∑ σ : V → Bool, if ∀ v ∈ P w, σ v = true then weight F.J 0 σ * spin (σ g) else 0) =
        ∑ ω : FgEdge V → Bool, if ∃ p ∈ P w, esConn G ω g p
          then esWeight G ω * (2 : ℝ) ^ (esNumFreeComp G (P w) ω) else 0 := by
      rw [Finset.mul_sum]
      calc ∑ σ : V → Bool, cK * (if ∀ v ∈ P w, σ v = true then weight F.J 0 σ * spin (σ g) else 0)
          = ∑ σ : V → Bool, ∑ ω : FgEdge V → Bool, esWeight G ω *
              (if (∀ v ∈ P w, σ v = true) ∧ (∀ e : FgEdge V, ω e = true → σ (G.u e) = σ (G.v e))
               then spin (σ g) else 0) := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            by_cases hP : ∀ v ∈ P w, σ v = true
            · rw [if_pos hP, show cK * (weight F.J 0 σ * spin (σ g)) = (weight F.J 0 σ * cK) * spin (σ g) by ring,
                  hwt_es σ, Finset.sum_mul]
              refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp_all
            · rw [if_neg hP, mul_zero]
              exact (Finset.sum_eq_zero fun ω _ => by simp [hP]).symm
        _ = ∑ ω : FgEdge V → Bool, esWeight G ω *
              ∑ σ : V → Bool, if (∀ v ∈ P w, σ v = true) ∧
                (∀ e : FgEdge V, ω e = true → σ (G.u e) = σ (G.v e)) then spin (σ g) else 0 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun ω _ => (Finset.mul_sum _ _ _).symm
        _ = _ := Finset.sum_congr rfl fun ω _ => by
            rw [sum_compat_pin_spin_eq G (P w) g ω]; split_ifs <;> ring
    have hden_w : cK * (∑ σ : V → Bool, if ∀ v ∈ P w, σ v = true then weight F.J 0 σ else 0) =
        ∑ ω : FgEdge V → Bool, esWeight G ω * (2 : ℝ) ^ (esNumFreeComp G (P w) ω) := by
      rw [Finset.mul_sum]
      calc ∑ σ : V → Bool, cK * (if ∀ v ∈ P w, σ v = true then weight F.J 0 σ else 0)
          = ∑ σ : V → Bool, ∑ ω : FgEdge V → Bool, esWeight G ω *
              (if (∀ v ∈ P w, σ v = true) ∧ (∀ e : FgEdge V, ω e = true → σ (G.u e) = σ (G.v e))
               then 1 else 0) := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            by_cases hP : ∀ v ∈ P w, σ v = true
            · rw [if_pos hP, mul_comm, hwt_es σ]
              refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp_all
            · rw [if_neg hP, mul_zero]
              exact (Finset.sum_eq_zero fun ω _ => by simp [hP]).symm
        _ = ∑ ω : FgEdge V → Bool, esWeight G ω *
              ∑ σ : V → Bool, if (∀ v ∈ P w, σ v = true) ∧
                (∀ e : FgEdge V, ω e = true → σ (G.u e) = σ (G.v e)) then 1 else 0 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun ω _ => (Finset.mul_sum _ _ _).symm
        _ = _ := Finset.sum_congr rfl fun ω _ => by rw [sum_compat_pin_eq_pow G (P w) ω]
    rw [← hnum_w, ← hden_w, mul_div_mul_left _ _ hcK_pos.ne']
  -- Nonnegativity of `J.condMeanOnConst (P w) true (σ_x)` (Griffiths I!).
  have hJx_nn : ∀ w : ι, 0 ≤ J.condMeanOnConst (P w) true (fun τ => spin (τ x)) := fun w => by
    have h0 : J.condMeanOnConst ∅ true (fun τ => spin (τ x)) = 0 := by
      unfold FiniteGraph.condMeanOnConst
      simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ↓reduceIte]
      exact spinMean_zero_field J.J x
    rw [← h0]
    exact fg_condMeanOnConst_mono (fun _ _ => le_rfl) (Finset.empty_subset _) x
  -- Combine `h2pair`, `hnum_le`, `hZpos_es`, `es_connectProb_le_wired`, and `hpin_es`!
  have hden_pos : 0 < Zpos * cK := mul_pos hZpos hcK_pos
  have h2le : 2 * F.pair x g ≤
      2 * ∑ w ∈ idx,
        F.condMeanOnConst (P w) true (fun σ => spin (σ g)) *
        J.condMeanOnConst (P w) true (fun τ => spin (τ x)) := by
    rw [h2pair]
    refine (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans ?_
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    have hrat : (∑ ω : FgEdge V → Bool, if ∃ p ∈ P w, esConn G ω g p
          then esWeight G ω * (2 : ℝ) ^ (esNumComp G ω) else 0) / (Zpos * cK) =
        2 * ((∑ ω : FgEdge V → Bool, if ∃ p ∈ P w, esConn G ω g p
          then esWeight G ω * (2 : ℝ) ^ (esNumComp G ω) else 0) /
          (∑ ω : FgEdge V → Bool, esWeight G ω * (2 : ℝ) ^ (esNumComp G ω))) := by
      rw [← hZpos_es]; field_simp [hden_pos.ne']
    rw [mul_div_right_comm, hrat, mul_assoc, hpin_es w]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (es_connectProb_le_wired G (P w) g) (hJx_nn w))
      (by norm_num)
  linarith

/-! ### 4. Far-Cluster Uniform Bound on `bandLoss` -/

/-- **Uniform pair-difference bound when `F` and `J` agree inside `Q_{10 s}(w)`:**
if `J.IsSubgraph F`, `F` is homogeneous at `β` inside `Q_{10 s}(w)` (`10 s ≤ cstar * N`), and
`J` agrees with `F` on all edges inside `Q_{10 s}(w)` (e.g. `J = F.deleteVertices C` with
`C ∩ Q_{10 s}(w) = ∅`), then for every `a, b ∈ bandSet w s`,
`F.pair va vb - J.pair va vb ≤ C_loc^2 * criticalA (4 * s)` (hence `≤ C' * criticalA s`). -/
theorem pair_sub_le_of_eq_on_cube {V : Type} [Fintype V] [DecidableEq V]
    (F J : FiniteGraph V) (ι : Site → Option V) (β : ℝ) (w : Site) (s : ℕ)
    (hs : 1 ≤ s) (hJF : J.IsSubgraph F) (hAs_nn : 0 ≤ criticalA s)
    (hHom : IsHomogeneousInCube F ι β w (10 * s))
    (hJeq : ∀ x ∈ closedCube w (10 * s), ∀ y ∈ closedCube w (10 * s),
      ∀ vx vy : V, ι x = some vx → ι y = some vy → J.J vx vy = F.J vx vy)
    {C_loc : ℝ} (hCloc_nn : 0 ≤ C_loc)
    (hmag : ∀ x ∈ bandSet w s,
      boxMean β (closedCube x s)
        (boundaryField β (closedCube x s) fun _ => 1) x ≤ C_loc * √(criticalA s))
    {a b : Site} {va vb : V} (ha : a ∈ bandSet w s) (hb : b ∈ bandSet w s)
    (hιa : ι a = some va) (hιb : ι b = some vb) :
    F.pair va vb - J.pair va vb ≤ C_loc ^ 2 * criticalA s := by
  let Q := closedCube w (10 * s)
  let I : Finset V := embeddedFinset ι Q
  let L : Finset V := Finset.univ \ I
  have hQ_sub : bandSet w s ⊆ Q := by
    intro x hx
    have h6 : x ∈ closedCube w (6 * s) := (Finset.mem_sdiff.mp hx).1
    exact AppA1Local261GProof.closedCube_mono w (by omega) h6
  have hvaI : va ∈ I := (mem_embeddedFinset ι Q va).mpr ⟨a, hQ_sub ha, hιa⟩
  have hvbI : vb ∈ I := (mem_embeddedFinset ι Q vb).mpr ⟨b, hQ_sub hb, hιb⟩
  -- Build the induced subgraph `J_I` on `↥I` and the `+`-boundary collapsed graph `F_col` on `↥I ⊕ Unit`!
  let J_I : FiniteGraph ↥I :=
    { J := fun u v => F.J u.1 v.1
      symm := fun u v => F.symm u.1 v.1
      diag := fun u => F.diag u.1
      nonneg := fun u v => F.nonneg u.1 v.1 }
  let h_plus : ↥I → ℝ := fun u => ∑ v ∈ L, F.J u.1 v
  let F_col : FiniteGraph (↥I ⊕ Unit) :=
    { J := fun p q => match p, q with
        | Sum.inl u, Sum.inl v => F.J u.1 v.1
        | Sum.inl u, Sum.inr _ => h_plus u
        | Sum.inr _, Sum.inl v => h_plus v
        | Sum.inr _, Sum.inr _ => 0
      symm := fun p q => by cases p <;> cases q <;> simp [F.symm]
      diag := fun p => by cases p <;> simp [F.diag]
      nonneg := fun p q => by
        cases p <;> cases q <;> simp only [le_refl]
        · exact F.nonneg _ _
        · exact Finset.sum_nonneg fun v _ => F.nonneg _ _
        · exact Finset.sum_nonneg fun v _ => F.nonneg _ _ }
  -- (1) Lower bound `J_I.pair ⟨va, hvaI⟩ ⟨vb, hvbI⟩ ≤ J.pair va vb` (since `J` agrees with `F` on `I`)!
  have hJ_low : J_I.pair ⟨va, hvaI⟩ ⟨vb, hvbI⟩ ≤ J.pair va vb := by
    let J_I' : FiniteGraph ↥I :=
      { J := fun u v => J.J u.1 v.1
        symm := fun u v => J.symm u.1 v.1
        diag := fun u => J.diag u.1
        nonneg := fun u v => J.nonneg u.1 v.1 }
    have hJI_eq : J_I = J_I' := by
      have hJfun : (fun u v : ↥I => F.J u.1 v.1) = (fun u v : ↥I => J.J u.1 v.1) := by
        funext u v
        obtain ⟨xu, hxu, hιu⟩ := (mem_embeddedFinset ι Q u.1).mp u.2
        obtain ⟨xv, hxv, hιv⟩ := (mem_embeddedFinset ι Q v.1).mp v.2
        exact (hJeq xu hxu xv hxv u.1 v.1 hιu hιv).symm
      dsimp only [J_I, J_I']
      simp only [FiniteGraph.mk.injEq]
      exact hJfun
    rw [hJI_eq]
    exact fg_sub_pair_le J I ⟨va, hvaI⟩ ⟨vb, hvbI⟩
  -- (2) Upper bound `F.pair va vb ≤ F_col.pair (inl ⟨va, hvaI⟩) (inl ⟨vb, hvbI⟩)`!
  have hF_up : F.pair va vb ≤ F_col.pair (Sum.inl ⟨va, hvaI⟩) (Sum.inl ⟨vb, hvbI⟩) :=
    fg_pair_le_collapsed_of_cut F I L disjoint_sdiff_self_right
      (fun u _ v hvI hvL => absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvI⟩) hvL)
      F_col (fun _ _ => rfl) (fun _ => rfl) ⟨va, hvaI⟩ ⟨vb, hvbI⟩
  -- (3) DSS covariance comparison on `J_I` with field `h_plus`!
  have hcol_le : F_col.pair (Sum.inl ⟨va, hvaI⟩) (Sum.inl ⟨vb, hvbI⟩) ≤
      J_I.pair ⟨va, hvaI⟩ ⟨vb, hvbI⟩ +
        spinMean J_I.J h_plus ⟨va, hvaI⟩ * spinMean J_I.J h_plus ⟨vb, hvbI⟩ := by
    have h1 := fg_sum_pair_le_in_add_ghost F_col ⟨va, hvaI⟩ ⟨vb, hvbI⟩
    have h2 := fg_sum_pair_ghost_eq_spinMean F_col ⟨va, hvaI⟩
    have h3 := fg_sum_pair_ghost_eq_spinMean F_col ⟨vb, hvbI⟩
    dsimp [F_col] at h1 h2 h3
    rw [h2, h3] at h1
    exact h1
  -- (4) Bound `spinMean J_I.J h_plus ⟨va, hvaI⟩ ≤ boxMean β (closedCube a (4 * s)) (boundaryField ... 1) a`!
  -- Notice `closedCube a (4 * s) ⊆ Q = closedCube w (10 * s)`, and `F_col` has `σ_g = +1` on `L = Iᶜ`,
  -- which equals `F.condMeanOnConst L true (σ_{va}) ≤ boxMean β (closedCube a (4 * s)) ...` by
  -- `IsHomogeneousInCube` + Griffiths II monotonicity (pinning `Q \ closedCube a (4 * s)` to `+1`)!
  have hmean_le : ∀ (c : Site) (vc : V) (hc : c ∈ bandSet w s) (hιc : ι c = some vc) (hvcI : vc ∈ I),
      0 ≤ spinMean J_I.J h_plus ⟨vc, hvcI⟩ ∧
      spinMean J_I.J h_plus ⟨vc, hvcI⟩ ≤ C_loc * √(criticalA s) := by
    intro c vc hc hιc hvcI
    have hnn : 0 ≤ spinMean J_I.J h_plus ⟨vc, hvcI⟩ := by
      have hsp : (fun σ : ↥I → Bool => spin (σ ⟨vc, hvcI⟩)) = spinProd (Pi.single ⟨vc, hvcI⟩ 1) := by
        funext σ; simp [spinProd_single]
      unfold spinMean; rw [hsp]
      exact gibbsMean_spinProd_nonneg J_I.J J_I.nonneg h_plus
        (fun u => Finset.sum_nonneg fun v _ => F.nonneg u.1 v) _
    refine ⟨hnn, ?_⟩
    -- Identify `spinMean J_I.J h_plus ⟨vc, hvcI⟩ = F.condMeanOnConst L true (σ_{vc})`!
    have heq_cm : spinMean J_I.J h_plus ⟨vc, hvcI⟩ = F.condMeanOnConst L true (fun σ => spin (σ vc)) := by
      let eqv : (V → Bool) ≃ ((↥I → Bool) × ({v : V // v ∉ I} → Bool)) :=
        { toFun := fun σ => (fun u => σ u.1, fun w => σ w.1)
          invFun := fun p v => if hv : v ∈ I then p.1 ⟨v, hv⟩ else p.2 ⟨v, hv⟩
          left_inv := fun σ => funext fun v => by dsimp only; split_ifs <;> rfl
          right_inv := fun p => Prod.ext (funext fun u => by dsimp only; exact dif_pos u.2)
            (funext fun w => by dsimp only; exact dif_neg w.2) }
      let C_L : ℝ := Real.exp ((1 / 2 : ℝ) * ∑ v₁ ∈ L, ∑ v₂ ∈ L, F.J v₁ v₂)
      have hCL_pos : 0 < C_L := Real.exp_pos _
      have hwtL : ∀ (τ : ↥I → Bool) (ξ : {v : V // v ∉ I} → Bool),
          (∀ v ∈ L, eqv.symm (τ, ξ) v = true) →
          weight F.J 0 (eqv.symm (τ, ξ)) = C_L * weight J_I.J h_plus τ := by
        intro τ ξ hξL
        unfold weight C_L interaction
        rw [← Real.exp_add]; congr 1
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
        let σ := eqv.symm (τ, ξ)
        have hsplit : ∀ f : V → ℝ, (∑ v : V, f v) = (∑ u : ↥I, f u.1) + ∑ v ∈ L, f v := by
          intro f
          have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : V => v ∈ I) f).symm
          rw [h1]; congr 1
          · rw [Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_coe_sort I]
          · congr 1; ext v; simp [L]
        have hdouble : (∑ u : V, ∑ v : V, F.J u v * (spin (σ u) * spin (σ v))) =
            (∑ u₁ : ↥I, ∑ u₂ : ↥I, F.J u₁.1 u₂.1 * (spin (σ u₁.1) * spin (σ u₂.1))) +
            (∑ u : ↥I, ∑ v ∈ L, F.J u.1 v * (spin (σ u.1) * spin (σ v))) +
            (∑ v ∈ L, ∑ u : ↥I, F.J v u.1 * (spin (σ v) * spin (σ u.1))) +
            (∑ v₁ ∈ L, ∑ v₂ ∈ L, F.J v₁ v₂ * (spin (σ v₁) * spin (σ v₂))) := by
          rw [hsplit]; simp_rw [hsplit, Finset.sum_add_distrib]; ring
        have h1 : (∑ v ∈ L, ∑ u : ↥I, F.J v u.1 * (spin (σ v) * spin (σ u.1))) =
            ∑ u : ↥I, ∑ v ∈ L, F.J u.1 v * (spin (σ u.1) * spin (σ v)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [F.symm]; ring
        have h2 : (∑ u : ↥I, ∑ v ∈ L, F.J u.1 v * (spin (σ u.1) * spin (σ v))) =
            ∑ u : ↥I, h_plus u * spin (τ u) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          dsimp [h_plus]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v hv => by
            have hσu : σ u.1 = τ u := dif_pos u.2
            have hσv : σ v = true := hξL v hv
            rw [hσu, hσv]; simp [spin]
        have h3 : (∑ v₁ ∈ L, ∑ v₂ ∈ L, F.J v₁ v₂ * (spin (σ v₁) * spin (σ v₂))) =
            ∑ v₁ ∈ L, ∑ v₂ ∈ L, F.J v₁ v₂ :=
          Finset.sum_congr rfl fun v₁ hv₁ => Finset.sum_congr rfl fun v₂ hv₂ => by
            have hσ1 : σ v₁ = true := hξL v₁ hv₁
            have hσ2 : σ v₂ = true := hξL v₂ hv₂
            rw [hσ1, hσ2]; simp [spin]
        have h4 : (∑ u₁ : ↥I, ∑ u₂ : ↥I, F.J u₁.1 u₂.1 * (spin (σ u₁.1) * spin (σ u₂.1))) =
            ∑ u₁ : ↥I, ∑ u₂ : ↥I, J_I.J u₁ u₂ * (spin (τ u₁) * spin (τ u₂)) :=
          Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => by
            have ha1 : σ u₁.1 = τ u₁ := dif_pos u₁.2
            have ha2 : σ u₂.1 = τ u₂ := dif_pos u₂.2
            rw [ha1, ha2]
        rw [hdouble, h1, h2, h3, h4]; ring
      unfold FiniteGraph.condMeanOnConst spinMean gibbsMean partitionFn
      rw [← Equiv.sum_comp eqv.symm, ← Equiv.sum_comp eqv.symm,
          Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
      conv_rhs => arg 2; rw [Finset.sum_comm]
      have huniq : ∀ (τ : ↥I → Bool) (ξ : {v : V // v ∉ I} → Bool),
          (∀ v ∈ L, eqv.symm (τ, ξ) v = true) ↔ ξ = (fun _ => true) := fun τ ξ => by
        constructor
        · intro h; funext v
          have hvL : v.1 ∈ L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, v.2⟩
          simpa [eqv, v.2] using h v.1 hvL
        · intro h v hv
          have hvI : v ∉ I := (Finset.mem_sdiff.mp hv).2
          simp [eqv, hvI, h]
      have hnum : (∑ ξ : {v : V // v ∉ I} → Bool, ∑ τ : ↥I → Bool,
          if ∀ v ∈ L, eqv.symm (τ, ξ) v = true
          then weight F.J 0 (eqv.symm (τ, ξ)) * spin (eqv.symm (τ, ξ) vc) else 0) =
          C_L * (∑ τ : ↥I → Bool, weight J_I.J h_plus τ * spin (τ ⟨vc, hvcI⟩)) := by
        rw [Finset.sum_eq_single (fun _ => true)]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => ?_
          have ht := (huniq τ (fun _ => true)).mpr rfl
          rw [if_pos ht, hwtL τ _ ht]; simp [eqv, hvcI, mul_assoc]
        · intro ξ _ hne
          exact Finset.sum_eq_zero fun τ _ => by rw [if_neg (fun h => hne ((huniq τ ξ).mp h))]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hden : (∑ ξ : {v : V // v ∉ I} → Bool, ∑ τ : ↥I → Bool,
          if ∀ v ∈ L, eqv.symm (τ, ξ) v = true
          then weight F.J 0 (eqv.symm (τ, ξ)) else 0) =
          C_L * (∑ τ : ↥I → Bool, weight J_I.J h_plus τ) := by
        rw [Finset.sum_eq_single (fun _ => true)]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => ?_
          have ht := (huniq τ (fun _ => true)).mpr rfl
          rw [if_pos ht, hwtL τ _ ht]
        · intro ξ _ hne
          exact Finset.sum_eq_zero fun τ _ => by rw [if_neg (fun h => hne ((huniq τ ξ).mp h))]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hnum, hden, mul_div_mul_left _ _ hCL_pos.ne']
    rw [heq_cm]
    have hsub_c : closedCube c s ⊆ closedCube w (10 * s - 1) := by
      intro x hx
      have hcw : supDist c w ≤ 6 * s := (mem_closedCube_iff_supDist w c (6 * s)).mp (Finset.mem_sdiff.mp hc).1
      have hxc : supDist x c ≤ s := (mem_closedCube_iff_supDist c x s).mp hx
      refine (mem_closedCube_iff_supDist w x (10 * s - 1)).mpr ?_
      have htri : supDist x w ≤ supDist x c + supDist c w := by
        unfold supDist supNorm
        refine Finset.sup_le fun i _ => ?_
        have h1 : ((x - c) i).natAbs ≤ Finset.univ.sup fun j : Fin 3 => ((x - c) j).natAbs :=
          Finset.le_sup (f := fun j : Fin 3 => ((x - c) j).natAbs) (Finset.mem_univ i)
        have h2 : ((c - w) i).natAbs ≤ Finset.univ.sup fun j : Fin 3 => ((c - w) j).natAbs :=
          Finset.le_sup (f := fun j : Fin 3 => ((c - w) j).natAbs) (Finset.mem_univ i)
        have hadd : (x - w) i = (x - c) i + (c - w) i := by simp [Pi.sub_apply]
        rw [hadd]; exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add h1 h2)
      omega
    have hc_mem : c ∈ closedCube c s := (mem_closedCube_iff_supDist c c s).mpr (by simp [supDist, supNorm])
    have hL_disj : ∀ y ∈ closedCube c s, ∀ vy : V, ι y = some vy → vy ∉ L := by
      intro y hy vy hιy hvyL
      have hyQ : y ∈ Q := AppA1Local261GProof.closedCube_mono w (Nat.sub_le (10 * s) 1) (hsub_c hy)
      have hvyI : vy ∈ I := (mem_embeddedFinset ι Q vy).mpr ⟨y, hyQ, hιy⟩
      exact (Finset.mem_sdiff.mp hvyL).2 hvyI
    exact (fg_condMeanOnConst_le_boxMean_plus F F ι β w (10 * s) (by omega) hHom
      (fun _ _ => le_rfl) (closedCube c s) hsub_c c hc_mem vc hιc L hL_disj).trans (hmag c hc)
  have hma := hmean_le a va ha hιa hvaI
  have hmb := hmean_le b vb hb hιb hvbI
  have hprod : spinMean J_I.J h_plus ⟨va, hvaI⟩ * spinMean J_I.J h_plus ⟨vb, hvbI⟩ ≤
      C_loc ^ 2 * criticalA s := by
    have h1 := mul_le_mul hma.2 hmb.2 hmb.1 (mul_nonneg hCloc_nn (Real.sqrt_nonneg _))
    have h2 : (C_loc * √(criticalA s)) * (C_loc * √(criticalA s)) =
        C_loc ^ 2 * (√(criticalA s) * √(criticalA s)) := by ring
    rw [h2, Real.mul_self_sqrt hAs_nn] at h1
    exact h1
  linarith

/-- **Uniform `bandLoss` bound when `J` agrees with `F` inside `Q_{10 s}(w)`:**
`bandLoss F J ι w s ν₀ ≤ 1 + 13 ^ 3 * C_loc ^ 2 / (1 - (2 : ℝ) ^ (-ν₀))`. -/
theorem bandLoss_le_const_of_eq_on_cube {V : Type} [Fintype V] [DecidableEq V]
    (F J : FiniteGraph V) (ι : Site → Option V) (β ν₀ : ℝ) (w : Site) (s : ℕ)
    (hs : 1 ≤ s) (hν₀ : 0 < ν₀) (hAs : 0 < criticalA s) (hJF : J.IsSubgraph F)
    (hHom : IsHomogeneousInCube F ι β w (10 * s))
    (hJeq : ∀ x ∈ closedCube w (10 * s), ∀ y ∈ closedCube w (10 * s),
      ∀ vx vy : V, ι x = some vx → ι y = some vy → J.J vx vy = F.J vx vy)
    {C_loc : ℝ} (hCloc_nn : 0 ≤ C_loc)
    (hmag : ∀ x ∈ bandSet w s,
      boxMean β (closedCube x s)
        (boundaryField β (closedCube x s) fun _ => 1) x ≤ C_loc * √(criticalA s)) :
    bandLoss F J ι w s ν₀ ≤ 1 + (13 : ℝ) ^ 3 * C_loc ^ 2 / (1 - (2 : ℝ) ^ (-ν₀)) := by
  unfold bandLoss
  refine add_le_add le_rfl ?_
  have hterm_le : ∀ j ∈ Finset.range (Nat.log 2 s + 1),
      let u : ℕ := 2 ^ j
      ((u : ℝ) / (s : ℝ)) ^ (3 + ν₀) *
        (∑ x ∈ bandGridCorners w s u,
          let B := bandCell x u
          let α : V → ℝ := fun v =>
            ∑ y ∈ B, if ι y = some v then uniformWeight B y else 0
          (F.pairMeasure α α - J.pairMeasure α α) / criticalA s) ≤
      (13 : ℝ) ^ 3 * C_loc ^ 2 * ((2 : ℝ) ^ (-ν₀)) ^ (Nat.log 2 s - j) := by
    intro j hj
    dsimp only
    set u : ℕ := 2 ^ j
    have hu_pos : 0 < u := Nat.two_pow_pos j
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hu_rpos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu_pos
    -- (a) Each cell term is `≤ C_loc ^ 2`!
    have hcell : ∀ x ∈ bandGridCorners w s u,
        let B := bandCell x u
        let α : V → ℝ := fun v => ∑ y ∈ B, if ι y = some v then uniformWeight B y else 0
        (F.pairMeasure α α - J.pairMeasure α α) / criticalA s ≤ C_loc ^ 2 := by
      intro x hx
      dsimp only
      set B := bandCell x u
      have hB_sub : B ⊆ bandSet w s := (Finset.mem_filter.mp hx).2.2
      let α : V → ℝ := fun v => ∑ y ∈ B, if ι y = some v then uniformWeight B y else 0
      have hdiff_eq : F.pairMeasure α α - J.pairMeasure α α =
          ∑ a ∈ B, ∑ b ∈ B, uniformWeight B a * uniformWeight B b *
            (match ι a, ι b with
              | some va, some vb => F.pair va vb - J.pair va vb
              | _, _ => 0) := by
        unfold FiniteGraph.pairMeasure
        rw [← Finset.sum_sub_distrib]
        have hinner : ∀ va : V,
            (∑ vb : V, α va * α vb * F.pair va vb) - (∑ vb : V, α va * α vb * J.pair va vb) =
            ∑ vb : V, α va * α vb * (F.pair va vb - J.pair va vb) := fun va => by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun vb _ => by ring
        simp_rw [hinner]
        have hexp : ∀ va vb : V, α va * α vb * (F.pair va vb - J.pair va vb) =
            ∑ a ∈ B, ∑ b ∈ B, (if ι a = some va then uniformWeight B a else 0) *
              (if ι b = some vb then uniformWeight B b else 0) * (F.pair va vb - J.pair va vb) := by
          intro va vb; dsimp [α]
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        simp_rw [hexp]
        have hstep1 : (∑ va : V, ∑ vb : V, ∑ a ∈ B, ∑ b ∈ B,
            (if ι a = some va then uniformWeight B a else 0) *
              (if ι b = some vb then uniformWeight B b else 0) * (F.pair va vb - J.pair va vb)) =
            ∑ a ∈ B, ∑ b ∈ B, ∑ va : V, ∑ vb : V,
              (if ι a = some va then uniformWeight B a else 0) *
                (if ι b = some vb then uniformWeight B b else 0) * (F.pair va vb - J.pair va vb) := by
          rw [Finset.sum_comm]
          have h1 : ∀ vb : V,
              (∑ va : V, ∑ a ∈ B, ∑ b ∈ B,
                (if ι a = some va then uniformWeight B a else 0) *
                  (if ι b = some vb then uniformWeight B b else 0) * (F.pair va vb - J.pair va vb)) =
              ∑ a ∈ B, ∑ b ∈ B, ∑ va : V,
                (if ι a = some va then uniformWeight B a else 0) *
                  (if ι b = some vb then uniformWeight B b else 0) * (F.pair va vb - J.pair va vb) := fun vb => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
        rw [hstep1]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        cases ha : ι a with
        | none => simp
        | some va₀ =>
          rw [Finset.sum_eq_single va₀ (fun va _ hne => by simp [hne.symm]) (fun h => absurd (Finset.mem_univ _) h)]
          cases hb : ι b with
          | none => simp
          | some vb₀ =>
            rw [Finset.sum_eq_single vb₀ (fun vb _ hne => by simp [hne.symm]) (fun h => absurd (Finset.mem_univ _) h)]
            simp
      rw [hdiff_eq, div_le_iff₀ hAs]
      have hB_card_pos : (0 : ℝ) < (B.card : ℝ) := by
        refine Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, ?_⟩)
        dsimp [B, bandCell]; rw [Fintype.mem_piFinset]
        intro i; exact Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      have hsum_w : ∑ a ∈ B, uniformWeight B a = 1 := by
        unfold uniformWeight
        have : ∑ a ∈ B, (if a ∈ B then ((B.card : ℝ)⁻¹) else 0) = ∑ _a ∈ B, (B.card : ℝ)⁻¹ :=
          Finset.sum_congr rfl fun a ha => if_pos ha
        rw [this, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hB_card_pos.ne']
      calc ∑ a ∈ B, ∑ b ∈ B, uniformWeight B a * uniformWeight B b *
              (match ι a, ι b with | some va, some vb => F.pair va vb - J.pair va vb | _, _ => 0)
          ≤ ∑ a ∈ B, ∑ b ∈ B, uniformWeight B a * uniformWeight B b * (C_loc ^ 2 * criticalA s) := by
            refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
            have hwa : 0 ≤ uniformWeight B a := by unfold uniformWeight; split_ifs <;> positivity
            have hwb : 0 ≤ uniformWeight B b := by unfold uniformWeight; split_ifs <;> positivity
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hwa hwb)
            cases hιa : ι a with
            | none => positivity
            | some va =>
              cases hιb : ι b with
              | none => positivity
              | some vb =>
                exact pair_sub_le_of_eq_on_cube F J ι β w s hs hJF hAs.le hHom hJeq
                  hCloc_nn hmag (hB_sub ha) (hB_sub hb) hιa hιb
        _ = (∑ a ∈ B, uniformWeight B a) * (∑ b ∈ B, uniformWeight B b) * (C_loc ^ 2 * criticalA s) := by
            rw [Finset.sum_mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul]
        _ = C_loc ^ 2 * criticalA s := by rw [hsum_w, one_mul, one_mul]
    -- (b) Card bound on `bandGridCorners w s u`: cells are pairwise disjoint subsets of `Q_{6 s}(w)` of size `u^3`!
    have hcard_le : ((bandGridCorners w s u).card : ℝ) ≤ (13 : ℝ) ^ 3 * ((s : ℝ) / (u : ℝ)) ^ 3 := by
      have hdisj_cells : (bandGridCorners w s u : Set Site).PairwiseDisjoint (fun x => bandCell x u) := by
        intro x hx y hy hxy
        change Disjoint (bandCell x u) (bandCell y u)
        rw [Finset.disjoint_left]
        intro z hzx hzy
        apply hxy; funext i
        have hzx' := Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp hzx) i)
        have hzy' := Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp hzy) i)
        obtain ⟨kx, hkx⟩ := (Finset.mem_filter.mp hx).2.1 i
        obtain ⟨ky, hky⟩ := (Finset.mem_filter.mp hy).2.1 i
        have hsub : x i - y i = (u : ℤ) * (kx - ky) := by linarith
        have hbd1 : -(u : ℤ) < x i - y i := by omega
        have hbd2 : x i - y i < (u : ℤ) := by omega
        have hk0 : kx - ky = 0 := by nlinarith
        have h0 : x i - y i = 0 := by rw [hsub, hk0, mul_zero]
        omega
      have hsub_union : (bandGridCorners w s u).biUnion (fun x => bandCell x u) ⊆ closedCube w (6 * s) := by
        intro z hz
        obtain ⟨x, hx, hzx⟩ := Finset.mem_biUnion.mp hz
        exact (Finset.mem_sdiff.mp ((Finset.mem_filter.mp hx).2.2 hzx)).1
      have hcard_cell : ∀ x : Site, (bandCell x u).card = u ^ 3 := fun x => by
        unfold bandCell
        rw [Fintype.card_piFinset]
        have h1 : ∀ i : Fin 3, (Finset.Ico (x i) (x i + (u : ℤ))).card = u := fun i => by
          rw [Int.card_Ico]; omega
        simp [h1]
      have hcard_nat : (bandGridCorners w s u).card * u ^ 3 ≤ (13 * s) ^ 3 := by
        calc (bandGridCorners w s u).card * u ^ 3
            = ∑ x ∈ bandGridCorners w s u, (bandCell x u).card := by
              simp [hcard_cell]
          _ = ((bandGridCorners w s u).biUnion (fun x => bandCell x u)).card :=
              (Finset.card_biUnion hdisj_cells).symm
          _ ≤ (closedCube w (6 * s)).card := Finset.card_le_card hsub_union
          _ = (2 * (6 * s) + 1) ^ 3 := card_closedCube_eq w (6 * s)
          _ ≤ (13 * s) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have hcard_r : ((bandGridCorners w s u).card : ℝ) * (u : ℝ) ^ 3 ≤ (13 : ℝ) ^ 3 * (s : ℝ) ^ 3 := by
        exact_mod_cast (by simpa [mul_pow] using hcard_nat :
          (bandGridCorners w s u).card * u ^ 3 ≤ 13 ^ 3 * s ^ 3)
      rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hu_rpos 3)]
      exact hcard_r
    -- (c) Combine `(a)` and `(b)` and bound `(u / s)^ν₀ ≤ (2^{-ν₀})^(log₂ s - j)`!
    have hlog_ge : (2 : ℝ) ^ (Nat.log 2 s) ≤ (s : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : s ≠ 0)
    have hj_le : j ≤ Nat.log 2 s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hus_le : (u : ℝ) / (s : ℝ) ≤ (2 : ℝ) ^ (-(Nat.log 2 s - j : ℤ)) := by
      rw [div_le_iff₀ hs_pos]
      have hpow : (2 : ℝ) ^ (-(Nat.log 2 s - j : ℤ)) * (2 : ℝ) ^ (Nat.log 2 s) = (u : ℝ) := by
        dsimp [u]; rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ) (Nat.log 2 s),
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        have hexp : -(Nat.log 2 s - j : ℤ) + (Nat.log 2 s : ℤ) = (j : ℤ) := by omega
        rw [hexp, zpow_natCast]
      calc (u : ℝ) = (2 : ℝ) ^ (-(Nat.log 2 s - j : ℤ)) * (2 : ℝ) ^ (Nat.log 2 s) := hpow.symm
        _ ≤ (2 : ℝ) ^ (-(Nat.log 2 s - j : ℤ)) * (s : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_ge (by positivity)
    have hpow_rpow : ((u : ℝ) / (s : ℝ)) ^ (3 + ν₀) * ((s : ℝ) / (u : ℝ)) ^ 3 =
        ((u : ℝ) / (s : ℝ)) ^ ν₀ := by
      rw [Real.rpow_add (div_pos hu_rpos hs_pos), show ((u : ℝ) / (s : ℝ)) ^ (3 : ℝ) = ((u : ℝ) / (s : ℝ)) ^ (3 : ℕ) by
        exact Real.rpow_natCast _ 3, div_pow, div_pow]
      field_simp [hu_rpos.ne', hs_pos.ne']
    have hν_bd : ((u : ℝ) / (s : ℝ)) ^ ν₀ ≤ ((2 : ℝ) ^ (-ν₀)) ^ (Nat.log 2 s - j) := by
      have h1 : (2 : ℝ) ^ (-(Nat.log 2 s - j : ℤ)) = (2 : ℝ) ^ (-((Nat.log 2 s - j : ℕ) : ℝ)) := by
        rw [← Real.rpow_intCast (2 : ℝ) (-(Nat.log 2 s - j : ℤ))]
        congr 1
        rw [Int.cast_neg, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_sub hj_le]
      calc ((u : ℝ) / (s : ℝ)) ^ ν₀
          ≤ ((2 : ℝ) ^ (-(Nat.log 2 s - j : ℤ))) ^ ν₀ :=
            Real.rpow_le_rpow (div_nonneg hu_rpos.le hs_pos.le) hus_le hν₀.le
        _ = ((2 : ℝ) ^ (-((Nat.log 2 s - j : ℕ) : ℝ))) ^ ν₀ := by rw [h1]
        _ = (2 : ℝ) ^ ((-ν₀) * ((Nat.log 2 s - j : ℕ) : ℝ)) := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
        _ = ((2 : ℝ) ^ (-ν₀)) ^ (Nat.log 2 s - j) := by
            rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    calc ((u : ℝ) / (s : ℝ)) ^ (3 + ν₀) *
            ∑ x ∈ bandGridCorners w s u,
              (F.pairMeasure (fun v => ∑ y ∈ bandCell x u, if ι y = some v then uniformWeight (bandCell x u) y else 0)
                (fun v => ∑ y ∈ bandCell x u, if ι y = some v then uniformWeight (bandCell x u) y else 0) -
               J.pairMeasure (fun v => ∑ y ∈ bandCell x u, if ι y = some v then uniformWeight (bandCell x u) y else 0)
                (fun v => ∑ y ∈ bandCell x u, if ι y = some v then uniformWeight (bandCell x u) y else 0)) / criticalA s
        ≤ ((u : ℝ) / (s : ℝ)) ^ (3 + ν₀) * (((bandGridCorners w s u).card : ℝ) * C_loc ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (div_nonneg hu_rpos.le hs_pos.le) _)
          calc _ ≤ ∑ _x ∈ bandGridCorners w s u, C_loc ^ 2 := Finset.sum_le_sum hcell
            _ = ((bandGridCorners w s u).card : ℝ) * C_loc ^ 2 := by simp
      _ ≤ ((u : ℝ) / (s : ℝ)) ^ (3 + ν₀) * (((13 : ℝ) ^ 3 * ((s : ℝ) / (u : ℝ)) ^ 3) * C_loc ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_le (sq_nonneg C_loc))
            (Real.rpow_nonneg (div_nonneg hu_rpos.le hs_pos.le) _)
      _ = (13 : ℝ) ^ 3 * C_loc ^ 2 * (((u : ℝ) / (s : ℝ)) ^ (3 + ν₀) * ((s : ℝ) / (u : ℝ)) ^ 3) := by ring
      _ = (13 : ℝ) ^ 3 * C_loc ^ 2 * ((u : ℝ) / (s : ℝ)) ^ ν₀ := by rw [hpow_rpow]
      _ ≤ (13 : ℝ) ^ 3 * C_loc ^ 2 * ((2 : ℝ) ^ (-ν₀)) ^ (Nat.log 2 s - j) :=
          mul_le_mul_of_nonneg_left hν_bd (by positivity)
  refine (Finset.sum_le_sum hterm_le).trans ?_
  rw [← Finset.mul_sum]
  set q : ℝ := (2 : ℝ) ^ (-ν₀)
  have hq_nn : 0 ≤ q := by positivity
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hν₀)
  have hgeom : ∑ j ∈ Finset.range (Nat.log 2 s + 1), q ^ (Nat.log 2 s - j) ≤ (1 - q)⁻¹ := by
    have hrev : ∑ j ∈ Finset.range (Nat.log 2 s + 1), q ^ (Nat.log 2 s - j) =
        ∑ k ∈ Finset.range (Nat.log 2 s + 1), q ^ k := by
      refine Finset.sum_bij (fun j _ => Nat.log 2 s - j) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_range] at hj₁ hj₂; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        exact ⟨Nat.log 2 s - k, Finset.mem_range.mpr (by omega), by omega⟩
    rw [hrev, geom_sum_eq hq_lt1.ne]
    have h1q : 0 < 1 - q := sub_pos.mpr hq_lt1
    rw [show (q ^ (Nat.log 2 s + 1) - 1) / (q - 1) = (1 - q ^ (Nat.log 2 s + 1)) / (1 - q) by
      field_simp [h1q.ne', (sub_ne_zero.mpr hq_lt1.ne)]; ring, div_eq_mul_inv]
    have hle1 : 1 - q ^ (Nat.log 2 s + 1) ≤ 1 := by linarith [pow_nonneg hq_nn (Nat.log 2 s + 1)]
    exact (mul_le_mul_of_nonneg_right hle1 (inv_nonneg.mpr h1q.le)).trans_eq (one_mul _)
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hgeom (by positivity)

end IsingOrderedGap.AppAB6
