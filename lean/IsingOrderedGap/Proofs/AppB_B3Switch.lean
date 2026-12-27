-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.RandomCurrentMeet
public import IsingOrderedGap.Proofs.AppA_A3DSS

/-!
# Appendix B.3 Generic Switching & Ghost-Comparison Helpers (`AppB_B3Switch`)

Generic finite-graph and `EdgeGraph` inequalities used to discharge `B9`
(`ordered_A3_therm_56_collapsed` in `Proofs/AppB_B3Collapsed.lean`):
1. `gibbsMean_spinProd_le_abs_field`: Griffiths II with signed field dominated in absolute value.
2. `fg_sum_pair_eq_ghost_true`, `fg_sum_pair_ghost_eq_spinMean`, `fg_sum_pair_le_in_add_ghost`,
   `fg_sub_pair_le`, `fg_pair_le_collapsed_of_cut`: exact `+`-ghost conditioning, DSS covariance
   bound, and lower comparison against a collapsed boundary.
3. `edgeGraph_collapsedConnectProb_le_sq_bias`: exact random-current + Griffiths II bound
   `G.collapsedConnectProb U L B ≤ ((Z_pp - Z_pm) / (Z_pp + Z_pm)) ^ 2`.
-/

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppBB3Collapsed

open IsingOrderedGap.AppAFull
open IsingOrderedGap.RandomCurrentMeet

/-! ### 1. Signed-Field Griffiths II & `V ⊕ Unit` Ghost Comparisons -/

/-- **Griffiths II with signed field dominated in absolute value:**
if `|g v| ≤ g' v` for all `v`, then `gibbsMean J g (spinProd e) ≤ gibbsMean J g' (spinProd e)`. -/
theorem gibbsMean_spinProd_le_abs_field {V : Type*} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v)
    (g g' : V → ℝ) (hgg : ∀ v, |g v| ≤ g' v) (e : V → ℕ) :
    gibbsMean J g (spinProd e) ≤ gibbsMean J g' (spinProd e) := by
  have habs : ∀ a b : Bool, |spin a * spin b| ≤ 1 := fun a b => by
    cases a <;> cases b <;> norm_num [spin]
  have hpart : ∀ x y s : ℝ, |x| ≤ y → |s| ≤ 1 → 0 ≤ y + x * s := fun x y s hxy hs => by
    have h1 := abs_le.mp hxy
    have h2 := abs_le.mp hs
    nlinarith [mul_nonneg (sub_nonneg.mpr h1.1) (sub_nonneg.mpr h2.1),
      mul_nonneg (sub_nonneg.mpr h1.2) (sub_nonneg.mpr h2.2)]
  have hinv : ∀ σ : V → Bool, Function.Involutive fun (τ : V → Bool) v => σ v == τ v := by
    intro σ τ; funext v
    change (σ v == (σ v == τ v)) = τ v
    cases σ v <;> cases τ v <;> rfl
  have hkey : 0 ≤ ∑ σ, ∑ ρ, weight J g' σ * weight J g ρ * (spinProd e σ - spinProd e ρ) := by
    have hchange : ∀ σ : V → Bool,
        ∑ ρ, weight J g' σ * weight J g ρ * (spinProd e σ - spinProd e ρ)
          = ∑ τ, (1 - spinProd e τ) * (weight (fun u v => J u v + J u v * (spin (τ u) * spin (τ v)))
              (fun v => g' v + g v * spin (τ v)) σ * spinProd e σ) := by
      intro σ
      rw [← Equiv.sum_comp (hinv σ).toPerm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      change weight J g' σ * weight J g (fun v => σ v == τ v)
        * (spinProd e σ - spinProd e fun v => σ v == τ v) = _
      rw [weight_mul_weight_beq, spinProd_beq]; ring
    simp only [hchange]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun τ _ => ?_
    rw [← Finset.mul_sum]
    refine mul_nonneg (sub_nonneg.mpr (spinProd_le_one e τ))
      (sum_weight_mul_spinProd_nonneg _
        (fun u v => hpart _ _ _ (by rw [abs_of_nonneg (hJ u v)]) (habs _ _)) _
        (fun v => hpart _ _ _ (hgg v) (by cases τ v <;> norm_num [spin])) e)
  have hexpand : ∑ σ, ∑ ρ, weight J g' σ * weight J g ρ * (spinProd e σ - spinProd e ρ)
      = (∑ σ, weight J g' σ * spinProd e σ) * partitionFn J g
        - (∑ σ, weight J g σ * spinProd e σ) * partitionFn J g' := by
    have h1 : (∑ σ, weight J g' σ * spinProd e σ) * partitionFn J g
        = ∑ σ, ∑ ρ, weight J g' σ * spinProd e σ * weight J g ρ := by
      rw [partitionFn, Finset.sum_mul_sum]
    have h2 : (∑ σ, weight J g σ * spinProd e σ) * partitionFn J g'
        = ∑ σ, ∑ ρ, weight J g' σ * (weight J g ρ * spinProd e ρ) := by
      rw [mul_comm, partitionFn, Finset.sum_mul_sum]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  rw [hexpand] at hkey
  unfold gibbsMean
  rw [div_le_div_iff₀ (partitionFn_pos J g) (partitionFn_pos J g')]
  linarith

/-- On `V ⊕ Unit`, fixing `Sum.inr ()` to `true` yields the Gibbs interaction on `V` with external
field `h v = F.J (inl v) (inr ())`. -/
lemma interaction_sum_elim_true {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph (V ⊕ Unit)) (σ : V → Bool) :
    interaction F.J 0 (Sum.elim σ (fun _ => true)) =
      interaction (fun a b : V => F.J (Sum.inl a) (Sum.inl b))
        (fun a : V => F.J (Sum.inl a) (Sum.inr ())) σ := by
  unfold interaction
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr, F.diag, zero_mul, add_zero]
  have h1 : spin true = 1 := rfl
  simp only [h1, mul_one, one_mul]
  have hsym : ∀ u : Unit,
      (∑ a : V, F.J (Sum.inr u) (Sum.inl a) * spin (σ a)) =
      ∑ a : V, F.J (Sum.inl a) (Sum.inr ()) * spin (σ a) := fun u => by
    cases u; exact Finset.sum_congr rfl fun a _ => by rw [F.symm]
  have hsym2 : ∀ u : Unit,
      (∑ a : V, F.J (Sum.inl a) (Sum.inr u) * spin (σ a)) =
      ∑ a : V, F.J (Sum.inl a) (Sum.inr ()) * spin (σ a) := fun u => by
    cases u; rfl
  rw [Finset.sum_add_distrib, hsym default, hsym2 default]
  ring

private lemma sum_on_ghost_true {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph (V ⊕ Unit)) (f : (V → Bool) → ℝ) :
    (∑ τ : (V ⊕ Unit) → Bool,
      if τ (Sum.inr ()) = true then weight F.J 0 τ * f (fun a => τ (Sum.inl a)) else 0) =
    ∑ σ : V → Bool,
      weight (fun a b : V => F.J (Sum.inl a) (Sum.inl b))
        (fun a : V => F.J (Sum.inl a) (Sum.inr ())) σ * f σ := by
  let ext : (V → Bool) → ((V ⊕ Unit) → Bool) := fun σ => Sum.elim σ (fun _ => true)
  rw [← Finset.sum_filter]
  refine (Finset.sum_bij (fun σ _ => ext σ)
    (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    (fun σ₁ _ σ₂ _ h => funext fun a => by simpa [ext] using congrFun h (Sum.inl a))
    (fun τ hτ => ⟨fun a => τ (Sum.inl a), Finset.mem_univ _, funext fun p => by
      rcases p with a | ⟨⟩
      · rfl
      · exact (Finset.mem_filter.mp hτ).2.symm⟩)
    (fun σ _ => ?_)).symm
  unfold weight
  rw [interaction_sum_elim_true]
  rfl

/-- On `V ⊕ Unit`, zero-field pair correlation `F.pair (inl a) (inl b)` equals the `+`-ghost
conditional expectation `gibbsMean J_in h_g (σ_a σ_b)`. -/
theorem fg_sum_pair_eq_ghost_true {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph (V ⊕ Unit)) (a b : V) :
    F.pair (Sum.inl a) (Sum.inl b) =
      gibbsMean (fun u v : V => F.J (Sum.inl u) (Sum.inl v))
        (fun u : V => F.J (Sum.inl u) (Sum.inr ()))
        (fun σ => spin (σ a) * spin (σ b)) := by
  have hflip : Function.Involutive (fun (τ : (V ⊕ Unit) → Bool) p => !τ p) :=
    fun τ => funext fun p => by simp
  have hwt_flip : ∀ τ : (V ⊕ Unit) → Bool, weight F.J 0 (fun p => !τ p) = weight F.J 0 τ := fun τ => by
    have h := weight_flip F.J (fun _ => (0 : ℝ)) τ
    have h0 : (fun _ : V ⊕ Unit => -(0 : ℝ)) = (0 : (V ⊕ Unit) → ℝ) := funext fun _ => by norm_num
    rwa [h0] at h
  have hsplit : ∀ (f : ((V ⊕ Unit) → Bool) → ℝ), (∀ τ, f (fun p => !τ p) = f τ) →
      (∑ τ : (V ⊕ Unit) → Bool, weight F.J 0 τ * f τ) =
      2 * ∑ τ : (V ⊕ Unit) → Bool, if τ (Sum.inr ()) = true then weight F.J 0 τ * f τ else 0 := by
    intro f hfev
    have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun τ : (V ⊕ Unit) → Bool => τ (Sum.inr ()) = true)
      (fun τ => weight F.J 0 τ * f τ)).symm
    rw [hpart, Finset.sum_filter, Finset.sum_filter]
    have hneg : (∑ τ : (V ⊕ Unit) → Bool, if ¬ τ (Sum.inr ()) = true then weight F.J 0 τ * f τ else 0) =
        ∑ τ : (V ⊕ Unit) → Bool, if τ (Sum.inr ()) = true then weight F.J 0 τ * f τ else 0 := by
      rw [← Equiv.sum_comp hflip.toPerm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      change (if ¬ (!τ (Sum.inr ())) = true then weight F.J 0 (fun p => !τ p) * f (fun p => !τ p) else 0) = _
      rw [hwt_flip τ, hfev τ]
      cases τ (Sum.inr ()) <;> simp
    rw [hneg]; ring
  unfold FiniteGraph.pair FiniteGraph.expect gibbsMean partitionFn
  change (∑ τ, weight F.J 0 τ * (spin (τ (Sum.inl a)) * spin (τ (Sum.inl b)))) /
      (∑ τ, weight F.J 0 τ) = _
  rw [hsplit (fun τ => spin (τ (Sum.inl a)) * spin (τ (Sum.inl b)))
        (fun τ => by simp [spin_not]),
      show (∑ τ : (V ⊕ Unit) → Bool, weight F.J 0 τ) =
        ∑ τ, weight F.J 0 τ * 1 from Finset.sum_congr rfl fun _ _ => (mul_one _).symm,
      hsplit (fun _ => (1 : ℝ)) (fun _ => rfl),
      mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [sum_on_ghost_true F (fun σ => spin (σ a) * spin (σ b)),
      sum_on_ghost_true F (fun _ => (1 : ℝ))]
  simp only [mul_one]

/-- On `V ⊕ Unit`, `F.pair (inl a) (inr ())` equals the `+`-ghost single-spin expectation
`spinMean J_in h_g a`. -/
theorem fg_sum_pair_ghost_eq_spinMean {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph (V ⊕ Unit)) (a : V) :
    F.pair (Sum.inl a) (Sum.inr ()) =
      spinMean (fun u v : V => F.J (Sum.inl u) (Sum.inl v))
        (fun u : V => F.J (Sum.inl u) (Sum.inr ())) a := by
  rw [fg_pair_symm, ← fg_condMeanOnConst_singleton]
  unfold FiniteGraph.condMeanOnConst spinMean gibbsMean partitionFn
  have hcond : ∀ τ : (V ⊕ Unit) → Bool, (∀ u ∈ ({Sum.inr ()} : Finset (V ⊕ Unit)), τ u = true) ↔
      τ (Sum.inr ()) = true := fun _ => by simp
  simp_rw [hcond]
  rw [sum_on_ghost_true F (fun σ => spin (σ a))]
  have hden : (∑ τ : (V ⊕ Unit) → Bool, if τ (Sum.inr ()) = true then weight F.J 0 τ else 0) =
      ∑ τ : (V ⊕ Unit) → Bool, if τ (Sum.inr ()) = true then weight F.J 0 τ * 1 else 0 :=
    Finset.sum_congr rfl fun τ _ => by split_ifs <;> simp
  rw [hden, sum_on_ghost_true F (fun _ => (1 : ℝ))]
  simp only [mul_one]

/-- **DSS + Ghost-Deletion Bound on `V ⊕ Unit`:**
`F.pair (inl a) (inl b) ≤ F_in.pair a b + F.pair (inl a) (inr ()) * F.pair (inl b) (inr ())`. -/
theorem fg_sum_pair_le_in_add_ghost {V : Type} [Fintype V] [DecidableEq V]
    (F : FiniteGraph (V ⊕ Unit)) (a b : V) :
    let F_in : FiniteGraph V :=
      { J := fun u v => F.J (Sum.inl u) (Sum.inl v)
        symm := fun u v => F.symm _ _
        nonneg := fun u v => F.nonneg _ _
        diag := fun u => F.diag _ }
    F.pair (Sum.inl a) (Sum.inl b) ≤
      F_in.pair a b + F.pair (Sum.inl a) (Sum.inr ()) * F.pair (Sum.inl b) (Sum.inr ()) := by
  intro F_in
  rw [fg_sum_pair_eq_ghost_true F a b, fg_sum_pair_ghost_eq_spinMean F a,
      fg_sum_pair_ghost_eq_spinMean F b]
  have hcov := dss_cov_le_pair F_in (fun u : V => F.J (Sum.inl u) (Sum.inr ())) a b
  linarith

/-- Deleting vertices outside a subset `I` decreases zero-field pair correlations (Griffiths II). -/
theorem fg_sub_pair_le {V : Type*} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (I : Finset V) (a b : ↥I) :
    let J_I : FiniteGraph ↥I :=
      { J := fun u v => J.J u.1 v.1
        symm := fun u v => J.symm u.1 v.1
        nonneg := fun u v => J.nonneg u.1 v.1
        diag := fun u => J.diag u.1 }
    J_I.pair a b ≤ J.pair a.1 b.1 := by
  intro J_I
  let J₀ : V → V → ℝ := fun u v => if u ∈ I ∧ v ∈ I then J.J u v else 0
  have hJ₀_nn : ∀ u v, 0 ≤ J₀ u v := fun u v => by
    dsimp [J₀]; split_ifs; exact J.nonneg u v; exact le_rfl
  have hJ₀_le : ∀ u v, J₀ u v ≤ J.J u v := fun u v => by
    dsimp [J₀]; split_ifs; exact le_rfl; exact J.nonneg u v
  let e_ab : V → ℕ := Pi.single a.1 1 + Pi.single b.1 1
  have hsp_ab : ∀ σ : V → Bool, spinProd e_ab σ = spin (σ a.1) * spin (σ b.1) := fun σ => by
    dsimp [e_ab]; rw [spinProd_add, spinProd_single, spinProd_single]
  have hmono : gibbsMean J₀ 0 (spinProd e_ab) ≤ gibbsMean J.J 0 (spinProd e_ab) :=
    gibbsMean_spinProd_mono J₀ J.J hJ₀_nn hJ₀_le 0 0 (fun _ => le_rfl) (fun _ => le_rfl) e_ab
  have hrhs : gibbsMean J.J 0 (spinProd e_ab) = J.pair a.1 b.1 := by
    have hfun : spinProd e_ab = fun σ : V → Bool => spin (σ a.1) * spin (σ b.1) := funext hsp_ab
    unfold FiniteGraph.pair FiniteGraph.expect; rw [hfun]; rfl
  have hlhs : gibbsMean J₀ 0 (spinProd e_ab) = J_I.pair a b := by
    let eqv : (V → Bool) ≃ ((↥I → Bool) × ({v : V // v ∉ I} → Bool)) :=
      { toFun := fun σ => (fun u => σ u.1, fun w => σ w.1)
        invFun := fun p v => if hv : v ∈ I then p.1 ⟨v, hv⟩ else p.2 ⟨v, hv⟩
        left_inv := fun σ => funext fun v => by dsimp only; split_ifs <;> rfl
        right_inv := fun p => Prod.ext (funext fun u => by dsimp only; exact dif_pos u.2)
          (funext fun w => by dsimp only; exact dif_neg w.2) }
    have hwt : ∀ σ : V → Bool, weight J₀ 0 σ = weight J_I.J 0 (fun u => σ u.1) := fun σ => by
      unfold weight interaction
      congr 1
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      congr 1
      have h1 : ∀ u : V, (∑ v : V, J₀ u v * (spin (σ u) * spin (σ v))) =
          if hu : u ∈ I then ∑ v : ↥I, J_I.J ⟨u, hu⟩ v * (spin (σ u) * spin (σ v.1)) else 0 := by
        intro u
        by_cases hu : u ∈ I
        · rw [dif_pos hu]
          have hsub : (∑ v : V, J₀ u v * (spin (σ u) * spin (σ v))) =
              ∑ v ∈ I, J.J u v * (spin (σ u) * spin (σ v)) := by
            rw [← Finset.sum_subset (Finset.subset_univ I)]
            · refine Finset.sum_congr rfl fun v hv => by simp [J₀, hu, hv]
            · intro v _ hv; simp [J₀, hu, hv]
          rw [hsub, ← Finset.sum_coe_sort I]
        · rw [dif_neg hu]
          exact Finset.sum_eq_zero fun v _ => by simp [J₀, hu]
      simp_rw [h1]
      have hsub2 : (∑ u : V, if hu : u ∈ I then ∑ v : ↥I, J_I.J ⟨u, hu⟩ v * (spin (σ u) * spin (σ v.1)) else 0) =
          ∑ u ∈ I, ∑ v : ↥I, J.J u v.1 * (spin (σ u) * spin (σ v.1)) := by
        rw [← Finset.sum_subset (Finset.subset_univ I)]
        · refine Finset.sum_congr rfl fun u hu => by rw [dif_pos hu]
        · intro u _ hu; rw [dif_neg hu]
      rw [hsub2, ← Finset.sum_coe_sort I]
    have hsum_f : ∀ (f : (↥I → Bool) → ℝ),
        (∑ σ : V → Bool, weight J₀ 0 σ * f (fun u => σ u.1)) =
        (Fintype.card ({v : V // v ∉ I} → Bool) : ℝ) *
          (∑ τ : ↥I → Bool, weight J_I.J 0 τ * f τ) := by
      intro f
      rw [← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type]
      have hterm : ∀ τ : ↥I → Bool, ∀ ξ : {v : V // v ∉ I} → Bool,
          weight J₀ 0 (eqv.symm (τ, ξ)) * f (fun u => eqv.symm (τ, ξ) u.1) =
          weight J_I.J 0 τ * f τ := fun τ ξ => by
        rw [hwt]
        have heq : (fun u : ↥I => eqv.symm (τ, ξ) u.1) = τ := funext fun u => dif_pos u.2
        rw [heq]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    unfold gibbsMean partitionFn FiniteGraph.pair FiniteGraph.expect
    simp_rw [hsp_ab]
    have hnum := hsum_f (fun τ => spin (τ a) * spin (τ b))
    have hden := hsum_f (fun _ => (1 : ℝ))
    simp only [mul_one] at hden
    have hcard_pos : (0 : ℝ) < (Fintype.card ({v : V // v ∉ I} → Bool) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [hnum, hden, mul_div_mul_left _ _ hcard_pos.ne']
    rfl
  linarith

/-- **Lower Comparison `J_box.pair a b ≤ J_col.pair (inl a) (inl b)`:**
conditioning `J_box` on spins outside `I`, any exterior configuration induces a field on `I`
bounded in absolute value by the `+`-ghost field `h_g`. -/
theorem fg_pair_le_collapsed_of_cut {V : Type*} [Fintype V] [DecidableEq V]
    (J_box : FiniteGraph V) (I L : Finset V) (hdisj : Disjoint I L)
    (hcut : ∀ a ∈ I, ∀ w, w ∉ I → w ∉ L → J_box.J a w = 0)
    (J_col : FiniteGraph (↥I ⊕ Unit))
    (hJ_in : ∀ a b : ↥I, J_col.J (Sum.inl a) (Sum.inl b) = J_box.J a.1 b.1)
    (hJ_g : ∀ a : ↥I, J_col.J (Sum.inl a) (Sum.inr ()) = ∑ w ∈ L, J_box.J a.1 w)
    (a b : ↥I) :
    J_box.pair a.1 b.1 ≤ J_col.pair (Sum.inl a) (Sum.inl b) := by
  rw [fg_sum_pair_eq_ghost_true J_col a b]
  let J_in : ↥I → ↥I → ℝ := fun u v => J_box.J u.1 v.1
  let h_plus : ↥I → ℝ := fun u => ∑ w ∈ L, J_box.J u.1 w
  have hcol_eq : gibbsMean (fun u v : ↥I => J_col.J (Sum.inl u) (Sum.inl v))
      (fun u : ↥I => J_col.J (Sum.inl u) (Sum.inr ()))
      (fun σ => spin (σ a) * spin (σ b)) =
      gibbsMean J_in h_plus (fun σ => spin (σ a) * spin (σ b)) := by
    have h1 : (fun u v : ↥I => J_col.J (Sum.inl u) (Sum.inl v)) = J_in :=
      funext fun u => funext fun v => hJ_in u v
    have h2 : (fun u : ↥I => J_col.J (Sum.inl u) (Sum.inr ())) = h_plus :=
      funext fun u => hJ_g u
    rw [h1, h2]
  rw [hcol_eq]
  set M := gibbsMean J_in h_plus (fun σ => spin (σ a) * spin (σ b))
  let eqv : (V → Bool) ≃ ((↥I → Bool) × ({v : V // v ∉ I} → Bool)) :=
    { toFun := fun σ => (fun u => σ u.1, fun w => σ w.1)
      invFun := fun p v => if hv : v ∈ I then p.1 ⟨v, hv⟩ else p.2 ⟨v, hv⟩
      left_inv := fun σ => funext fun v => by dsimp only; split_ifs <;> rfl
      right_inv := fun p => Prod.ext (funext fun u => by dsimp only; exact dif_pos u.2)
        (funext fun w => by dsimp only; exact dif_neg w.2) }
  let h_out (ξ : {v : V // v ∉ I} → Bool) : ↥I → ℝ :=
    fun u => ∑ w : {v : V // v ∉ I}, J_box.J u.1 w.1 * spin (ξ w)
  let W_out (ξ : {v : V // v ∉ I} → Bool) : ℝ :=
    Real.exp ((1 / 2 : ℝ) * ∑ w₁ : {v : V // v ∉ I}, ∑ w₂ : {v : V // v ∉ I},
      J_box.J w₁.1 w₂.1 * (spin (ξ w₁) * spin (ξ w₂)))
  have hwt_split : ∀ (τ : ↥I → Bool) (ξ : {v : V // v ∉ I} → Bool),
      weight J_box.J 0 (eqv.symm (τ, ξ)) = W_out ξ * weight J_in (h_out ξ) τ := by
    intro τ ξ
    unfold weight W_out interaction
    rw [← Real.exp_add]
    congr 1
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    have hsum_V : ∀ f : V → ℝ, (∑ v : V, f v) = (∑ u : ↥I, f u.1) + ∑ w : {v : V // v ∉ I}, f w.1 := by
      intro f
      have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : V => v ∈ I) f).symm
      rw [hpart]
      congr 1
      · rw [Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_coe_sort I]
      · refine (Finset.sum_bij (fun w _ => w.1) (fun w _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩)
          (fun w₁ _ w₂ _ h => Subtype.ext h)
          (fun v hv => ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)).symm
    rw [hsum_V]
    simp_rw [hsum_V]
    have hval_in : ∀ u : ↥I, eqv.symm (τ, ξ) u.1 = τ u := fun u => dif_pos u.2
    have hval_out : ∀ w : {v : V // v ∉ I}, eqv.symm (τ, ξ) w.1 = ξ w := fun w => dif_neg w.2
    simp_rw [hval_in, hval_out]
    have hcross : (∑ w : {v : V // v ∉ I}, ∑ u : ↥I, J_box.J w.1 u.1 * (spin (ξ w) * spin (τ u))) =
        ∑ u : ↥I, ∑ w : {v : V // v ∉ I}, J_box.J u.1 w.1 * (spin (τ u) * spin (ξ w)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
      rw [J_box.symm w.1 u.1]; ring
    have hfield : (∑ u : ↥I, h_out ξ u * spin (τ u)) =
        ∑ u : ↥I, ∑ w : {v : V // v ∉ I}, J_box.J u.1 w.1 * (spin (τ u) * spin (ξ w)) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp [h_out]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun w _ => by ring
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcross, hfield]
    dsimp [J_in]; ring
  have hdom : ∀ (ξ : {v : V // v ∉ I} → Bool) (u : ↥I), |h_out ξ u| ≤ h_plus u := by
    intro ξ u
    dsimp [h_out, h_plus]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ w : {v : V // v ∉ I}, |J_box.J u.1 w.1 * spin (ξ w)| = J_box.J u.1 w.1 := fun w => by
      rw [abs_mul, abs_of_nonneg (J_box.nonneg _ _),
        show |spin (ξ w)| = 1 by cases ξ w <;> norm_num [spin], mul_one]
    simp_rw [hterm]
    have hfilt : (∑ w : {v : V // v ∉ I}, J_box.J u.1 w.1) =
        ∑ w ∈ Finset.univ.filter (fun w : {v : V // v ∉ I} => w.1 ∈ L), J_box.J u.1 w.1 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun w _ hw => ?_
      have hwL : w.1 ∉ L := fun h => hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact hcut u.1 u.2 w.1 w.2 hwL
    rw [hfilt]
    have hbij : (∑ w ∈ Finset.univ.filter (fun w : {v : V // v ∉ I} => w.1 ∈ L), J_box.J u.1 w.1) =
        ∑ w ∈ L, J_box.J u.1 w := by
      refine Finset.sum_bij (fun w _ => w.1)
        (fun w hw => (Finset.mem_filter.mp hw).2)
        (fun w₁ _ w₂ _ h => Subtype.ext h)
        (fun v hv => ⟨⟨v, Finset.disjoint_right.mp hdisj hv⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
        (fun _ _ => rfl)
    exact hbij.le
  have hper_ξ : ∀ ξ : {v : V // v ∉ I} → Bool,
      (∑ τ : ↥I → Bool, weight J_box.J 0 (eqv.symm (τ, ξ)) * (spin (τ a) * spin (τ b))) ≤
      M * (∑ τ : ↥I → Bool, weight J_box.J 0 (eqv.symm (τ, ξ))) := by
    intro ξ
    simp_rw [hwt_split, mul_assoc, ← Finset.mul_sum]
    have hW_pos : 0 ≤ W_out ξ := (Real.exp_pos _).le
    have hle : gibbsMean J_in (h_out ξ) (fun τ => spin (τ a) * spin (τ b)) ≤ M := by
      let e_ab : ↥I → ℕ := Pi.single a 1 + Pi.single b 1
      have hsp : (fun τ : ↥I → Bool => spin (τ a) * spin (τ b)) = spinProd e_ab :=
        funext fun τ => by dsimp [e_ab]; rw [spinProd_add, spinProd_single, spinProd_single]
      dsimp [M]; rw [hsp]
      exact gibbsMean_spinProd_le_abs_field J_in (fun u v => J_box.nonneg u.1 v.1)
        (h_out ξ) h_plus (hdom ξ) e_ab
    have hZ_pos := partitionFn_pos J_in (h_out ξ)
    have hmul := (div_le_iff₀ hZ_pos).mp hle
    calc W_out ξ * (∑ τ : ↥I → Bool, weight J_in (h_out ξ) τ * (spin (τ a) * spin (τ b)))
        ≤ W_out ξ * (M * partitionFn J_in (h_out ξ)) := mul_le_mul_of_nonneg_left hmul hW_pos
      _ = M * (W_out ξ * ∑ τ : ↥I → Bool, weight J_in (h_out ξ) τ) := by unfold partitionFn; ring
  unfold FiniteGraph.pair FiniteGraph.expect gibbsMean partitionFn
  change (∑ σ : V → Bool, weight J_box.J 0 σ * (spin (σ a.1) * spin (σ b.1))) /
      partitionFn J_box.J 0 ≤ M
  rw [div_le_iff₀ (partitionFn_pos J_box.J 0)]
  unfold partitionFn
  conv_lhs => rw [← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun ξ _ => ?_
  have heq1 : (∑ τ : ↥I → Bool, weight J_box.J 0 (eqv.symm (τ, ξ)) *
      (spin (eqv.symm (τ, ξ) a.1) * spin (eqv.symm (τ, ξ) b.1))) =
      ∑ τ : ↥I → Bool, weight J_box.J 0 (eqv.symm (τ, ξ)) * (spin (τ a) * spin (τ b)) :=
    Finset.sum_congr rfl fun τ _ => by simp [eqv, a.2, b.2]
  rw [heq1]
  exact hper_ξ ξ

/-! ### 2. Exact Switching + Exterior Cluster + Griffiths II Bound for `collapsedConnectProb` -/

section CollapsedProbBound

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

private def edgesInH (G : EdgeGraph V E) (Ei : Finset E) (H : Finset V) : Finset E :=
  Ei.filter fun e => G.u e ∈ H ∧ G.v e ∈ H

private def edgesExtH (G : EdgeGraph V E) (Ei : Finset E) (H : Finset V) : Finset E :=
  Ei.filter fun e => G.u e ∉ H ∧ G.v e ∉ H

private noncomputable def Ψ_extH (G : EdgeGraph V E) (U L H : Finset V) : ℝ :=
  let Ei := G.interiorEdges U L
  let I := U \ L
  let Eext := edgesExtH G Ei H
  ∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
    if validCurr G Eext (I \ H) n₁ ∧ validCurr G Eext (I \ H) n₂ ∧
       (∀ x ∈ I \ H, ∃ w ∈ L, G.connectedIn Eext n₁ n₂ x w)
    then G.currWeight Eext n₁ * G.currWeight Eext n₂
    else 0

private lemma Ψ_extH_nonneg (G : EdgeGraph V E) (U L H : Finset V) : 0 ≤ Ψ_extH G U L H := by
  unfold Ψ_extH; dsimp only
  refine Finset.sum_nonneg fun n₁ _ => Finset.sum_nonneg fun n₂ _ => ?_
  split_ifs
  · exact mul_nonneg (G.currWeight_nonneg _ _) (G.currWeight_nonneg _ _)
  · exact le_rfl

private lemma even_sum_finset {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, Even (f x)) : Even (∑ x ∈ s, f x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

/-- On `¬ setsConnectedIn Ei n₁ n₂ B L`, the parity of `degOdd` on `L` is always even! -/
private lemma even_sum_degOdd_L_of_not_conn (G : EdgeGraph V E) {U L B : Finset V}
    (hLU : L ⊆ U) (hB : B ⊆ U \ L) {n₁ n₂ : CurrentConfig E}
    (h1 : validCurr G (G.interiorEdges U L) ((U \ L) \ B) n₁)
    (h2 : validCurr G (G.interiorEdges U L) ((U \ L) \ B) n₂)
    (hnc : ¬ G.setsConnectedIn (G.interiorEdges U L) n₁ n₂ B L) :
    Even (∑ x ∈ L, G.degOdd (G.interiorEdges U L) n₂ x) := by
  let Ei := G.interiorEdges U L
  let I := U \ L
  let C_L : Finset V := I.filter fun x => ∃ w ∈ L, G.connectedIn Ei n₁ n₂ x w
  let C : Finset V := C_L ∪ L
  have hcut : ∀ e ∈ Ei, (n₂ e).isOdd = true → (G.u e ∈ C ↔ G.v e ∈ C) := by
    intro e he hodd
    have hopen : (n₂ e).isOpen = true := by cases h : n₂ e <;> simp_all [EdgeState.isOdd, EdgeState.isOpen]
    have heU : G.u e ∈ U ∧ G.v e ∈ U := by
      have := (Finset.mem_filter.mp he).2; exact ⟨this.1, this.2.1⟩
    have hstep : ∀ x y : V, x ∈ C → y ∈ U →
        ((G.u e = x ∧ G.v e = y) ∨ (G.u e = y ∧ G.v e = x)) → y ∈ C := by
      intro x y hx hy hend
      have hconn_x : ∃ w ∈ L, G.connectedIn Ei n₁ n₂ x w := by
        rcases Finset.mem_union.mp hx with hxCL | hxL
        · exact (Finset.mem_filter.mp hxCL).2
        · exact ⟨x, hxL, Relation.ReflTransGen.refl⟩
      obtain ⟨w, hwL, hxw⟩ := hconn_x
      have hadj : G.openAdj Ei n₁ n₂ y x := ⟨e, he, Or.inr hopen, hend.symm⟩
      have hyw : G.connectedIn Ei n₁ n₂ y w := Relation.ReflTransGen.head hadj hxw
      by_cases hyL : y ∈ L
      · exact Finset.mem_union_right _ hyL
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hy, hyL⟩, w, hwL, hyw⟩)
    exact ⟨fun hu => hstep (G.u e) (G.v e) hu heU.2 (Or.inl ⟨rfl, rfl⟩),
           fun hv => hstep (G.v e) (G.u e) hv heU.1 (Or.inr ⟨rfl, rfl⟩)⟩
  have hevC : Even (∑ x ∈ C, G.degOdd Ei n₂ x) :=
    G.even_sum_degBool_of_closed_cut Ei (fun e => (n₂ e).isOdd) C hcut
  have hdisj : Disjoint C_L L := Finset.disjoint_left.mpr fun x hxCL hxL =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxCL).1).2 hxL
  rw [Finset.sum_union hdisj] at hevC
  have hevCL : Even (∑ x ∈ C_L, G.degOdd Ei n₂ x) :=
    even_sum_finset C_L (fun x => G.degOdd Ei n₂ x) fun x hxCL => by
      have hxI : x ∈ I := (Finset.mem_filter.mp hxCL).1
      have hxnotB : x ∉ B := fun hxB => by
        obtain ⟨w, hwL, hxw⟩ := (Finset.mem_filter.mp hxCL).2
        exact hnc ⟨x, hxB, w, hwL, hxw⟩
      exact Nat.not_odd_iff_even.mp (h2.2 x (Finset.mem_sdiff.mpr ⟨hxI, hxnotB⟩))
  obtain ⟨kC, hkC⟩ := hevC
  obtain ⟨kCL, hkCL⟩ := hevCL
  dsimp only [Ei] at hkC hkCL
  refine ⟨kC - kCL, by omega⟩

/-- Switching cancellation on `B ↔ L` in the `Z_pp * Z_pm` two-current sum. -/
private lemma sum_connected_signed_eq_zero (G : EdgeGraph V E) {U L B : Finset V}
    (hB : B ⊆ U \ L) :
    let Ei := G.interiorEdges U L
    let I := U \ L
    (∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
      if validCurr G Ei (I \ B) n₁ ∧ validCurr G Ei (I \ B) n₂ ∧ G.setsConnectedIn Ei n₁ n₂ B L
      then G.currWeight Ei n₁ * G.currWeight Ei n₂ * (-1 : ℝ) ^ (∑ x ∈ L, G.degOdd Ei n₂ x)
      else 0) = 0 := by
  intro Ei I
  let mConn : CurrentConfig E → Prop := fun m =>
    ∃ b ∈ B, ∃ w ∈ L, Relation.ReflTransGen (G.singleOpenAdj Ei m) b w
  have hconn_eq : ∀ n₁ n₂ : CurrentConfig E,
      G.setsConnectedIn Ei n₁ n₂ B L ↔ mConn (fun e => EdgeState.combine (n₁ e) (n₂ e)) := by
    intro n₁ n₂
    have hadj : G.openAdj Ei n₁ n₂ = G.singleOpenAdj Ei (fun e => EdgeState.combine (n₁ e) (n₂ e)) := by
      funext u v; unfold EdgeGraph.openAdj EdgeGraph.singleOpenAdj
      simp [EdgeState.combine_isOpen, Bool.or_eq_true]
    unfold EdgeGraph.setsConnectedIn EdgeGraph.connectedIn mConn
    simp [hadj]
  have hrew :
      (∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
        if validCurr G Ei (I \ B) n₁ ∧ validCurr G Ei (I \ B) n₂ ∧ G.setsConnectedIn Ei n₁ n₂ B L
        then G.currWeight Ei n₁ * G.currWeight Ei n₂ * (-1 : ℝ) ^ (∑ x ∈ L, G.degOdd Ei n₂ x)
        else 0) =
      ∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
        if (∀ e ∉ Ei, n₁ e = .closed) ∧ (∀ e ∉ Ei, n₂ e = .closed) then
          G.currWeight Ei n₁ * G.currWeight Ei n₂ *
            (if (∀ x ∈ I \ B, ¬ Odd (G.degBool Ei (fun e => (n₁ e).isOdd) x)) ∧
                (∀ x ∈ I \ B, ¬ Odd (G.degBool Ei (fun e => (n₂ e).isOdd) x)) ∧
                mConn (fun e => EdgeState.combine (n₁ e) (n₂ e))
             then (-1 : ℝ) ^ (∑ x ∈ L, G.degBool Ei (fun e => (n₂ e).isOdd) x)
             else 0)
        else 0 := by
    refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
    simp only [validCurr, EdgeGraph.degOdd, hconn_eq]
    by_cases h12 : (∀ e ∉ Ei, n₁ e = .closed) ∧ (∀ e ∉ Ei, n₂ e = .closed)
    · rw [if_pos h12]
      by_cases hr : (∀ x ∈ I \ B, ¬ Odd (G.degBool Ei (fun e => (n₁ e).isOdd) x)) ∧
          (∀ x ∈ I \ B, ¬ Odd (G.degBool Ei (fun e => (n₂ e).isOdd) x)) ∧
          mConn (fun e => EdgeState.combine (n₁ e) (n₂ e))
      · rw [if_pos ⟨⟨h12.1, hr.1⟩, ⟨h12.2, hr.2.1⟩, hr.2.2⟩, if_pos hr]
      · rw [if_neg (fun h => hr ⟨h.1.2, h.2.1.2, h.2.2⟩), if_neg hr, mul_zero]
    · rw [if_neg (fun h => h12 ⟨h.1.1, h.2.1.1⟩), if_neg h12]
  rw [hrew]
  let Φ : CurrentConfig E → (E → Bool) → (E → Bool) → ℝ := fun m b₁ b₂ =>
    if (∀ x ∈ I \ B, ¬ Odd (G.degBool Ei b₁ x)) ∧
       (∀ x ∈ I \ B, ¬ Odd (G.degBool Ei b₂ x)) ∧ mConn m
    then (-1 : ℝ) ^ (∑ x ∈ L, G.degBool Ei b₂ x)
    else 0
  have hfib := G.sum_curr_pair_fiber Ei Φ
  dsimp only [Φ] at hfib
  rw [hfib]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hm : (∀ e ∉ Ei, m e = .closed) ∧ mConn m
  · obtain ⟨_, b, hbB, w, hwL, hbw⟩ := hm
    obtain ⟨P, hPEi, hPopen, hPodd⟩ := G.exists_odd_path_subset Ei m hbw
    let flipP : (E → Bool) → (E → Bool) := fun b₁ e => if e ∈ P then !b₁ e else b₁ e
    have hflip_inv : Function.Involutive flipP := fun b₁ => funext fun e => by
      dsimp [flipP]; split_ifs <;> simp
    set S := ∑ b₁ : E → Bool,
      if (∀ e ∉ Ei, m e = .closed) ∧ (∀ e, m e = .closed → b₁ e = false) then
        (∏ e ∈ Ei, (m e).combinedWeight (G.K e)) *
          (if (∀ x ∈ I \ B, ¬ Odd (G.degBool Ei b₁ x)) ∧
              (∀ x ∈ I \ B, ¬ Odd (G.degBool Ei (fun e => xor (b₁ e) (m e).isOdd) x)) ∧
              mConn m
           then (-1 : ℝ) ^ (∑ x ∈ L, G.degBool Ei (fun e => xor (b₁ e) (m e).isOdd) x)
           else 0)
      else 0
    have hS_neg : S = -S := by
      dsimp [S]
      conv_lhs => rw [← Equiv.sum_comp (Function.Involutive.toPerm flipP hflip_inv)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      have hcl_iff : (∀ e, m e = .closed → flipP b₁ e = false) ↔ (∀ e, m e = .closed → b₁ e = false) := by
        constructor <;> intro h e he
        · have heP : e ∉ P := fun hmem => by
            have := hPopen e hmem; rw [he] at this; simp [EdgeState.isOpen] at this
          simpa [flipP, heP] using h e he
        · have heP : e ∉ P := fun hmem => by
            have := hPopen e hmem; rw [he] at this; simp [EdgeState.isOpen] at this
          simpa [flipP, heP] using h e he
      have hb2_eq : (fun e => xor (flipP b₁ e) (m e).isOdd) =
          (fun e => if e ∈ P then !(xor (b₁ e) (m e).isOdd) else xor (b₁ e) (m e).isOdd) := by
        funext e; dsimp [flipP]
        by_cases he : e ∈ P
        · rw [if_pos he, if_pos he]; cases b₁ e <;> cases (m e).isOdd <;> rfl
        · rw [if_neg he, if_neg he]
      have hpar_IB : ∀ (b_fn : E → Bool) (x : V), x ∈ I \ B →
          (¬ Odd (G.degBool Ei (fun e => if e ∈ P then !b_fn e else b_fn e) x) ↔
           ¬ Odd (G.degBool Ei b_fn x)) := by
        intro b_fn x hx
        have hxb : x ≠ b := fun heq => (Finset.mem_sdiff.mp hx).2 (heq ▸ hbB)
        have hxw : x ≠ w := fun heq =>
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2 (heq ▸ hwL)
        have hevP : Even (G.degSet P x) := by
          have := hPodd x; simp [hxb, hxw] at this; exact this
        obtain ⟨k, hk⟩ := G.degBool_flip_add hPEi b_fn x
        obtain ⟨p, hp⟩ := hevP
        constructor
        · intro h hodd; apply h; obtain ⟨r, hr⟩ := hodd
          refine ⟨(G.degBool Ei (fun e => if e ∈ P then !b_fn e else b_fn e) x) / 2, by omega⟩
        · intro h hodd; apply h; obtain ⟨r, hr⟩ := hodd
          refine ⟨(G.degBool Ei b_fn x) / 2, by omega⟩
      have hsign_L : (-1 : ℝ) ^ (∑ x ∈ L, G.degBool Ei (fun e => xor (flipP b₁ e) (m e).isOdd) x) =
          -((-1 : ℝ) ^ (∑ x ∈ L, G.degBool Ei (fun e => xor (b₁ e) (m e).isOdd) x)) := by
        rw [hb2_eq]
        let b₂ : E → Bool := fun e => xor (b₁ e) (m e).isOdd
        have hsum_add : ∃ K : ℕ,
            (∑ x ∈ L, G.degBool Ei (fun e => if e ∈ P then !b₂ e else b₂ e) x) +
            (∑ x ∈ L, G.degBool Ei b₂ x) = (∑ x ∈ L, G.degSet P x) + 2 * K := by
          choose kf hkf using fun x => G.degBool_flip_add hPEi b₂ x
          refine ⟨∑ x ∈ L, kf x, ?_⟩
          rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ => hkf x
        have hP_odd_L : Odd (∑ x ∈ L, G.degSet P x) := by
          rw [← Finset.add_sum_erase _ _ hwL]
          have hwo : Odd (G.degSet P w) := by
            have hwb : w ≠ b := fun heq =>
              (Finset.mem_sdiff.mp (hB hbB)).2 (heq ▸ hwL)
            have := hPodd w; simp [hwb] at this; exact this
          have hrest : Even (∑ x ∈ L.erase w, G.degSet P x) :=
            even_sum_finset (L.erase w) (fun x => G.degSet P x) fun x hx => by
              have hxw : x ≠ w := (Finset.mem_erase.mp hx).1
              have hxb : x ≠ b := fun heq =>
                (Finset.mem_sdiff.mp (hB hbB)).2 (heq ▸ (Finset.mem_erase.mp hx).2)
              have := hPodd x; simp [hxb, hxw] at this; exact this
          obtain ⟨a, ha⟩ := hwo; obtain ⟨c, hc⟩ := hrest
          exact ⟨a + c, by omega⟩
        obtain ⟨K, hK⟩ := hsum_add
        obtain ⟨t, ht⟩ := hP_odd_L
        rcases Nat.even_or_odd (∑ x ∈ L, G.degBool Ei b₂ x) with ⟨r, hr⟩ | ⟨r, hr⟩
        · have hodd' : Odd (∑ x ∈ L, G.degBool Ei (fun e => if e ∈ P then !b₂ e else b₂ e) x) :=
            ⟨t + K - r, by omega⟩
          rw [hodd'.neg_one_pow, (show Even (∑ x ∈ L, G.degBool Ei b₂ x) from ⟨r, hr⟩).neg_one_pow]
        · have hev' : Even (∑ x ∈ L, G.degBool Ei (fun e => if e ∈ P then !b₂ e else b₂ e) x) :=
            ⟨t + K - r, by omega⟩
          rw [hev'.neg_one_pow, (show Odd (∑ x ∈ L, G.degBool Ei b₂ x) from ⟨r, hr⟩).neg_one_pow]
          norm_num
      have happ : (Function.Involutive.toPerm flipP hflip_inv) b₁ = flipP b₁ := rfl
      rw [happ]
      by_cases h1 : (∀ e ∉ Ei, m e = .closed) ∧ (∀ e, m e = .closed → b₁ e = false)
      · have h1' : (∀ e ∉ Ei, m e = .closed) ∧ (∀ e, m e = .closed → flipP b₁ e = false) :=
          ⟨h1.1, hcl_iff.mpr h1.2⟩
        rw [if_pos h1', if_pos h1]
        have hp1_iff : (∀ x ∈ I \ B, ¬ Odd (G.degBool Ei (flipP b₁) x)) ↔
            (∀ x ∈ I \ B, ¬ Odd (G.degBool Ei b₁ x)) :=
          forall₂_congr fun x hx => hpar_IB b₁ x hx
        have hp2_iff : (∀ x ∈ I \ B, ¬ Odd (G.degBool Ei (fun e => xor (flipP b₁ e) (m e).isOdd) x)) ↔
            (∀ x ∈ I \ B, ¬ Odd (G.degBool Ei (fun e => xor (b₁ e) (m e).isOdd) x)) := by
          rw [hb2_eq]
          exact forall₂_congr fun x hx => hpar_IB (fun e => xor (b₁ e) (m e).isOdd) x hx
        by_cases hp : (∀ x ∈ I \ B, ¬ Odd (G.degBool Ei b₁ x)) ∧
            (∀ x ∈ I \ B, ¬ Odd (G.degBool Ei (fun e => xor (b₁ e) (m e).isOdd) x)) ∧ mConn m
        · rw [if_pos ⟨hp1_iff.mpr hp.1, hp2_iff.mpr hp.2.1, hp.2.2⟩, if_pos hp, hsign_L]; ring
        · rw [if_neg (fun h => hp ⟨hp1_iff.mp h.1, hp2_iff.mp h.2.1, h.2.2⟩), if_neg hp]; ring
      · have h1' : ¬ ((∀ e ∉ Ei, m e = .closed) ∧ (∀ e, m e = .closed → flipP b₁ e = false)) :=
          fun h => h1 ⟨h.1, hcl_iff.mp h.2⟩
        rw [if_neg h1', if_neg h1, neg_zero]
    linarith
  · refine Finset.sum_eq_zero fun b₁ _ => ?_
    split_ifs with h1 h2
    · exact absurd ⟨h1.1, h2.2.2⟩ hm
    · simp
    · rfl

/-- Unified exterior-cluster decomposition on `¬ setsConnectedIn Ei n₁ n₂ B L` for ANY `B₀ ⊆ B`:
specializing to `B₀ = ∅` gives `N_local`, and `B₀ = B` gives `2^{-2|I\B|} Z_pp * Z_pm`. -/
private lemma cluster_decomp_ext_L (G : EdgeGraph V E) {U L B B₀ : Finset V}
    (hLU : L ⊆ U) (hB : B ⊆ U \ L) (hB₀ : B₀ ⊆ B) :
    let Ei := G.interiorEdges U L
    let I := U \ L
    (∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
      if validCurr G Ei (I \ B₀) n₁ ∧ validCurr G Ei (I \ B₀) n₂ ∧ ¬ G.setsConnectedIn Ei n₁ n₂ B L
      then G.currWeight Ei n₁ * G.currWeight Ei n₂
      else 0) =
    ∑ H ∈ I.powerset.filter (fun H => B ⊆ H),
      Ψ_extH G U L H *
        ((2 : ℝ) ^ (-((H \ B₀).card : ℤ)) * G.partFnOn (edgesInH G Ei H) (H \ B₀) (fun _ => true)) ^ 2 := by
  intro Ei I
  -- Partition LHS by `H_of n₁ n₂ = I \ {x ∈ I | ∃ w ∈ L, connectedIn Ei n₁ n₂ x w}`.
  let C_of (n₁ n₂ : CurrentConfig E) : Finset V :=
    I.filter fun x => ∃ w ∈ L, G.connectedIn Ei n₁ n₂ x w
  let H_of (n₁ n₂ : CurrentConfig E) : Finset V := I \ C_of n₁ n₂
  let 𝓗 : Finset (Finset V) := I.powerset.filter fun H => B ⊆ H
  have hH_mem : ∀ n₁ n₂, ¬ G.setsConnectedIn Ei n₁ n₂ B L → H_of n₁ n₂ ∈ 𝓗 := by
    intro n₁ n₂ hnc
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, fun b hb => ?_⟩
    refine Finset.mem_sdiff.mpr ⟨hB hb, fun hbC => ?_⟩
    obtain ⟨w, hwL, hbw⟩ := (Finset.mem_filter.mp hbC).2
    exact hnc ⟨b, hb, w, hwL, hbw⟩
  have hpart :
      (∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
        if validCurr G Ei (I \ B₀) n₁ ∧ validCurr G Ei (I \ B₀) n₂ ∧ ¬ G.setsConnectedIn Ei n₁ n₂ B L
        then G.currWeight Ei n₁ * G.currWeight Ei n₂ else 0) =
      ∑ H ∈ 𝓗, ∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
        if validCurr G Ei (I \ B₀) n₁ ∧ validCurr G Ei (I \ B₀) n₂ ∧ H_of n₁ n₂ = H
        then G.currWeight Ei n₁ * G.currWeight Ei n₂ else 0 := by
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    by_cases hvalid : validCurr G Ei (I \ B₀) n₁ ∧ validCurr G Ei (I \ B₀) n₂
    · by_cases hnc : ¬ G.setsConnectedIn Ei n₁ n₂ B L
      · rw [if_pos ⟨hvalid.1, hvalid.2, hnc⟩]
        rw [Finset.sum_eq_single (H_of n₁ n₂)]
        · rw [if_pos ⟨hvalid.1, hvalid.2, rfl⟩]
        · intro H _ hne; rw [if_neg (fun h => hne h.2.2.symm)]
        · intro habs; exact absurd (hH_mem n₁ n₂ hnc) habs
      · rw [if_neg (fun h => hnc h.2.2)]
        refine (Finset.sum_eq_zero fun H hH => if_neg fun h => hnc ?_).symm
        intro ⟨b, hbB, w, hwL, hbw⟩
        have hbH : b ∈ H := (Finset.mem_filter.mp hH).2 hbB
        rw [← h.2.2] at hbH
        exact (Finset.mem_sdiff.mp hbH).2 (Finset.mem_filter.mpr ⟨hB hbB, w, hwL, hbw⟩)
    · rw [if_neg (fun h => hvalid ⟨h.1, h.2.1⟩)]
      exact (Finset.sum_eq_zero fun H _ => if_neg fun h => hvalid ⟨h.1, h.2.1⟩).symm
  rw [hpart]
  refine Finset.sum_congr rfl fun H hH => ?_
  have hHI : H ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hH).1
  have hBH : B ⊆ H := (Finset.mem_filter.mp hH).2
  let Ein := edgesInH G Ei H
  let Eext := edgesExtH G Ei H
  have hdisjE : Disjoint Ein Eext := Finset.disjoint_left.mpr fun e h1 h2 =>
    (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hEin_sub : Ein ⊆ Ei := Finset.filter_subset _ _
  have hEext_sub : Eext ⊆ Ei := Finset.filter_subset _ _
  -- Check that `H_of n₁ n₂ = H` forces all cut edges in `Ei \ (Ein ∪ Eext)` to be closed.
  have hcut_closed : ∀ n₁ n₂, H_of n₁ n₂ = H → ∀ e ∈ Ei, e ∉ Ein ∪ Eext →
      n₁ e = .closed ∧ n₂ e = .closed := by
    intro n₁ n₂ hHeq e heEi henot
    have heU : G.u e ∈ U ∧ G.v e ∈ U := by
      have := (Finset.mem_filter.mp heEi).2; exact ⟨this.1, this.2.1⟩
    have hcross : (G.u e ∈ H ∧ G.v e ∉ H) ∨ (G.v e ∈ H ∧ G.u e ∉ H) := by
      by_cases hu : G.u e ∈ H <;> by_cases hv : G.v e ∈ H
      · exact absurd (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heEi, hu, hv⟩)) henot
      · exact Or.inl ⟨hu, hv⟩
      · exact Or.inr ⟨hv, hu⟩
      · exact absurd (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heEi, hu, hv⟩)) henot
    have hnot_open : ¬ ((n₁ e).isOpen = true ∨ (n₂ e).isOpen = true) := by
      intro hopen
      have hreach : ∀ x y : V, x ∈ H → y ∈ U → y ∉ H →
          ((G.u e = x ∧ G.v e = y) ∨ (G.u e = y ∧ G.v e = x)) → False := by
        intro x y hxH hyU hynotH hend
        have hxH' : x ∈ H_of n₁ n₂ := hHeq.symm ▸ hxH
        have hy_conn : ∃ w ∈ L, G.connectedIn Ei n₁ n₂ y w := by
          by_cases hyL : y ∈ L
          · exact ⟨y, hyL, Relation.ReflTransGen.refl⟩
          · have hyI : y ∈ I := Finset.mem_sdiff.mpr ⟨hyU, hyL⟩
            have hyC : y ∈ C_of n₁ n₂ := by
              by_contra hnotC
              have : y ∈ H_of n₁ n₂ := Finset.mem_sdiff.mpr ⟨hyI, hnotC⟩
              rw [hHeq] at this; exact hynotH this
            exact (Finset.mem_filter.mp hyC).2
        obtain ⟨w, hwL, hyw⟩ := hy_conn
        have hadj : G.openAdj Ei n₁ n₂ x y := ⟨e, heEi, hopen, hend⟩
        exact (Finset.mem_sdiff.mp hxH').2
          (Finset.mem_filter.mpr ⟨hHI hxH, w, hwL, Relation.ReflTransGen.head hadj hyw⟩)
      rcases hcross with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · exact hreach (G.u e) (G.v e) hu heU.2 hv (Or.inl ⟨rfl, rfl⟩)
      · exact hreach (G.v e) (G.u e) hv heU.1 hu (Or.inr ⟨rfl, rfl⟩)
    have hcl : ∀ s : EdgeState, ¬ s.isOpen = true → s = .closed := fun s hs => by
      cases s <;> simp_all [EdgeState.isOpen]
    exact ⟨hcl (n₁ e) (fun h => hnot_open (Or.inl h)), hcl (n₂ e) (fun h => hnot_open (Or.inr h))⟩
  -- Rewrite LHS via `sum_supported_union_disjoint` on `Ein ∪ Eext`.
  have hlhs_supp :
      (∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
        if validCurr G Ei (I \ B₀) n₁ ∧ validCurr G Ei (I \ B₀) n₂ ∧ H_of n₁ n₂ = H
        then G.currWeight Ei n₁ * G.currWeight Ei n₂ else 0) =
      ∑ n₁ : CurrentConfig E,
        if ∀ e ∉ Ein ∪ Eext, n₁ e = .closed then
          ∑ n₂ : CurrentConfig E,
            if ∀ e ∉ Ein ∪ Eext, n₂ e = .closed then
              (if validCurr G Ei (I \ B₀) n₁ ∧ validCurr G Ei (I \ B₀) n₂ ∧ H_of n₁ n₂ = H
               then G.currWeight Ei n₁ * G.currWeight Ei n₂ else 0)
            else 0
        else 0 := by
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    by_cases h1 : ∀ e ∉ Ein ∪ Eext, n₁ e = .closed
    · rw [if_pos h1]
      refine Finset.sum_congr rfl fun n₂ _ => ?_
      by_cases h2 : ∀ e ∉ Ein ∪ Eext, n₂ e = .closed
      · rw [if_pos h2]
      · rw [if_neg h2, if_neg]
        intro hcond
        apply h2; intro e he
        by_cases heEi : e ∈ Ei
        · exact (hcut_closed n₁ n₂ hcond.2.2 e heEi he).2
        · exact hcond.2.1.1 e heEi
    · rw [if_neg h1]
      refine Finset.sum_eq_zero fun n₂ _ => if_neg fun hcond => h1 fun e he => ?_
      by_cases heEi : e ∈ Ei
      · exact (hcut_closed n₁ n₂ hcond.2.2 e heEi he).1
      · exact hcond.1.1 e heEi
  rw [hlhs_supp]
  rw [sum_supported_union_disjoint (z := EdgeState.closed) hdisjE]
  simp_rw [sum_supported_union_disjoint (z := EdgeState.closed) hdisjE]
  -- Now swap sums to `(n₁_ext, n₂_ext)` outer and `(n₁_in, n₂_in)` inner!
  have hfactor : ∀ (n₁_in n₁_ext n₂_in n₂_ext : CurrentConfig E),
      (∀ e ∉ Ein, n₁_in e = .closed) → (∀ e ∉ Eext, n₁_ext e = .closed) →
      (∀ e ∉ Ein, n₂_in e = .closed) → (∀ e ∉ Eext, n₂_ext e = .closed) →
      let n₁ := mergeOn Ein n₁_in n₁_ext
      let n₂ := mergeOn Ein n₂_in n₂_ext
      (if validCurr G Ei (I \ B₀) n₁ ∧ validCurr G Ei (I \ B₀) n₂ ∧ H_of n₁ n₂ = H
       then G.currWeight Ei n₁ * G.currWeight Ei n₂ else 0) =
      (if validCurr G Eext (I \ H) n₁_ext ∧ validCurr G Eext (I \ H) n₂_ext ∧
          (∀ x ∈ I \ H, ∃ w ∈ L, G.connectedIn Eext n₁_ext n₂_ext x w)
       then G.currWeight Eext n₁_ext * G.currWeight Eext n₂_ext else 0) *
      ((if validCurr G Ein (H \ B₀) n₁_in then G.currWeight Ein n₁_in else 0) *
       (if validCurr G Ein (H \ B₀) n₂_in then G.currWeight Ein n₂_in else 0)) := by
    intro n₁_in n₁_ext n₂_in n₂_ext h1in h1ext h2in h2ext n₁ n₂
    have hsupp_n : ∀ (nin next : CurrentConfig E),
        (∀ e ∉ Ein, nin e = .closed) → (∀ e ∉ Eext, next e = .closed) →
        ∀ e ∉ Ein ∪ Eext, mergeOn Ein nin next e = .closed := by
      intro nin next _ hnext e he
      have he1 : e ∉ Ein := fun h => he (Finset.mem_union_left _ h)
      have he2 : e ∉ Eext := fun h => he (Finset.mem_union_right _ h)
      simp [mergeOn, he1, hnext e he2]
    have hdeg_split : ∀ (nin next : CurrentConfig E),
        (∀ e ∉ Ein, nin e = .closed) → (∀ e ∉ Eext, next e = .closed) →
        (∀ x ∈ H, G.degOdd Ei (mergeOn Ein nin next) x = G.degOdd Ein nin x) ∧
        (∀ x, x ∉ H → G.degOdd Ei (mergeOn Ein nin next) x = G.degOdd Eext next x) := by
      intro nin next hnin hnext
      have hEi_eq : Ei = (Ein ∪ Eext) ∪ (Ei \ (Ein ∪ Eext)) :=
        (Finset.union_sdiff_of_subset (Finset.union_subset hEin_sub hEext_sub)).symm
      have hcut_zero : ∀ x : V,
          G.degOdd (Ei \ (Ein ∪ Eext)) (mergeOn Ein nin next) x = 0 := by
        intro x
        have hzero : G.degBool (Ei \ (Ein ∪ Eext)) (fun e => (mergeOn Ein nin next e).isOdd) x =
            G.degBool (Ei \ (Ein ∪ Eext)) (fun _ => false) x :=
          G.degBool_congr _ (fun e he => by
            rw [hsupp_n nin next hnin hnext e (Finset.mem_sdiff.mp he).2]; rfl) x
        unfold EdgeGraph.degOdd; rw [hzero]; unfold EdgeGraph.degBool; simp
      have hsplit_all : ∀ x : V, G.degOdd Ei (mergeOn Ein nin next) x =
          G.degOdd Ein nin x + G.degOdd Eext next x := by
        intro x
        unfold EdgeGraph.degOdd
        conv_lhs => rw [hEi_eq, G.degBool_union_disjoint Finset.disjoint_sdiff,
          G.degBool_union_disjoint hdisjE]
        have hc0 := hcut_zero x
        unfold EdgeGraph.degOdd at hc0
        rw [hc0, add_zero]
        have h1 : G.degBool Ein (fun e => (mergeOn Ein nin next e).isOdd) x =
            G.degBool Ein (fun e => (nin e).isOdd) x :=
          G.degBool_congr Ein (fun e he => by simp [mergeOn, he]) x
        have h2 : G.degBool Eext (fun e => (mergeOn Ein nin next e).isOdd) x =
            G.degBool Eext (fun e => (next e).isOdd) x :=
          G.degBool_congr Eext (fun e he => by
            have : e ∉ Ein := Finset.disjoint_right.mp hdisjE he
            simp [mergeOn, this]) x
        rw [h1, h2]
      refine ⟨fun x hxH => ?_, fun x hxnotH => ?_⟩
      · rw [hsplit_all x]
        have h0 : G.degOdd Eext next x = 0 := by
          unfold EdgeGraph.degOdd EdgeGraph.degBool
          have hf1 : (Eext.filter fun e => (next e).isOdd && decide (G.u e = x)) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun e he h => by
              have hu := (Finset.mem_filter.mp he).2.1
              have heq : G.u e = x := by simp at h; exact h.2
              exact hu (heq ▸ hxH)
          have hf2 : (Eext.filter fun e => (next e).isOdd && decide (G.v e = x)) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun e he h => by
              have hv := (Finset.mem_filter.mp he).2.2
              have heq : G.v e = x := by simp at h; exact h.2
              exact hv (heq ▸ hxH)
          rw [hf1, hf2]; simp
        omega
      · rw [hsplit_all x]
        have h0 : G.degOdd Ein nin x = 0 := by
          unfold EdgeGraph.degOdd EdgeGraph.degBool
          have hf1 : (Ein.filter fun e => (nin e).isOdd && decide (G.u e = x)) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun e he h => by
              have hu := (Finset.mem_filter.mp he).2.1
              have heq : G.u e = x := by simp at h; exact h.2
              exact hxnotH (heq ▸ hu)
          have hf2 : (Ein.filter fun e => (nin e).isOdd && decide (G.v e = x)) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun e he h => by
              have hv := (Finset.mem_filter.mp he).2.2
              have heq : G.v e = x := by simp at h; exact h.2
              exact hxnotH (heq ▸ hv)
          rw [hf1, hf2]; simp
        omega
    have hvalid_iff : ∀ (nin next : CurrentConfig E),
        (∀ e ∉ Ein, nin e = .closed) → (∀ e ∉ Eext, next e = .closed) →
        (validCurr G Ei (I \ B₀) (mergeOn Ein nin next) ↔
         validCurr G Ein (H \ B₀) nin ∧ validCurr G Eext (I \ H) next) := by
      intro nin next hnin hnext
      obtain ⟨hdin, hdext⟩ := hdeg_split nin next hnin hnext
      have hsupp_Ei : ∀ e ∉ Ei, mergeOn Ein nin next e = .closed := fun e he =>
        hsupp_n nin next hnin hnext e (fun h => he ((Finset.union_subset hEin_sub hEext_sub) h))
      constructor
      · intro hval
        refine ⟨⟨hnin, fun x hx => ?_⟩, ⟨hnext, fun x hx => ?_⟩⟩
        · have hxH := (Finset.mem_sdiff.mp hx).1
          rw [← hdin x hxH]
          exact hval.2 x (Finset.mem_sdiff.mpr ⟨hHI hxH, (Finset.mem_sdiff.mp hx).2⟩)
        · have hxnotH := (Finset.mem_sdiff.mp hx).2
          rw [← hdext x hxnotH]
          exact hval.2 x (Finset.mem_sdiff.mpr
            ⟨(Finset.mem_sdiff.mp hx).1, fun hxB₀ => hxnotH (hBH (hB₀ hxB₀))⟩)
      · rintro ⟨hvin, hvext⟩
        refine ⟨hsupp_Ei, fun x hx => ?_⟩
        by_cases hxH : x ∈ H
        · rw [hdin x hxH]; exact hvin.2 x (Finset.mem_sdiff.mpr ⟨hxH, (Finset.mem_sdiff.mp hx).2⟩)
        · rw [hdext x hxH]; exact hvext.2 x (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, hxH⟩)
    -- Reachability equivalence: `H_of n₁ n₂ = H ↔ ∀ x ∈ I \ H, ∃ w ∈ L, connectedIn Eext n₁_ext n₂_ext x w`.
    have hreach_stay : ∀ x y : V, G.connectedIn Ei n₁ n₂ x y → (x ∈ H ↔ y ∈ H) := by
      intro x y hxy
      induction hxy with
      | refl => exact Iff.rfl
      | @tail b c _ hadj ih =>
        obtain ⟨e, heEi, hopen, hend⟩ := hadj
        have heU : e ∈ Ein ∪ Eext := by
          by_contra henot
          have h1c := hsupp_n n₁_in n₁_ext h1in h1ext e henot
          have h2c := hsupp_n n₂_in n₂_ext h2in h2ext e henot
          rcases hopen with h | h
          · dsimp only [n₁] at h; rw [h1c] at h; simp [EdgeState.isOpen] at h
          · dsimp only [n₂] at h; rw [h2c] at h; simp [EdgeState.isOpen] at h
        have hbc : b ∈ H ↔ c ∈ H := by
          rcases Finset.mem_union.mp heU with h | h
          · have hu := (Finset.mem_filter.mp h).2.1
            have hv := (Finset.mem_filter.mp h).2.2
            rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hu, hv]
          · have hu := (Finset.mem_filter.mp h).2.1
            have hv := (Finset.mem_filter.mp h).2.2
            rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hu, hv]
        exact ih.trans hbc
    have hconn_ext_iff : ∀ x y : V, x ∉ H →
        (G.connectedIn Ei n₁ n₂ x y ↔ G.connectedIn Eext n₁_ext n₂_ext x y) := by
      intro x y hxnotH
      constructor
      · intro hxy
        induction hxy with
        | refl => exact Relation.ReflTransGen.refl
        | @tail b c hxb hadj ih =>
          have hbnotH : b ∉ H := fun hbH => hxnotH ((hreach_stay x b hxb).mpr hbH)
          obtain ⟨e, heEi, hopen, hend⟩ := hadj
          have heU : e ∈ Ein ∪ Eext := by
            by_contra henot
            have h1c := hsupp_n n₁_in n₁_ext h1in h1ext e henot
            have h2c := hsupp_n n₂_in n₂_ext h2in h2ext e henot
            rcases hopen with h | h
            · dsimp only [n₁] at h; rw [h1c] at h; simp [EdgeState.isOpen] at h
            · dsimp only [n₂] at h; rw [h2c] at h; simp [EdgeState.isOpen] at h
          have heEext : e ∈ Eext := by
            rcases Finset.mem_union.mp heU with heIn | heEx
            · exfalso; rcases hend with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · exact hbnotH (Finset.mem_filter.mp heIn).2.1
              · exact hbnotH (Finset.mem_filter.mp heIn).2.2
            · exact heEx
          have henotIn : e ∉ Ein := Finset.disjoint_right.mp hdisjE heEext
          have hopen' : (n₁_ext e).isOpen = true ∨ (n₂_ext e).isOpen = true := by
            simpa [n₁, n₂, mergeOn, henotIn] using hopen
          exact Relation.ReflTransGen.tail ih ⟨e, heEext, hopen', hend⟩
      · intro hxy
        induction hxy with
        | refl => exact Relation.ReflTransGen.refl
        | @tail b c _ hadj ih =>
          obtain ⟨e, heEext, hopen, hend⟩ := hadj
          have henotIn : e ∉ Ein := Finset.disjoint_right.mp hdisjE heEext
          have hopen' : (n₁ e).isOpen = true ∨ (n₂ e).isOpen = true := by
            simpa [n₁, n₂, mergeOn, henotIn] using hopen
          exact Relation.ReflTransGen.tail ih ⟨e, hEext_sub heEext, hopen', hend⟩
    have hH_iff : H_of n₁ n₂ = H ↔ ∀ x ∈ I \ H, ∃ w ∈ L, G.connectedIn Eext n₁_ext n₂_ext x w := by
      constructor
      · intro hHeq x hx
        have hxI := (Finset.mem_sdiff.mp hx).1
        have hxnotH := (Finset.mem_sdiff.mp hx).2
        have hxC : x ∈ C_of n₁ n₂ := by
          by_contra hnotC
          have : x ∈ H_of n₁ n₂ := Finset.mem_sdiff.mpr ⟨hxI, hnotC⟩
          rw [hHeq] at this; exact hxnotH this
        obtain ⟨w, hwL, hxw⟩ := (Finset.mem_filter.mp hxC).2
        exact ⟨w, hwL, (hconn_ext_iff x w hxnotH).mp hxw⟩
      · intro hall
        ext x
        constructor
        · intro hx
          have hxI := (Finset.mem_sdiff.mp hx).1
          have hxnotC := (Finset.mem_sdiff.mp hx).2
          by_contra hxnotH
          obtain ⟨w, hwL, hxw⟩ := hall x (Finset.mem_sdiff.mpr ⟨hxI, hxnotH⟩)
          exact hxnotC (Finset.mem_filter.mpr ⟨hxI, w, hwL, (hconn_ext_iff x w hxnotH).mpr hxw⟩)
        · intro hxH
          refine Finset.mem_sdiff.mpr ⟨hHI hxH, fun hxC => ?_⟩
          obtain ⟨w, hwL, hxw⟩ := (Finset.mem_filter.mp hxC).2
          have hwH : w ∈ H := (hreach_stay x w hxw).mp hxH
          exact (Finset.mem_sdiff.mp (hHI hwH)).2 hwL
    have hwt_split : ∀ (nin next : CurrentConfig E),
        (∀ e ∉ Ein, nin e = .closed) → (∀ e ∉ Eext, next e = .closed) →
        G.currWeight Ei (mergeOn Ein nin next) =
          G.currWeight Ein nin * G.currWeight Eext next := by
      intro nin next hnin hnext
      have hEi_eq : Ei = (Ein ∪ Eext) ∪ (Ei \ (Ein ∪ Eext)) :=
        (Finset.union_sdiff_of_subset (Finset.union_subset hEin_sub hEext_sub)).symm
      conv_lhs => rw [hEi_eq, G.currWeight_union_disjoint Finset.disjoint_sdiff,
        G.currWeight_union_disjoint hdisjE]
      have h1 : G.currWeight Ein (mergeOn Ein nin next) = G.currWeight Ein nin :=
        G.currWeight_congr Ein fun e he => by simp [mergeOn, he]
      have h2 : G.currWeight Eext (mergeOn Ein nin next) = G.currWeight Eext next :=
        G.currWeight_congr Eext fun e he => by
          have : e ∉ Ein := Finset.disjoint_right.mp hdisjE he
          simp [mergeOn, this]
      have h3 : G.currWeight (Ei \ (Ein ∪ Eext)) (mergeOn Ein nin next) = 1 := by
        unfold EdgeGraph.currWeight
        refine Finset.prod_eq_one fun e he => ?_
        rw [hsupp_n nin next hnin hnext e (Finset.mem_sdiff.mp he).2]; rfl
      rw [h1, h2, h3, mul_one]
    have hcond_iff :
        (validCurr G Ei (I \ B₀) n₁ ∧ validCurr G Ei (I \ B₀) n₂ ∧ H_of n₁ n₂ = H) ↔
        ((validCurr G Eext (I \ H) n₁_ext ∧ validCurr G Eext (I \ H) n₂_ext ∧
          (∀ x ∈ I \ H, ∃ w ∈ L, G.connectedIn Eext n₁_ext n₂_ext x w)) ∧
         validCurr G Ein (H \ B₀) n₁_in ∧ validCurr G Ein (H \ B₀) n₂_in) := by
      rw [hvalid_iff n₁_in n₁_ext h1in h1ext, hvalid_iff n₂_in n₂_ext h2in h2ext, hH_iff]
      tauto
    by_cases hfull : (validCurr G Eext (I \ H) n₁_ext ∧ validCurr G Eext (I \ H) n₂_ext ∧
        (∀ x ∈ I \ H, ∃ w ∈ L, G.connectedIn Eext n₁_ext n₂_ext x w)) ∧
        validCurr G Ein (H \ B₀) n₁_in ∧ validCurr G Ein (H \ B₀) n₂_in
    · rw [if_pos (hcond_iff.mpr hfull), if_pos hfull.1, if_pos hfull.2.1, if_pos hfull.2.2,
          hwt_split n₁_in n₁_ext h1in h1ext, hwt_split n₂_in n₂_ext h2in h2ext]
      ring
    · rw [if_neg (fun h => hfull (hcond_iff.mp h))]
      by_cases ha : validCurr G Eext (I \ H) n₁_ext ∧ validCurr G Eext (I \ H) n₂_ext ∧
          (∀ x ∈ I \ H, ∃ w ∈ L, G.connectedIn Eext n₁_ext n₂_ext x w)
      · by_cases hb : validCurr G Ein (H \ B₀) n₁_in
        · have hc : ¬ validCurr G Ein (H \ B₀) n₂_in := fun hc => hfull ⟨ha, hb, hc⟩
          rw [if_pos ha, if_pos hb, if_neg hc, mul_zero, mul_zero]
        · rw [if_pos ha, if_neg hb, zero_mul, mul_zero]
      · rw [if_neg ha, zero_mul]
  -- Now evaluate the factored sum!
  have hrhs_in : (∑ n_in : CurrentConfig E,
      if validCurr G Ein (H \ B₀) n_in then G.currWeight Ein n_in else 0) =
      (2 : ℝ) ^ (-((H \ B₀).card : ℤ)) * G.partFnOn Ein (H \ B₀) (fun _ => true) := by
    rw [G.partFnOn_eq_sum_curr Ein (H \ B₀) (fun _ => true)]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hext1 : extSign G (H \ B₀) Ein n (fun _ => true) = 1 :=
      Finset.prod_eq_one fun _ _ => by simp [spin]
    rw [hext1, mul_one]
  calc (∑ n₁_in : CurrentConfig E, ∑ n₁_ext : CurrentConfig E,
        if (∀ e ∉ Ein, n₁_in e = .closed) ∧ (∀ e ∉ Eext, n₁_ext e = .closed) then
          ∑ n₂_in : CurrentConfig E, ∑ n₂_ext : CurrentConfig E,
            if (∀ e ∉ Ein, n₂_in e = .closed) ∧ (∀ e ∉ Eext, n₂_ext e = .closed) then
              (if validCurr G Ei (I \ B₀) (mergeOn Ein n₁_in n₁_ext) ∧
                  validCurr G Ei (I \ B₀) (mergeOn Ein n₂_in n₂_ext) ∧
                  H_of (mergeOn Ein n₁_in n₁_ext) (mergeOn Ein n₂_in n₂_ext) = H
               then G.currWeight Ei (mergeOn Ein n₁_in n₁_ext) *
                    G.currWeight Ei (mergeOn Ein n₂_in n₂_ext) else 0)
            else 0
        else 0)
      = ∑ n₁_in : CurrentConfig E, ∑ n₁_ext : CurrentConfig E,
        ∑ n₂_in : CurrentConfig E, ∑ n₂_ext : CurrentConfig E,
          (if validCurr G Eext (I \ H) n₁_ext ∧ validCurr G Eext (I \ H) n₂_ext ∧
              (∀ x ∈ I \ H, ∃ w ∈ L, G.connectedIn Eext n₁_ext n₂_ext x w)
           then G.currWeight Eext n₁_ext * G.currWeight Eext n₂_ext else 0) *
          ((if validCurr G Ein (H \ B₀) n₁_in then G.currWeight Ein n₁_in else 0) *
           (if validCurr G Ein (H \ B₀) n₂_in then G.currWeight Ein n₂_in else 0)) := by
        refine Finset.sum_congr rfl fun n₁_in _ => Finset.sum_congr rfl fun n₁_ext _ => ?_
        by_cases h1 : (∀ e ∉ Ein, n₁_in e = .closed) ∧ (∀ e ∉ Eext, n₁_ext e = .closed)
        · rw [if_pos h1]
          refine Finset.sum_congr rfl fun n₂_in _ => Finset.sum_congr rfl fun n₂_ext _ => ?_
          by_cases h2 : (∀ e ∉ Ein, n₂_in e = .closed) ∧ (∀ e ∉ Eext, n₂_ext e = .closed)
          · rw [if_pos h2]
            exact hfactor n₁_in n₁_ext n₂_in n₂_ext h1.1 h1.2 h2.1 h2.2
          · rw [if_neg h2]
            by_cases h2in : ∀ e ∉ Ein, n₂_in e = .closed
            · have h2ext : ¬ ∀ e ∉ Eext, n₂_ext e = .closed := fun h => h2 ⟨h2in, h⟩
              have hnot : ¬ validCurr G Eext (I \ H) n₂_ext := fun h => h2ext h.1
              simp [hnot]
            · have hnot : ¬ validCurr G Ein (H \ B₀) n₂_in := fun h => h2in h.1
              simp [hnot]
        · rw [if_neg h1]
          by_cases h1in : ∀ e ∉ Ein, n₁_in e = .closed
          · have h1ext : ¬ ∀ e ∉ Eext, n₁_ext e = .closed := fun h => h1 ⟨h1in, h⟩
            have hnot : ¬ validCurr G Eext (I \ H) n₁_ext := fun h => h1ext h.1
            simp [hnot]
          · have hnot : ¬ validCurr G Ein (H \ B₀) n₁_in := fun h => h1in h.1
            simp [hnot]
    _ = Ψ_extH G U L H *
          ((∑ n₁_in : CurrentConfig E,
              if validCurr G Ein (H \ B₀) n₁_in then G.currWeight Ein n₁_in else 0) *
           (∑ n₂_in : CurrentConfig E,
              if validCurr G Ein (H \ B₀) n₂_in then G.currWeight Ein n₂_in else 0)) := by
        unfold Ψ_extH; dsimp only [Ei, I, Eext]
        rw [Finset.sum_mul]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        -- Reorder the 4 finite sums cleanly:
        rw [Finset.sum_comm (s := Finset.univ)]
        refine Finset.sum_congr rfl fun n₁_ext _ => ?_
        have hsw1 : (∑ n₁_in : CurrentConfig E, ∑ n₂_in : CurrentConfig E, ∑ n₂_ext : CurrentConfig E,
            (if validCurr G Eext (I \ H) n₁_ext ∧ validCurr G Eext (I \ H) n₂_ext ∧
                (∀ x ∈ I \ H, ∃ w ∈ L, G.connectedIn Eext n₁_ext n₂_ext x w)
             then G.currWeight Eext n₁_ext * G.currWeight Eext n₂_ext else 0) *
            ((if validCurr G Ein (H \ B₀) n₁_in then G.currWeight Ein n₁_in else 0) *
             (if validCurr G Ein (H \ B₀) n₂_in then G.currWeight Ein n₂_in else 0))) =
            ∑ n₁_in : CurrentConfig E, ∑ n₂_ext : CurrentConfig E, ∑ n₂_in : CurrentConfig E,
            (if validCurr G Eext (I \ H) n₁_ext ∧ validCurr G Eext (I \ H) n₂_ext ∧
                (∀ x ∈ I \ H, ∃ w ∈ L, G.connectedIn Eext n₁_ext n₂_ext x w)
             then G.currWeight Eext n₁_ext * G.currWeight Eext n₂_ext else 0) *
            ((if validCurr G Ein (H \ B₀) n₁_in then G.currWeight Ein n₁_in else 0) *
             (if validCurr G Ein (H \ B₀) n₂_in then G.currWeight Ein n₂_in else 0)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hsw1, Finset.sum_comm]
    _ = Ψ_extH G U L H *
          ((2 : ℝ) ^ (-((H \ B₀).card : ℤ)) * G.partFnOn Ein (H \ B₀) (fun _ => true)) ^ 2 := by
        rw [hrhs_in, sq]

set_option maxHeartbeats 800000 in
/-- **Griffiths II ratio inequality (Step 3):**
for every `H` with `B ⊆ H ⊆ U \ L` (`B.Nonempty`),
`2 * partFnOn (E_in H) (H \ B) (+) / partFnOn (E_in H) H (+) ≤ (Z_pp + Z_pm) / Z_plus`. -/
private lemma partFnOn_const_B_ratio_le (G : EdgeGraph V E) {U L B H : Finset V}
    (hLU : L ⊆ U) (hB : B ⊆ U \ L) (hBne : B.Nonempty) (hBH : B ⊆ H) (hHI : H ⊆ U \ L) :
    let Ei := G.interiorEdges U L
    let I := U \ L
    let Ein := edgesInH G Ei H
    2 * G.partFnOn Ein (H \ B) (fun _ => true) / G.partFnOn Ein H (fun _ => true) ≤
      (G.partFnOn Ei (I \ B) (fun _ => true) +
       G.partFnOn Ei (I \ B) (fun x => if x ∈ B then true else false)) /
      G.partFnOn Ei I (fun _ => true) := by
  intro Ei I Ein
  -- Build couplings `J_of S` on `V' := ↥I ⊕ Unit` corresponding to any `S ⊆ Ei`.
  let J_of (S : Finset E) : (↥I ⊕ Unit) → (↥I ⊕ Unit) → ℝ := fun p q =>
    match p, q with
    | Sum.inl a, Sum.inl b =>
        ∑ e ∈ S, ((if G.u e = a.1 ∧ G.v e = b.1 then G.K e else 0) +
                  (if G.u e = b.1 ∧ G.v e = a.1 then G.K e else 0))
    | Sum.inl a, Sum.inr () =>
        ∑ e ∈ S, ((if G.u e = a.1 ∧ G.v e ∈ L then G.K e else 0) +
                  (if G.v e = a.1 ∧ G.u e ∈ L then G.K e else 0))
    | Sum.inr (), Sum.inl b =>
        ∑ e ∈ S, ((if G.u e = b.1 ∧ G.v e ∈ L then G.K e else 0) +
                  (if G.v e = b.1 ∧ G.u e ∈ L then G.K e else 0))
    | Sum.inr (), Sum.inr () => 0
  have hterm_nn : ∀ (P : Prop) [Decidable P] (K : ℝ), 0 ≤ K → 0 ≤ if P then K else 0 :=
    fun P _ K hK => by split_ifs; exact hK; exact le_rfl
  have hJ_nn : ∀ S p q, 0 ≤ J_of S p q := fun S p q => by
    rcases p with a | ⟨⟩ <;> rcases q with b | ⟨⟩
    · exact Finset.sum_nonneg fun e _ => add_nonneg (hterm_nn _ _ (G.K_nonneg e)) (hterm_nn _ _ (G.K_nonneg e))
    · exact Finset.sum_nonneg fun e _ => add_nonneg (hterm_nn _ _ (G.K_nonneg e)) (hterm_nn _ _ (G.K_nonneg e))
    · exact Finset.sum_nonneg fun e _ => add_nonneg (hterm_nn _ _ (G.K_nonneg e)) (hterm_nn _ _ (G.K_nonneg e))
    · exact le_rfl
  have hJ_le : ∀ p q, J_of Ein p q ≤ J_of Ei p q := fun p q => by
    rcases p with a | ⟨⟩ <;> rcases q with b | ⟨⟩
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ =>
        add_nonneg (hterm_nn _ _ (G.K_nonneg e)) (hterm_nn _ _ (G.K_nonneg e))
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ =>
        add_nonneg (hterm_nn _ _ (G.K_nonneg e)) (hterm_nn _ _ (G.K_nonneg e))
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ =>
        add_nonneg (hterm_nn _ _ (G.K_nonneg e)) (hterm_nn _ _ (G.K_nonneg e))
    · exact le_rfl
  -- Check `interaction (J_of S) 0 (Sum.elim σ (fun _ => b_g)) = G.hamOn S (...)` for any `S ⊆ Ei`!
  have hham_eq : ∀ (S : Finset E), S ⊆ Ei → ∀ (σ : ↥I → Bool) (b_g : Bool),
      interaction (J_of S) 0 (Sum.elim σ (fun _ => b_g)) =
      G.hamOn S (fun x => if hx : x ∈ I then σ ⟨x, hx⟩ else b_g) := by
    intro S hSEi σ b_g
    let τ : V → Bool := fun x => if hx : x ∈ I then σ ⟨x, hx⟩ else b_g
    unfold interaction EdgeGraph.hamOn EdgeGraph.edgeSpin
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_sum_type]
    simp_rw [Fintype.sum_sum_type]
    have hdef : (default : Unit) = () := rfl
    simp only [Fintype.sum_unique, hdef, Sum.elim_inl, Sum.elim_inr, J_of, zero_mul, add_zero]
    have hpair_single : ∀ (x y : V) (c : ℝ),
        (∑ a : ↥I, ∑ b : ↥I, (if x = a.1 ∧ y = b.1 then c else 0) * (spin (σ a) * spin (σ b))) =
        if hx : x ∈ I then if hy : y ∈ I then c * (spin (σ ⟨x, hx⟩) * spin (σ ⟨y, hy⟩)) else 0 else 0 := by
      intro x y c
      by_cases hx : x ∈ I
      · rw [dif_pos hx, Finset.sum_eq_single ⟨x, hx⟩]
        · by_cases hy : y ∈ I
          · rw [dif_pos hy, Finset.sum_eq_single ⟨y, hy⟩]
            · simp
            · intro b _ hb; rw [if_neg (fun h => hb (Subtype.ext h.2.symm)), zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [dif_neg hy]
            refine Finset.sum_eq_zero fun b _ => ?_
            rw [if_neg (by rintro ⟨_, h2⟩; exact hy (h2 ▸ b.2)), zero_mul]
        · intro a _ ha
          refine Finset.sum_eq_zero fun b _ => ?_
          rw [if_neg (by rintro ⟨h1, _⟩; exact ha (Subtype.ext h1.symm)), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dif_neg hx]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        rw [if_neg (by rintro ⟨h1, _⟩; exact hx (h1 ▸ a.2)), zero_mul]
    have hbdry_single : ∀ (x y : V) (c : ℝ),
        (∑ a : ↥I, (if x = a.1 ∧ y ∈ L then c else 0) * (spin (σ a) * spin b_g)) =
        if hx : x ∈ I then if y ∈ L then c * (spin (σ ⟨x, hx⟩) * spin b_g) else 0 else 0 := by
      intro x y c
      by_cases hx : x ∈ I
      · rw [dif_pos hx, Finset.sum_eq_single ⟨x, hx⟩]
        · by_cases hy : y ∈ L <;> simp [hy]
        · intro a _ ha; rw [if_neg (fun h => ha (Subtype.ext h.1.symm)), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dif_neg hx]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [if_neg (by rintro ⟨h1, _⟩; exact hx (h1 ▸ a.2)), zero_mul]
    have h1 : (∑ a : ↥I, ∑ b : ↥I,
        (∑ e ∈ S, ((if G.u e = a.1 ∧ G.v e = b.1 then G.K e else 0) +
                   (if G.u e = b.1 ∧ G.v e = a.1 then G.K e else 0))) * (spin (σ a) * spin (σ b))) =
        ∑ e ∈ S, if G.u e ∈ I ∧ G.v e ∈ I then 2 * (G.K e * (spin (τ (G.u e)) * spin (τ (G.v e)))) else 0 := by
      have hhalf : ∀ (u_fn v_fn : E → V),
          (∑ a : ↥I, ∑ b : ↥I, ∑ e ∈ S, (if u_fn e = a.1 ∧ v_fn e = b.1 then G.K e else 0) * (spin (σ a) * spin (σ b))) =
          ∑ e ∈ S, if hu : u_fn e ∈ I then if hv : v_fn e ∈ I then G.K e * (spin (σ ⟨u_fn e, hu⟩) * spin (σ ⟨v_fn e, hv⟩)) else 0 else 0 := by
        intro u_fn v_fn
        have hstep1 : (∑ a : ↥I, ∑ b : ↥I, ∑ e ∈ S, (if u_fn e = a.1 ∧ v_fn e = b.1 then G.K e else 0) * (spin (σ a) * spin (σ b))) =
            ∑ a : ↥I, ∑ e ∈ S, ∑ b : ↥I, (if u_fn e = a.1 ∧ v_fn e = b.1 then G.K e else 0) * (spin (σ a) * spin (σ b)) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
        rw [hstep1, Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ => hpair_single (u_fn e) (v_fn e) (G.K e)
      have hsplit : (∑ a : ↥I, ∑ b : ↥I,
          (∑ e ∈ S, ((if G.u e = a.1 ∧ G.v e = b.1 then G.K e else 0) +
                     (if G.u e = b.1 ∧ G.v e = a.1 then G.K e else 0))) * (spin (σ a) * spin (σ b))) =
          (∑ a : ↥I, ∑ b : ↥I, ∑ e ∈ S, (if G.u e = a.1 ∧ G.v e = b.1 then G.K e else 0) * (spin (σ a) * spin (σ b))) +
          (∑ a : ↥I, ∑ b : ↥I, ∑ e ∈ S, (if G.v e = a.1 ∧ G.u e = b.1 then G.K e else 0) * (spin (σ a) * spin (σ b))) := by
        simp_rw [Finset.sum_mul, add_mul, Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun e _ => by simp [and_comm]
      rw [hsplit, hhalf G.u G.v, hhalf G.v G.u, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hu : G.u e ∈ I <;> by_cases hv : G.v e ∈ I <;> simp [τ, hu, hv] <;> ring
    have h2 : (∑ a : ↥I,
        (∑ e ∈ S, ((if G.u e = a.1 ∧ G.v e ∈ L then G.K e else 0) +
                   (if G.v e = a.1 ∧ G.u e ∈ L then G.K e else 0))) * (spin (σ a) * spin b_g)) =
        ∑ e ∈ S, ((if G.u e ∈ I ∧ G.v e ∈ L then G.K e * (spin (τ (G.u e)) * spin (τ (G.v e))) else 0) +
                  (if G.v e ∈ I ∧ G.u e ∈ L then G.K e * (spin (τ (G.u e)) * spin (τ (G.v e))) else 0)) := by
      simp_rw [Finset.sum_mul, add_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_add_distrib, hbdry_single (G.u e) (G.v e) (G.K e), hbdry_single (G.v e) (G.u e) (G.K e)]
      congr 1
      · by_cases hu : G.u e ∈ I <;> by_cases hv : G.v e ∈ L
        · have hvI : G.v e ∉ I := fun h => (Finset.mem_sdiff.mp h).2 hv
          simp [τ, hu, hv, hvI]
        · simp [hu, hv]
        · simp [hu, hv]
        · simp [hu, hv]
      · by_cases hv : G.v e ∈ I <;> by_cases hu : G.u e ∈ L
        · have huI : G.u e ∉ I := fun h => (Finset.mem_sdiff.mp h).2 hu
          rw [dif_pos hv, if_pos hu, if_pos ⟨hv, hu⟩]
          dsimp only [τ]; rw [dif_neg huI, dif_pos hv]; ring
        · simp [hv, hu]
        · simp [hv, hu]
        · simp [hv, hu]
    have h3 : (∑ b : ↥I,
        (∑ e ∈ S, ((if G.u e = b.1 ∧ G.v e ∈ L then G.K e else 0) +
                   (if G.v e = b.1 ∧ G.u e ∈ L then G.K e else 0))) * (spin b_g * spin (σ b))) =
        ∑ e ∈ S, ((if G.u e ∈ I ∧ G.v e ∈ L then G.K e * (spin (τ (G.u e)) * spin (τ (G.v e))) else 0) +
                  (if G.v e ∈ I ∧ G.u e ∈ L then G.K e * (spin (τ (G.u e)) * spin (τ (G.v e))) else 0)) := by
      have heq : (∑ b : ↥I,
          (∑ e ∈ S, ((if G.u e = b.1 ∧ G.v e ∈ L then G.K e else 0) +
                     (if G.v e = b.1 ∧ G.u e ∈ L then G.K e else 0))) * (spin b_g * spin (σ b))) =
          ∑ a : ↥I,
          (∑ e ∈ S, ((if G.u e = a.1 ∧ G.v e ∈ L then G.K e else 0) +
                     (if G.v e = a.1 ∧ G.u e ∈ L then G.K e else 0))) * (spin (σ a) * spin b_g) :=
        Finset.sum_congr rfl fun a _ => by ring
      rw [heq, h2]
    rw [Finset.sum_add_distrib, h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have heEi := hSEi he
    have hecond := (Finset.mem_filter.mp heEi).2
    have huU : G.u e ∈ U := hecond.1
    have hvU : G.v e ∈ U := hecond.2.1
    have hnotbothL : G.u e ∉ L ∨ G.v e ∉ L := hecond.2.2
    by_cases huL : G.u e ∈ L
    · have hvnotL : G.v e ∉ L := hnotbothL.resolve_left (not_not.mpr huL)
      have hvI : G.v e ∈ I := Finset.mem_sdiff.mpr ⟨hvU, hvnotL⟩
      have huI : G.u e ∉ I := fun h => (Finset.mem_sdiff.mp h).2 huL
      simp only [huI, hvI, huL, hvnotL, and_true, and_false, ite_true, ite_false,
        dite_true, dite_false, zero_add]
      dsimp only [τ]; rw [dif_neg huI, dif_pos hvI]; ring
    · have huI : G.u e ∈ I := Finset.mem_sdiff.mpr ⟨huU, huL⟩
      by_cases hvL : G.v e ∈ L
      · have hvI : G.v e ∉ I := fun h => (Finset.mem_sdiff.mp h).2 hvL
        simp only [huI, hvI, huL, hvL, and_true, and_false, ite_true, ite_false,
          dite_true, dite_false, add_zero, zero_add]
        dsimp only [τ]; rw [dif_pos huI, dif_neg hvI]; ring
      · have hvI : G.v e ∈ I := Finset.mem_sdiff.mpr ⟨hvU, hvL⟩
        simp only [huI, hvI, huL, hvL, and_true, and_false, ite_true, ite_false,
          dite_true, dite_false, add_zero]
        dsimp only [τ]; rw [dif_pos huI, dif_pos hvI]; ring
  -- Define the `σ|_{B} = const` indicator as a nonnegative linear combination of `spinProd`s.
  obtain ⟨b₀, hb₀B⟩ := hBne
  let B_in : Finset ↥I := Finset.univ.filter fun a : ↥I => a.1 ∈ B
  let b₀_in : ↥I := ⟨b₀, hB hb₀B⟩
  let B_rest : Finset ↥I := B_in.erase b₀_in
  let e_S (S : Finset ↥I) : (↥I ⊕ Unit) → ℕ := fun p =>
    match p with
    | Sum.inl a => (if a = b₀_in then S.card else 0) + (if a ∈ S then 1 else 0)
    | Sum.inr () => 0
  let indB (τ : (↥I ⊕ Unit) → Bool) : ℝ :=
    if (∀ a ∈ B_in, τ (Sum.inl a) = true) ∨ (∀ a ∈ B_in, τ (Sum.inl a) = false)
    then 1 else 0
  have hindB_eq : ∀ τ : (↥I ⊕ Unit) → Bool,
      indB τ = (2 : ℝ) ^ (-(B_rest.card : ℤ)) * ∑ S ∈ B_rest.powerset, spinProd (e_S S) τ := by
    intro τ
    have hprod_expand :
        (∏ a ∈ B_rest, ((1 : ℝ) + spin (τ (Sum.inl b₀_in)) * spin (τ (Sum.inl a)))) =
        ∑ S ∈ B_rest.powerset, spinProd (e_S S) τ := by
      rw [Finset.prod_one_add]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hb₀_notS : b₀_in ∉ S := fun h =>
        (Finset.mem_erase.mp (Finset.mem_powerset.mp hS h)).1 rfl
      unfold spinProd
      rw [Fintype.prod_sum_type]
      have hunit : (∏ x : Unit, spin (τ (Sum.inr x)) ^ e_S S (Sum.inr x)) = 1 :=
        Finset.prod_eq_one fun x _ => by rcases x with ⟨⟩; simp [e_S]
      rw [hunit, mul_one]
      simp only [e_S]
      have hsplit : (∏ a : ↥I, spin (τ (Sum.inl a)) ^ ((if a = b₀_in then S.card else 0) + (if a ∈ S then 1 else 0))) =
          (∏ a : ↥I, spin (τ (Sum.inl a)) ^ (if a = b₀_in then S.card else 0)) *
          (∏ a : ↥I, spin (τ (Sum.inl a)) ^ (if a ∈ S then 1 else 0)) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun a _ => pow_add _ _ _
      rw [hsplit]
      have hfirst : (∏ a : ↥I, spin (τ (Sum.inl a)) ^ (if a = b₀_in then S.card else 0)) =
          spin (τ (Sum.inl b₀_in)) ^ S.card := by
        rw [Finset.prod_eq_single b₀_in]
        · simp
        · intro a _ ha; simp [ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsecond : (∏ a : ↥I, spin (τ (Sum.inl a)) ^ (if a ∈ S then 1 else 0)) =
          ∏ a ∈ S, spin (τ (Sum.inl a)) := by
        rw [← Finset.prod_subset (Finset.subset_univ S)]
        · exact Finset.prod_congr rfl fun a ha => by simp [ha]
        · intro a _ ha; simp [ha]
      rw [hfirst, hsecond, Finset.prod_mul_distrib, Finset.prod_const]
    rw [← hprod_expand]
    dsimp only [indB]
    by_cases hconst : (∀ a ∈ B_in, τ (Sum.inl a) = true) ∨ (∀ a ∈ B_in, τ (Sum.inl a) = false)
    · rw [if_pos hconst]
      have hfac : ∀ a ∈ B_rest, (1 : ℝ) + spin (τ (Sum.inl b₀_in)) * spin (τ (Sum.inl a)) = 2 := by
        intro a ha
        have haB : a ∈ B_in := (Finset.mem_erase.mp ha).2
        have hb₀Bin : b₀_in ∈ B_in := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₀B⟩
        rcases hconst with ht | hf
        · rw [ht b₀_in hb₀Bin, ht a haB]; norm_num [spin]
        · rw [hf b₀_in hb₀Bin, hf a haB]; norm_num [spin]
      rw [Finset.prod_congr rfl hfac, Finset.prod_const, zpow_neg_nat_mul_pow]
    · rw [if_neg hconst]
      have hex : ∃ a ∈ B_rest, τ (Sum.inl a) ≠ τ (Sum.inl b₀_in) := by
        by_contra hall; push Not at hall
        apply hconst
        cases h0 : τ (Sum.inl b₀_in)
        · right; intro a ha
          by_cases heq : a = b₀_in
          · exact heq ▸ h0
          · rw [hall a (Finset.mem_erase.mpr ⟨heq, ha⟩), h0]
        · left; intro a ha
          by_cases heq : a = b₀_in
          · exact heq ▸ h0
          · rw [hall a (Finset.mem_erase.mpr ⟨heq, ha⟩), h0]
      obtain ⟨a₀, ha₀, hne⟩ := hex
      have hzero : (∏ a ∈ B_rest, ((1 : ℝ) + spin (τ (Sum.inl b₀_in)) * spin (τ (Sum.inl a)))) = 0 := by
        refine Finset.prod_eq_zero ha₀ ?_
        cases h1 : τ (Sum.inl b₀_in) <;> cases h2 : τ (Sum.inl a₀)
        · exact absurd (h2.trans h1.symm) hne
        · norm_num [spin]
        · norm_num [spin]
        · exact absurd (h2.trans h1.symm) hne
      rw [hzero, mul_zero]
  -- Apply Griffiths II (`gibbsMean_spinProd_mono`) termwise to `indB`!
  have hgriff : gibbsMean (J_of Ein) 0 indB ≤ gibbsMean (J_of Ei) 0 indB := by
    have hlin : ∀ (J : (↥I ⊕ Unit) → (↥I ⊕ Unit) → ℝ),
        gibbsMean J 0 indB =
        (2 : ℝ) ^ (-(B_rest.card : ℤ)) * ∑ S ∈ B_rest.powerset, gibbsMean J 0 (spinProd (e_S S)) := by
      intro J
      unfold gibbsMean
      simp_rw [hindB_eq, mul_left_comm (weight J 0 _), ← Finset.mul_sum, Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.mul_sum, mul_div_assoc]
    rw [hlin, hlin]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S _ => ?_) (by positivity)
    exact gibbsMean_spinProd_mono (J_of Ein) (J_of Ei) (hJ_nn Ein) hJ_le 0 0
      (fun _ => le_rfl) (fun _ => le_rfl) (e_S S)
  -- Helper: global spin-flip symmetry on `(J_of S, 0)` (holds for any `S`).
  have hwt_flip : ∀ (S : Finset E) (τ : (↥I ⊕ Unit) → Bool),
      weight (J_of S) 0 (fun p => !τ p) = weight (J_of S) 0 τ := fun S τ => by
    have h := weight_flip (J_of S) (fun _ => (0 : ℝ)) τ
    have h0 : (fun _ : ↥I ⊕ Unit => -(0 : ℝ)) = (0 : (↥I ⊕ Unit) → ℝ) := funext fun _ => by norm_num
    rwa [h0] at h
  -- Evaluate RHS: `gibbsMean (J_of Ei) 0 indB = (Z_pp + Z_pm) / Z_plus`.
  have hrhs_eval : gibbsMean (J_of Ei) 0 indB =
      (G.partFnOn Ei (I \ B) (fun _ => true) +
       G.partFnOn Ei (I \ B) (fun x => if x ∈ B then true else false)) /
      G.partFnOn Ei I (fun _ => true) := by
    let eqv_g : ((↥I ⊕ Unit) → Bool) ≃ ((↥I → Bool) × Bool) :=
      { toFun := fun τ => (fun a => τ (Sum.inl a), τ (Sum.inr ()))
        invFun := fun p => Sum.elim p.1 (fun _ => p.2)
        left_inv := fun τ => funext fun x => by rcases x with a | ⟨⟩ <;> rfl
        right_inv := fun p => Prod.ext rfl rfl }
    have hden : partitionFn (J_of Ei) 0 = 2 * G.partFnOn Ei I (fun _ => true) := by
      unfold partitionFn EdgeGraph.partFnOn
      rw [← Equiv.sum_comp eqv_g.symm, Fintype.sum_prod_type]
      have hflip_b : ∀ σ : ↥I → Bool,
          weight (J_of Ei) 0 (eqv_g.symm (σ, false)) =
          weight (J_of Ei) 0 (eqv_g.symm (fun a => !σ a, true)) := fun σ => by
        rw [← hwt_flip Ei (eqv_g.symm (σ, false))]
        congr 1; funext p; rcases p with a | ⟨⟩ <;> rfl
      have htrue : (∑ σ : ↥I → Bool, weight (J_of Ei) 0 (eqv_g.symm (σ, true))) =
          ∑ σ : ↥I → Bool, Real.exp (G.hamOn Ei (fun x => if hx : x ∈ I then σ ⟨x, hx⟩ else true)) :=
        Finset.sum_congr rfl fun σ _ => by
          change Real.exp (interaction (J_of Ei) 0 (Sum.elim σ (fun _ => true))) = _
          rw [hham_eq Ei (Finset.Subset.refl Ei) σ true]
      have hfalse : (∑ σ : ↥I → Bool, weight (J_of Ei) 0 (eqv_g.symm (σ, false))) =
          ∑ σ : ↥I → Bool, weight (J_of Ei) 0 (eqv_g.symm (σ, true)) := by
        simp_rw [hflip_b]
        let invσ : Function.Involutive (fun (σ : ↥I → Bool) a => !σ a) := fun σ => funext fun a => by simp
        exact Equiv.sum_comp invσ.toPerm (fun σ => weight (J_of Ei) 0 (eqv_g.symm (σ, true)))
      have hsplit_bool : (∑ σ : ↥I → Bool, ∑ b : Bool, weight (J_of Ei) 0 (eqv_g.symm (σ, b))) =
          (∑ σ : ↥I → Bool, weight (J_of Ei) 0 (eqv_g.symm (σ, false))) +
          (∑ σ : ↥I → Bool, weight (J_of Ei) 0 (eqv_g.symm (σ, true))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun σ _ => by rw [Fintype.sum_bool, add_comm]
      rw [hsplit_bool, hfalse, htrue]; ring
    have hnum : (∑ τ : (↥I ⊕ Unit) → Bool, weight (J_of Ei) 0 τ * indB τ) =
        2 * (G.partFnOn Ei (I \ B) (fun _ => true) +
             G.partFnOn Ei (I \ B) (fun x => if x ∈ B then true else false)) := by
      have hdisj_tf : ∀ τ : (↥I ⊕ Unit) → Bool,
          ¬ ((∀ a ∈ B_in, τ (Sum.inl a) = true) ∧ (∀ a ∈ B_in, τ (Sum.inl a) = false)) := by
        intro τ ⟨ht, hf⟩
        have hb₀Bin : b₀_in ∈ B_in := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₀B⟩
        have h1 := ht b₀_in hb₀Bin; have h2 := hf b₀_in hb₀Bin
        rw [h1] at h2; cases h2
      have hind_split : ∀ τ : (↥I ⊕ Unit) → Bool,
          weight (J_of Ei) 0 τ * indB τ =
          (if ∀ a ∈ B_in, τ (Sum.inl a) = true then weight (J_of Ei) 0 τ else 0) +
          (if ∀ a ∈ B_in, τ (Sum.inl a) = false then weight (J_of Ei) 0 τ else 0) := by
        intro τ; dsimp only [indB]
        by_cases ht : ∀ a ∈ B_in, τ (Sum.inl a) = true
        · have hf : ¬ ∀ a ∈ B_in, τ (Sum.inl a) = false := fun h => hdisj_tf τ ⟨ht, h⟩
          rw [if_pos (Or.inl ht), if_pos ht, if_neg hf, mul_one, add_zero]
        · by_cases hf : ∀ a ∈ B_in, τ (Sum.inl a) = false
          · rw [if_pos (Or.inr hf), if_neg ht, if_pos hf, mul_one, zero_add]
          · rw [if_neg (by rintro (h | h); exact ht h; exact hf h), if_neg ht, if_neg hf,
              mul_zero, add_zero]
      simp_rw [hind_split, Finset.sum_add_distrib]
      have hflip_eq : (∑ τ : (↥I ⊕ Unit) → Bool, if ∀ a ∈ B_in, τ (Sum.inl a) = false then weight (J_of Ei) 0 τ else 0) =
          ∑ τ : (↥I ⊕ Unit) → Bool, if ∀ a ∈ B_in, τ (Sum.inl a) = true then weight (J_of Ei) 0 τ else 0 := by
        let flipτ : ((↥I ⊕ Unit) → Bool) → ((↥I ⊕ Unit) → Bool) := fun τ p => !τ p
        have invτ : Function.Involutive flipτ := fun τ => funext fun p => by simp [flipτ]
        rw [← Equiv.sum_comp invτ.toPerm]
        refine Finset.sum_congr rfl fun τ _ => ?_
        have happ : (Function.Involutive.toPerm flipτ invτ) τ = flipτ τ := rfl
        rw [happ]
        dsimp only [flipτ]
        rw [hwt_flip Ei τ]
        have hiff : (∀ a ∈ B_in, (!τ (Sum.inl a)) = false) ↔ (∀ a ∈ B_in, τ (Sum.inl a) = true) :=
          forall₂_congr fun a _ => by cases τ (Sum.inl a) <;> simp
        exact if_congr hiff rfl rfl
      rw [hflip_eq, ← two_mul]
      congr 1
      rw [← Equiv.sum_comp eqv_g.symm, Fintype.sum_prod_type]
      have hsplit_b : (∑ σ : ↥I → Bool, ∑ b : Bool,
          if ∀ a ∈ B_in, eqv_g.symm (σ, b) (Sum.inl a) = true then weight (J_of Ei) 0 (eqv_g.symm (σ, b)) else 0) =
          (∑ σ : ↥I → Bool, if ∀ a ∈ B_in, σ a = true then weight (J_of Ei) 0 (eqv_g.symm (σ, true)) else 0) +
          (∑ σ : ↥I → Bool, if ∀ a ∈ B_in, σ a = true then weight (J_of Ei) 0 (eqv_g.symm (σ, false)) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Fintype.sum_bool]
        rfl
      rw [hsplit_b]
      -- Identify each half with `G.partFnOn Ei (I \ B) σ_pp` and `σ_pm`!
      have heval_b : ∀ (b_g : Bool) (σ_ext : V → Bool),
          (∀ x ∈ B, σ_ext x = true) → (∀ x, x ∉ I → σ_ext x = b_g) →
          (∑ σ : ↥I → Bool, if ∀ a ∈ B_in, σ a = true then weight (J_of Ei) 0 (eqv_g.symm (σ, b_g)) else 0) =
          G.partFnOn Ei (I \ B) σ_ext := by
        intro b_g σ_ext hσB hσout
        unfold EdgeGraph.partFnOn
        rw [← Finset.sum_filter]
        let lift : (↥(I \ B) → Bool) → (↥I → Bool) := fun ξ a =>
          if ha : a.1 ∈ I \ B then ξ ⟨a.1, ha⟩ else true
        refine (Finset.sum_bij (fun ξ _ => lift ξ)
          (fun ξ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha => by
            have haB : a.1 ∈ B := (Finset.mem_filter.mp ha).2
            have haNot : a.1 ∉ I \ B := fun h => (Finset.mem_sdiff.mp h).2 haB
            exact dif_neg haNot⟩)
          (fun ξ₁ _ ξ₂ _ h => funext fun ⟨x, hx⟩ => by
            have hxI : x ∈ I := (Finset.mem_sdiff.mp hx).1
            have h1 := congrFun h ⟨x, hxI⟩
            dsimp only [lift] at h1
            rw [dif_pos hx, dif_pos hx] at h1
            exact h1)
          (fun σ hσ => ⟨fun x => σ ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩, Finset.mem_univ _, funext fun a => by
            dsimp only [lift]
            by_cases ha : a.1 ∈ I \ B
            · rw [dif_pos ha]
            · rw [dif_neg ha]
              have haB : a.1 ∈ B := by
                by_contra hnotB; exact ha (Finset.mem_sdiff.mpr ⟨a.2, hnotB⟩)
              exact ((Finset.mem_filter.mp hσ).2 a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, haB⟩)).symm⟩)
          (fun ξ _ => ?_)).symm
        change Real.exp (G.hamOn Ei _) = Real.exp (interaction (J_of Ei) 0 (Sum.elim (lift ξ) (fun _ => b_g)))
        rw [hham_eq Ei (Finset.Subset.refl Ei) (lift ξ) b_g]
        congr 2; funext x
        by_cases hxIB : x ∈ I \ B
        · have hxI : x ∈ I := (Finset.mem_sdiff.mp hxIB).1
          rw [dif_pos hxIB, dif_pos hxI]; dsimp only [lift]; rw [dif_pos hxIB]
        · rw [dif_neg hxIB]
          by_cases hxI : x ∈ I
          · have hxB : x ∈ B := by by_contra h; exact hxIB (Finset.mem_sdiff.mpr ⟨hxI, h⟩)
            rw [dif_pos hxI, hσB x hxB]; dsimp only [lift]; rw [dif_neg hxIB]
          · rw [dif_neg hxI, hσout x hxI]
      congr 1
      · exact heval_b true (fun _ => true) (fun _ _ => rfl) (fun _ _ => rfl)
      · exact heval_b false (fun x => if x ∈ B then true else false)
          (fun x hx => if_pos hx)
          (fun x hx => if_neg (fun hxB => hx (hB hxB)))
    unfold gibbsMean
    rw [hnum, hden, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  -- Evaluate LHS: `gibbsMean (J_of Ein) 0 indB = 2 * partFnOn Ein (H \ B) (+) / partFnOn Ein H (+)`.
  have hlhs_eval : gibbsMean (J_of Ein) 0 indB =
      2 * G.partFnOn Ein (H \ B) (fun _ => true) / G.partFnOn Ein H (fun _ => true) := by
    -- In `J_of Ein`, spins outside `H` (both `I \ H` and `Unit`) do not appear in `hamOn Ein`!
    let eqv_H : ((↥I ⊕ Unit) → Bool) ≃ ((↥H → Bool) × ({p : ↥I ⊕ Unit // ∀ h : ↥H, p ≠ Sum.inl ⟨h.1, hHI h.2⟩} → Bool)) :=
      { toFun := fun τ => (fun h => τ (Sum.inl ⟨h.1, hHI h.2⟩), fun q => τ q.1)
        invFun := fun pair p =>
          match p with
          | Sum.inl a => if ha : a.1 ∈ H then pair.1 ⟨a.1, ha⟩ else pair.2 ⟨Sum.inl a, fun h heq => by
              cases heq; exact ha h.2⟩
          | Sum.inr () => pair.2 ⟨Sum.inr (), fun _ h => by cases h⟩
        left_inv := fun τ => funext fun p => by
          rcases p with a | ⟨⟩
          · by_cases ha : a.1 ∈ H <;> simp [ha]
          · rfl
        right_inv := fun pair => Prod.ext
          (funext fun h => by simp [h.2])
          (funext fun ⟨p, hp⟩ => by
            rcases p with a | ⟨⟩
            · have ha : a.1 ∉ H := fun h => hp ⟨a.1, h⟩ (by rfl)
              simp [ha]
            · rfl) }
    have hwt_Ein : ∀ (σ_H : ↥H → Bool) (ξ_out : {p : ↥I ⊕ Unit // ∀ h : ↥H, p ≠ Sum.inl ⟨h.1, hHI h.2⟩} → Bool),
        weight (J_of Ein) 0 (eqv_H.symm (σ_H, ξ_out)) =
        Real.exp (G.hamOn Ein (fun x => if hx : x ∈ H then σ_H ⟨x, hx⟩ else true)) := by
      intro σ_H ξ_out
      have hτ_eq : eqv_H.symm (σ_H, ξ_out) =
          Sum.elim (fun a => eqv_H.symm (σ_H, ξ_out) (Sum.inl a))
            (fun _ => eqv_H.symm (σ_H, ξ_out) (Sum.inr ())) :=
        funext fun p => by rcases p with a | ⟨⟩ <;> rfl
      unfold weight
      rw [hτ_eq, hham_eq Ein (Finset.filter_subset _ _)]
      congr 1
      unfold EdgeGraph.hamOn EdgeGraph.edgeSpin
      refine Finset.sum_congr rfl fun e he => ?_
      have huH : G.u e ∈ H := (Finset.mem_filter.mp he).2.1
      have hvH : G.v e ∈ H := (Finset.mem_filter.mp he).2.2
      have huI : G.u e ∈ I := hHI huH
      have hvI : G.v e ∈ I := hHI hvH
      dsimp only
      rw [dif_pos huI, dif_pos hvI, dif_pos huH, dif_pos hvH]
      have h1 : eqv_H.symm (σ_H, ξ_out) (Sum.inl ⟨G.u e, huI⟩) = σ_H ⟨G.u e, huH⟩ := by
        dsimp only [eqv_H]; exact dif_pos huH
      have h2 : eqv_H.symm (σ_H, ξ_out) (Sum.inl ⟨G.v e, hvI⟩) = σ_H ⟨G.v e, hvH⟩ := by
        dsimp only [eqv_H]; exact dif_pos hvH
      rw [h1, h2]
    let C_out : ℝ := (Fintype.card ({p : ↥I ⊕ Unit // ∀ h : ↥H, p ≠ Sum.inl ⟨h.1, hHI h.2⟩} → Bool) : ℝ)
    have hC_pos : 0 < C_out := Nat.cast_pos.mpr Fintype.card_pos
    have hden_H : partitionFn (J_of Ein) 0 = C_out * G.partFnOn Ein H (fun _ => true) := by
      unfold partitionFn EdgeGraph.partFnOn
      rw [← Equiv.sum_comp eqv_H.symm, Fintype.sum_prod_type]
      simp_rw [hwt_Ein, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      rfl
    have hnum_H : (∑ τ : (↥I ⊕ Unit) → Bool, weight (J_of Ein) 0 τ * indB τ) =
        C_out * (2 * G.partFnOn Ein (H \ B) (fun _ => true)) := by
      rw [← Equiv.sum_comp eqv_H.symm, Fintype.sum_prod_type]
      have hind_H : ∀ (σ_H : ↥H → Bool) (ξ_out : _),
          indB (eqv_H.symm (σ_H, ξ_out)) =
          (if ∀ b (hb : b ∈ B), σ_H ⟨b, hBH hb⟩ = true then 1 else 0) +
          (if ∀ b (hb : b ∈ B), σ_H ⟨b, hBH hb⟩ = false then 1 else 0) := by
        intro σ_H ξ_out
        have ht_iff : (∀ a ∈ B_in, eqv_H.symm (σ_H, ξ_out) (Sum.inl a) = true) ↔
            (∀ b (hb : b ∈ B), σ_H ⟨b, hBH hb⟩ = true) := by
          constructor
          · intro h b hb
            have := h ⟨b, hB hb⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
            simpa [eqv_H, hBH hb] using this
          · intro h a ha
            have haB : a.1 ∈ B := (Finset.mem_filter.mp ha).2
            simpa [eqv_H, hBH haB] using h a.1 haB
        have hf_iff : (∀ a ∈ B_in, eqv_H.symm (σ_H, ξ_out) (Sum.inl a) = false) ↔
            (∀ b (hb : b ∈ B), σ_H ⟨b, hBH hb⟩ = false) := by
          constructor
          · intro h b hb
            have := h ⟨b, hB hb⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
            simpa [eqv_H, hBH hb] using this
          · intro h a ha
            have haB : a.1 ∈ B := (Finset.mem_filter.mp ha).2
            simpa [eqv_H, hBH haB] using h a.1 haB
        dsimp only [indB]
        by_cases ht : ∀ b (hb : b ∈ B), σ_H ⟨b, hBH hb⟩ = true
        · have hf : ¬ ∀ b (hb : b ∈ B), σ_H ⟨b, hBH hb⟩ = false := fun h => by
            have h1 := ht b₀ hb₀B; have h2 := h b₀ hb₀B; rw [h1] at h2; cases h2
          rw [if_pos (Or.inl (ht_iff.mpr ht)), if_pos ht, if_neg hf, add_zero]
        · by_cases hf : ∀ b (hb : b ∈ B), σ_H ⟨b, hBH hb⟩ = false
          · rw [if_pos (Or.inr (hf_iff.mpr hf)), if_neg ht, if_pos hf, zero_add]
          · rw [if_neg (by rintro (h | h); exact ht (ht_iff.mp h); exact hf (hf_iff.mp h)),
              if_neg ht, if_neg hf, add_zero]
      simp_rw [hwt_Ein, hind_H, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      congr 1
      simp_rw [mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
      have hflip_H : (∑ σ_H : ↥H → Bool,
          if ∀ b (hb : b ∈ B), σ_H ⟨b, hBH hb⟩ = false then
            Real.exp (G.hamOn Ein (fun x => if hx : x ∈ H then σ_H ⟨x, hx⟩ else true)) else 0) =
          ∑ σ_H : ↥H → Bool,
          if ∀ b (hb : b ∈ B), σ_H ⟨b, hBH hb⟩ = true then
            Real.exp (G.hamOn Ein (fun x => if hx : x ∈ H then σ_H ⟨x, hx⟩ else true)) else 0 := by
        let flipH : (↥H → Bool) → (↥H → Bool) := fun σ h => !σ h
        have invH : Function.Involutive flipH := fun σ => funext fun h => by simp [flipH]
        rw [← Equiv.sum_comp invH.toPerm]
        refine Finset.sum_congr rfl fun σ_H _ => ?_
        have happ : (Function.Involutive.toPerm flipH invH) σ_H = flipH σ_H := rfl
        rw [happ]
        dsimp only [flipH]
        have hham_flip : G.hamOn Ein (fun x => if hx : x ∈ H then !σ_H ⟨x, hx⟩ else true) =
            G.hamOn Ein (fun x => if hx : x ∈ H then σ_H ⟨x, hx⟩ else true) := by
          unfold EdgeGraph.hamOn EdgeGraph.edgeSpin
          refine Finset.sum_congr rfl fun e he => ?_
          have huH : G.u e ∈ H := (Finset.mem_filter.mp he).2.1
          have hvH : G.v e ∈ H := (Finset.mem_filter.mp he).2.2
          simp [huH, hvH, spin_not]
        rw [hham_flip]
        have hiff : (∀ b (hb : b ∈ B), (!σ_H ⟨b, hBH hb⟩) = false) ↔
            (∀ b (hb : b ∈ B), σ_H ⟨b, hBH hb⟩ = true) :=
          forall₂_congr fun b hb => by cases σ_H ⟨b, hBH hb⟩ <;> simp
        exact if_congr hiff rfl rfl
      rw [hflip_H, ← two_mul]
      congr 1
      unfold EdgeGraph.partFnOn
      rw [← Finset.sum_filter]
      let liftH : (↥(H \ B) → Bool) → (↥H → Bool) := fun ξ h =>
        if hh : h.1 ∈ H \ B then ξ ⟨h.1, hh⟩ else true
      refine (Finset.sum_bij (fun ξ _ => liftH ξ)
        (fun ξ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b hb => by
          have hbnot : b ∉ H \ B := fun h => (Finset.mem_sdiff.mp h).2 hb
          exact dif_neg hbnot⟩)
        (fun ξ₁ _ ξ₂ _ h => funext fun ⟨x, hx⟩ => by
          have hxH : x ∈ H := (Finset.mem_sdiff.mp hx).1
          have h1 := congrFun h ⟨x, hxH⟩
          dsimp only [liftH] at h1
          rw [dif_pos hx, dif_pos hx] at h1
          exact h1)
        (fun σ_H hσ => ⟨fun x => σ_H ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩, Finset.mem_univ _, funext fun h => by
          dsimp only [liftH]
          by_cases hh : h.1 ∈ H \ B
          · rw [dif_pos hh]
          · rw [dif_neg hh]
            have hhB : h.1 ∈ B := by by_contra hn; exact hh (Finset.mem_sdiff.mpr ⟨h.2, hn⟩)
            exact ((Finset.mem_filter.mp hσ).2 h.1 hhB).symm⟩)
        (fun ξ _ => ?_)).symm
      congr 2; funext x
      by_cases hxHB : x ∈ H \ B
      · have hxH : x ∈ H := (Finset.mem_sdiff.mp hxHB).1
        rw [dif_pos hxHB, dif_pos hxH]; dsimp only [liftH]; rw [dif_pos hxHB]
      · rw [dif_neg hxHB]
        by_cases hxH : x ∈ H
        · rw [dif_pos hxH]; dsimp only [liftH]; rw [dif_neg hxHB]
        · rw [dif_neg hxH]
    unfold gibbsMean
    rw [hnum_H, hden_H, mul_div_mul_left _ _ hC_pos.ne']
  rw [← hlhs_eval, ← hrhs_eval]
  exact hgriff

/-- **Main Switching + Griffiths II Inequality for `collapsedConnectProb`:**
For any `EdgeGraph G` and `L ⊆ U`, `B ⊆ U \ L`:
`G.collapsedConnectProb U L B ≤ ((Z_pp - Z_pm) / (Z_pp + Z_pm)) ^ 2`. -/
theorem edgeGraph_collapsedConnectProb_le_sq_bias
    (G : EdgeGraph V E) {U L B : Finset V} (hLU : L ⊆ U) (hB : B ⊆ U \ L) :
    let Ei := G.interiorEdges U L
    let I := U \ L
    let Z_pp := G.partFnOn Ei (I \ B) (fun _ => true)
    let Z_pm := G.partFnOn Ei (I \ B) (fun x => if x ∈ B then true else false)
    G.collapsedConnectProb U L B ≤ ((Z_pp - Z_pm) / (Z_pp + Z_pm)) ^ 2 := by
  intro Ei I Z_pp Z_pm
  by_cases hBne : B.Nonempty
  · have hZpp_pos : 0 < Z_pp := G.partFnOn_pos Ei (I \ B) _
    have hZpm_pos : 0 < Z_pm := G.partFnOn_pos Ei (I \ B) _
    have hZplus_pos : 0 < G.partFnOn Ei I (fun _ => true) := G.partFnOn_pos Ei I _
    let σ_pm : V → Bool := fun x => if x ∈ B then true else false
    -- Step 1: `collapsedConnectProb = 1 - N_local(+, +) / Z_local(+)^2`.
    have hP_eq : G.collapsedConnectProb U L B =
        1 - N_local G U L B Ei (fun _ => true) (fun _ => true) /
            Z_local G U L Ei (fun _ => true) ^ 2 := by
      rw [collapsedConnectProb_eq G U L B]
      change M_local G U L B Ei (fun _ => true) (fun _ => true) /
          Z_local G U L Ei (fun _ => true) ^ 2 = _
      have hZ_ne : Z_local G U L Ei (fun _ => true) ^ 2 ≠ 0 :=
        (sq_pos_of_pos (Z_local_pos G U L Ei (fun _ => true))).ne'
      have hadd := M_local_add_N_local G U L B Ei (fun _ => true) (fun _ => true)
      rw [← sq] at hadd
      rw [div_eq_iff hZ_ne, sub_mul, one_mul, div_mul_cancel₀ _ hZ_ne]
      linarith
    -- Step 2: `N_local(+, +) = ∑ H, Ψ_extH H * (2^{-|H|} Z_{H, free})^2`.
    have hN_decomp : N_local G U L B Ei (fun _ => true) (fun _ => true) =
        ∑ H ∈ I.powerset.filter (fun H => B ⊆ H),
          Ψ_extH G U L H *
            ((2 : ℝ) ^ (-(H.card : ℤ)) * G.partFnOn (edgesInH G Ei H) H (fun _ => true)) ^ 2 := by
      have h0 := cluster_decomp_ext_L G hLU hB (Finset.empty_subset B)
      simp only [Finset.sdiff_empty] at h0
      rw [← h0]
      unfold N_local
      dsimp only [Ei, I]
      refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
      have he1 : extSign G (U \ L) (G.interiorEdges U L) n₁ (fun _ => true) = 1 :=
        Finset.prod_eq_one fun _ _ => by simp [spin]
      have he2 : extSign G (U \ L) (G.interiorEdges U L) n₂ (fun _ => true) = 1 :=
        Finset.prod_eq_one fun _ _ => by simp [spin]
      simp only [he1, he2, mul_one]
    -- Step 3: `(2^{-|I\B|} Z_pp) * (2^{-|I\B|} Z_pm) = ∑ H, Ψ_extH H * (2^{-|H\B|} Z_{H, B=+1})^2`.
    have hZprod_decomp :
        ((2 : ℝ) ^ (-((I \ B).card : ℤ)) * Z_pp) * ((2 : ℝ) ^ (-((I \ B).card : ℤ)) * Z_pm) =
        ∑ H ∈ I.powerset.filter (fun H => B ⊆ H),
          Ψ_extH G U L H *
            ((2 : ℝ) ^ (-((H \ B).card : ℤ)) * G.partFnOn (edgesInH G Ei H) (H \ B) (fun _ => true)) ^ 2 := by
      dsimp [Z_pp, Z_pm]
      rw [G.partFnOn_eq_sum_curr Ei (I \ B) (fun _ => true),
          G.partFnOn_eq_sum_curr Ei (I \ B) σ_pm,
          Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      -- Simplify `extSign` for `σ_pp` (= 1) and `σ_pm` (= (-1)^(∑_{x ∈ L} degOdd Ei n₂ x)).
      have hext_pm : ∀ n : CurrentConfig E,
          extSign G (I \ B) Ei n σ_pm = (-1 : ℝ) ^ (∑ x ∈ L, G.degOdd Ei n x) := by
        intro n
        unfold extSign
        have hL_sub : L ⊆ Finset.univ \ (I \ B) := fun x hxL =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxIB =>
            (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxIB).1).2 hxL⟩
        rw [← Finset.prod_subset hL_sub]
        · rw [← Finset.prod_pow_eq_pow_sum]
          refine Finset.prod_congr rfl fun x hxL => ?_
          have hxnotB : x ∉ B := fun hxB => (Finset.mem_sdiff.mp (hB hxB)).2 hxL
          simp [σ_pm, hxnotB, spin]
        · intro x hx hxnotL
          by_cases hxB : x ∈ B
          · simp [σ_pm, hxB, spin]
          · have hxnotU : x ∉ U := fun hxU =>
              (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxU, hxnotL⟩, hxB⟩)
            have hdeg0 : G.degOdd Ei n x = 0 := by
              unfold EdgeGraph.degOdd EdgeGraph.degBool
              have hf1 : (Ei.filter fun e => (n e).isOdd && decide (G.u e = x)) = ∅ :=
                Finset.filter_eq_empty_iff.mpr fun e he h => by
                  have hu := (Finset.mem_filter.mp he).2.1
                  have heq : G.u e = x := by simp at h; exact h.2
                  exact hxnotU (heq ▸ hu)
              have hf2 : (Ei.filter fun e => (n e).isOdd && decide (G.v e = x)) = ∅ :=
                Finset.filter_eq_empty_iff.mpr fun e he h => by
                  have hv := (Finset.mem_filter.mp he).2.2.1
                  have heq : G.v e = x := by simp at h; exact h.2
                  exact hxnotU (heq ▸ hv)
              rw [hf1, hf2]; simp
            rw [hdeg0, pow_zero]
      have hsplit_conn :
          (∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
            (if validCurr G Ei (I \ B) n₁ then G.currWeight Ei n₁ * extSign G (I \ B) Ei n₁ (fun _ => true) else 0) *
            (if validCurr G Ei (I \ B) n₂ then G.currWeight Ei n₂ * extSign G (I \ B) Ei n₂ σ_pm else 0)) =
          (∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
            if validCurr G Ei (I \ B) n₁ ∧ validCurr G Ei (I \ B) n₂ ∧ G.setsConnectedIn Ei n₁ n₂ B L
            then G.currWeight Ei n₁ * G.currWeight Ei n₂ * (-1 : ℝ) ^ (∑ x ∈ L, G.degOdd Ei n₂ x) else 0) +
          (∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
            if validCurr G Ei (I \ B) n₁ ∧ validCurr G Ei (I \ B) n₂ ∧ ¬ G.setsConnectedIn Ei n₁ n₂ B L
            then G.currWeight Ei n₁ * G.currWeight Ei n₂ else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n₁ _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n₂ _ => ?_
        have he1 : extSign G (I \ B) Ei n₁ (fun _ => true) = 1 :=
          Finset.prod_eq_one fun _ _ => by simp [spin]
        rw [he1, mul_one, hext_pm n₂]
        by_cases h1 : validCurr G Ei (I \ B) n₁
        · by_cases h2 : validCurr G Ei (I \ B) n₂
          · by_cases hc : G.setsConnectedIn Ei n₁ n₂ B L
            · simp [h1, h2, hc, mul_assoc]
            · have hev := even_sum_degOdd_L_of_not_conn G hLU hB h1 h2 hc
              have hneg1 : (-1 : ℝ) ^ (∑ x ∈ L, G.degOdd Ei n₂ x) = 1 := hev.neg_one_pow
              rw [if_pos h1, if_pos h2, if_neg (fun h => hc h.2.2), if_pos ⟨h1, h2, hc⟩,
                  hneg1, mul_one, zero_add]
          · simp [h1, h2]
        · simp [h1]
      rw [hsplit_conn, sum_connected_signed_eq_zero G hB, zero_add]
      exact cluster_decomp_ext_L G hLU hB (Finset.Subset.refl B)
    -- Step 4: Termwise Griffiths II + algebra!
    have hterm_le : ∀ H ∈ I.powerset.filter (fun H => B ⊆ H),
        4 * ((2 : ℝ) ^ (-((H \ B).card : ℤ)) * G.partFnOn (edgesInH G Ei H) (H \ B) (fun _ => true)) ^ 2 /
          ((2 : ℝ) ^ (-((I \ B).card : ℤ)) * (Z_pp + Z_pm)) ^ 2 ≤
        ((2 : ℝ) ^ (-(H.card : ℤ)) * G.partFnOn (edgesInH G Ei H) H (fun _ => true)) ^ 2 /
          Z_local G U L Ei (fun _ => true) ^ 2 := by
      intro H hH
      have hHI : H ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hH).1
      have hBH : B ⊆ H := (Finset.mem_filter.mp hH).2
      have hgrat := partFnOn_const_B_ratio_le G hLU hB hBne hBH hHI
      -- Multiply both sides of `hgrat` by `2^{|B|}` using `-(H \ B).card + H.card = B.card = -(I \ B).card + I.card`!
      have hcardH : (H \ B).card + B.card = H.card := Finset.card_sdiff_add_card_eq_card hBH
      have hcardI : (I \ B).card + B.card = I.card := Finset.card_sdiff_add_card_eq_card hB
      have hpowH : (2 : ℝ) ^ (-((H \ B).card : ℤ)) / (2 : ℝ) ^ (-(H.card : ℤ)) = (2 : ℝ) ^ (B.card : ℤ) := by
        rw [← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
      have hpowI : (2 : ℝ) ^ (-((I \ B).card : ℤ)) / (2 : ℝ) ^ (-(I.card : ℤ)) = (2 : ℝ) ^ (B.card : ℤ) := by
        rw [← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
      set a := 2 * ((2 : ℝ) ^ (-((H \ B).card : ℤ)) * G.partFnOn (edgesInH G Ei H) (H \ B) (fun _ => true))
      set b := (2 : ℝ) ^ (-(H.card : ℤ)) * G.partFnOn (edgesInH G Ei H) H (fun _ => true)
      set c := (2 : ℝ) ^ (-((I \ B).card : ℤ)) * (Z_pp + Z_pm)
      set d := Z_local G U L Ei (fun _ => true)
      have ha_pos : 0 < a := mul_pos two_pos (mul_pos (by positivity) (G.partFnOn_pos _ _ _))
      have hb_pos : 0 < b := mul_pos (by positivity) (G.partFnOn_pos _ _ _)
      have hc_pos : 0 < c := mul_pos (by positivity) (add_pos hZpp_pos hZpm_pos)
      have hd_pos : 0 < d := Z_local_pos G U L Ei (fun _ => true)
      have hab_le_cd : a / b ≤ c / d := by
        have h1 : a / b = (2 : ℝ) ^ (B.card : ℤ) *
            (2 * G.partFnOn (edgesInH G Ei H) (H \ B) (fun _ => true) /
             G.partFnOn (edgesInH G Ei H) H (fun _ => true)) := by
          dsimp [a, b]
          rw [← hpowH]; ring
        have h2 : c / d = (2 : ℝ) ^ (B.card : ℤ) * ((Z_pp + Z_pm) / G.partFnOn Ei I (fun _ => true)) := by
          dsimp [c, d, Z_local]
          rw [← hpowI]; ring
        rw [h1, h2]
        exact mul_le_mul_of_nonneg_left hgrat (by positivity)
      have hsq : (a / b) ^ 2 ≤ (c / d) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg ha_pos.le hb_pos.le) hab_le_cd 2
      rw [div_pow, div_pow, div_le_div_iff₀ (sq_pos_of_pos hb_pos) (sq_pos_of_pos hd_pos)] at hsq
      have hrearr : a ^ 2 / c ^ 2 ≤ b ^ 2 / d ^ 2 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hc_pos) (sq_pos_of_pos hd_pos)]
        linarith
      have ha_sq : a ^ 2 = 4 * ((2 : ℝ) ^ (-((H \ B).card : ℤ)) *
          G.partFnOn (edgesInH G Ei H) (H \ B) (fun _ => true)) ^ 2 := by
        dsimp [a]; ring
      rwa [ha_sq] at hrearr
    have hsum_le :
        4 * Z_pp * Z_pm / (Z_pp + Z_pm) ^ 2 ≤
        N_local G U L B Ei (fun _ => true) (fun _ => true) /
          Z_local G U L Ei (fun _ => true) ^ 2 := by
      have h2ne : ((2 : ℝ) ^ (-((I \ B).card : ℤ))) ^ 2 ≠ 0 := by positivity
      have hrew : 4 * Z_pp * Z_pm / (Z_pp + Z_pm) ^ 2 =
          4 * (((2 : ℝ) ^ (-((I \ B).card : ℤ)) * Z_pp) * ((2 : ℝ) ^ (-((I \ B).card : ℤ)) * Z_pm)) /
            ((2 : ℝ) ^ (-((I \ B).card : ℤ)) * (Z_pp + Z_pm)) ^ 2 := by
        have h1 : 4 * (((2 : ℝ) ^ (-((I \ B).card : ℤ)) * Z_pp) * ((2 : ℝ) ^ (-((I \ B).card : ℤ)) * Z_pm)) =
            ((2 : ℝ) ^ (-((I \ B).card : ℤ))) ^ 2 * (4 * Z_pp * Z_pm) := by ring
        have h2 : ((2 : ℝ) ^ (-((I \ B).card : ℤ)) * (Z_pp + Z_pm)) ^ 2 =
            ((2 : ℝ) ^ (-((I \ B).card : ℤ))) ^ 2 * (Z_pp + Z_pm) ^ 2 := by ring
        rw [h1, h2, mul_div_mul_left _ _ h2ne]
      rw [hrew, hZprod_decomp, hN_decomp, Finset.mul_sum, Finset.sum_div, Finset.sum_div]
      refine Finset.sum_le_sum fun H hH => ?_
      have h1 := mul_le_mul_of_nonneg_left (hterm_le H hH) (Ψ_extH_nonneg G U L H)
      calc 4 * (Ψ_extH G U L H * ((2 : ℝ) ^ (-((H \ B).card : ℤ)) *
              G.partFnOn (edgesInH G Ei H) (H \ B) (fun _ => true)) ^ 2) /
            ((2 : ℝ) ^ (-((I \ B).card : ℤ)) * (Z_pp + Z_pm)) ^ 2
          = Ψ_extH G U L H * (4 * ((2 : ℝ) ^ (-((H \ B).card : ℤ)) *
              G.partFnOn (edgesInH G Ei H) (H \ B) (fun _ => true)) ^ 2 /
              ((2 : ℝ) ^ (-((I \ B).card : ℤ)) * (Z_pp + Z_pm)) ^ 2) := by ring
        _ ≤ Ψ_extH G U L H * (((2 : ℝ) ^ (-(H.card : ℤ)) *
              G.partFnOn (edgesInH G Ei H) H (fun _ => true)) ^ 2 /
              Z_local G U L Ei (fun _ => true) ^ 2) := h1
        _ = _ := by ring
    have hid : 1 - 4 * Z_pp * Z_pm / (Z_pp + Z_pm) ^ 2 = ((Z_pp - Z_pm) / (Z_pp + Z_pm)) ^ 2 := by
      have hne : Z_pp + Z_pm ≠ 0 := (add_pos hZpp_pos hZpm_pos).ne'
      field_simp [hne]; ring
    rw [hP_eq]; linarith
  · -- `B = ∅`: `collapsedConnectProb = 0 ≤ sq`.
    rw [Finset.not_nonempty_iff_eq_empty.mp hBne]
    rw [collapsedConnectProb_eq G U L ∅]
    have hM0 : M_local G U L ∅ Ei (fun _ => true) (fun _ => true) = 0 := by
      unfold M_local EdgeGraph.setsConnectedIn; simp
    rw [hM0, zero_div]
    exact sq_nonneg _

end CollapsedProbBound

end IsingOrderedGap.AppBB3Collapsed


