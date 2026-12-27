-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_CapacityChain
public import IsingOrderedGap.Proofs.AppB_B10Density
public import IsingOrderedGap.Proofs.AppB_B10Moment
public import IsingOrderedGap.Proofs.AppA_A5LossMoment

/-!
# Appendix B.2 — Joint loss tails for separated tests

LowTemp v4, Lemma 3.14. The marked moment removes the endpoint insertion once.
Each local exponential then costs at most `exp (2 * C_sep + L)` for both copies.
-/

@[expose] public section

open scoped Classical
open Filter Topology MeasureTheory IsingOrderedGap.AppAFull

namespace IsingOrderedGap.AppBB10

/-- The three constant terms per band and the cost of the exponential moment.
The positive parts allow arbitrary real `L` and `D₀`. -/
noncomputable def separatedThreshold (C_sep L s D₀ : ℝ) : ℝ :=
  3 + max 0 ((Real.log 2 + 3 * max 0 (2 * C_sep + L) + D₀) / s)

theorem three_le_separatedThreshold (C_sep L s D₀ : ℝ) :
    3 ≤ separatedThreshold C_sep L s D₀ :=
  le_add_of_nonneg_right (le_max_left _ _)

private lemma separated_exponent_le {C_sep L s D₀ H n k : ℝ}
    (hs : 0 < s) (hn : 1 ≤ n) (hk : k ≤ 3 * n)
    (hH : separatedThreshold C_sep L s D₀ ≤ H) (hk₀ : 0 ≤ k) :
    Real.log 2 + (2 * C_sep + L) * k ≤ -(D₀ * n) + s * ((H - 3) * n) := by
  have hcost : (2 * C_sep + L) * k ≤ max 0 (2 * C_sep + L) * (3 * n) :=
    mul_le_mul (le_max_right _ _) hk hk₀ (le_max_left _ _)
  have hlog : Real.log 2 * 1 ≤ Real.log 2 * n :=
    mul_le_mul_of_nonneg_left hn (Real.log_nonneg one_le_two)
  have hrate : Real.log 2 + 3 * max 0 (2 * C_sep + L) + D₀ ≤ (H - 3) * s :=
    (div_le_iff₀ hs).mp ((le_max_right 0 _).trans (le_sub_iff_add_le'.mpr hH))
  linarith only [hcost, hlog, mul_le_mul_of_nonneg_right hrate (zero_le_one.trans hn)]

section Separated

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ℝ} {Λ : Finset Site}
  (F : FiniteGraph Λ) (rc : RandomCurrentModel F) (x y : Λ)
  (B : ι → Λ → Λ → ℝ) (S : ι → Finset Site) {C_sep L s : ℝ}
  (hJ : F.J = fun a b => coupling β a.val b.val)
  (hS : ∀ i, S i ⊆ Λ) (hdisj : Pairwise (fun i j => Disjoint (S i) (S j)))
  (hC : 0 ≤ C_sep)
  (hsep : ∀ i, ∀ D : Finset Site, D ⊆ (Finset.univ.erase i).biUnion S →
    ∀ τ, |logOdds (couplingLaw (coupling β) Λ 0 : Measure _) (S i) D τ| ≤ C_sep)
  (hsupp : ∀ i u v, B i u v ≠ 0 → u.val ∈ S i ∧ v.val ∈ S i)
  (hband : ∀ i, twoCopyMean F.J 0 (fun p =>
    Real.exp (s * ∑ u : Λ, ∑ v : Λ, B i u v *
      (F.pair u v - 2 * pqP p.1 p.2 u * pqP p.1 p.2 v))) ≤ Real.exp L)

include hJ hS hdisj hC hsep hsupp hband

/-- Joint marked moment for any finite family of separated local matrices. -/
theorem separated_exp_bound_family :
    (∑ D : Finset Λ, rc.compWeight x y D *
      Real.exp (s * ∑ i, ∑ u : Λ, ∑ v : Λ, B i u v *
        (F.pair u v - F.pairDeleted D u v))) ≤
      Real.exp (Real.log 2 + (2 * C_sep + L) * (Fintype.card ι : ℝ)) := by
  let f (i : ι) (p : (Λ → Bool) × (Λ → Bool)) :=
    Real.exp (s * ∑ u : Λ, ∑ v : Λ, B i u v *
      (F.pair u v - 2 * pqP p.1 p.2 u * pqP p.1 p.2 v))
  have hf (i p) : 0 ≤ f i p := (Real.exp_pos _).le
  have hloc (i : ι) (p q : (Λ → Bool) × (Λ → Bool))
      (hpq : ∀ v : Λ, v.val ∈ S i → p.1 v = q.1 v ∧ p.2 v = q.2 v) :
      f i p = f i q := by
    refine congrArg (fun t => Real.exp (s * t)) (Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun v _ => ?_)
    by_cases h : B i u v = 0
    · simp only [h, zero_mul]
    obtain ⟨hu, hv⟩ := hsupp i u v h
    simp only [pqP, (hpq u hu).1, (hpq u hu).2, (hpq v hv).1, (hpq v hv).2]
  have hsplit : twoCopyMean F.J 0 (fun p => ∏ i, f i p) ≤
      Real.exp (2 * C_sep * (Fintype.card ι : ℝ)) * ∏ i, twoCopyMean F.J 0 (f i) := by
    rw [hJ]
    exact separated_product β Λ S hS hdisj hC hsep f hf hloc
  have hmean (i) : 0 ≤ twoCopyMean F.J 0 (f i) := by
    have hZ := (partitionFn_pos F.J 0).le
    exact div_nonneg (Finset.sum_nonneg fun p _ =>
      mul_nonneg (mul_nonneg (weight_pos _ _ _).le (weight_pos _ _ _).le) (hf i p))
      (mul_nonneg hZ hZ)
  rw [Real.exp_add, Real.exp_log two_pos]
  refine (marked_exp_bound_family F rc x y B s).trans
    (mul_le_mul_of_nonneg_left (hsplit.trans ?_) zero_le_two)
  calc
    _ ≤ Real.exp (2 * C_sep * (Fintype.card ι : ℝ)) * ∏ _i : ι, Real.exp L :=
      mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => hmean i)
        (fun i _ => hband i)) (Real.exp_pos _).le
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring

/-- The deletion loss includes one constant per test. At most `3 * n` tests
therefore leave a threshold of `(H - 3) * n` for the matrix terms. -/
theorem separated_joint_tail {n : ℕ} {H D₀ : ℝ}
    (hs : 0 < s) (hn : 1 ≤ n) (hcard : Fintype.card ι ≤ 3 * n)
    (hH : separatedThreshold C_sep L s D₀ ≤ H) :
    (∑ D : Finset Λ, if H * (n : ℝ) <
        (∑ i, (1 + ∑ u : Λ, ∑ v : Λ, B i u v * (F.pair u v - F.pairDeleted D u v)))
      then rc.compWeight x y D else 0) ≤ Real.exp (-(D₀ * (n : ℝ))) := by
  have hk : (Fintype.card ι : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hcard
  have he := separated_exponent_le hs (by exact_mod_cast hn : 1 ≤ (n : ℝ)) hk hH
    (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_right _ (Real.exp_pos (s * ((H - 3) * (n : ℝ))))
  rw [Finset.sum_mul, ← Real.exp_add]
  refine le_trans ?_ ((separated_exp_bound_family F rc x y B S hJ hS hdisj hC hsep hsupp
    hband).trans (Real.exp_le_exp.mpr he))
  refine Finset.sum_le_sum fun D _ => ?_
  have hw := rc.compWeight_nonneg x y D
  split_ifs with h
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ?_ hs.le)) hw
    linarith only [h, hk]
  · rw [zero_mul]
    exact mul_nonneg hw (Real.exp_pos _).le

end Separated

/-- Both endpoints of a nonzero entry come from a cell contained in the band.
This uses no injectivity or homogeneity of the embedding. -/
theorem bandLossMat_singleton_support {V : Type*} [Fintype V] [DecidableEq V]
    (ι_emb : Site → Option V) (z : Site) (ν : ℝ) (m : ℕ) (u v : V)
    (h : bandLossMat ι_emb z ν {m} u v ≠ 0) :
    (∃ a ∈ bandSet z m, ι_emb a = some u) ∧ (∃ b ∈ bandSet z m, ι_emb b = some v) := by
  simp only [bandLossMat, Finset.sum_singleton] at h
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨c, hc, hcell⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hj)
  have hsub := (Finset.mem_filter.mp hc).2.2
  have endpoint (w : V) (hw : (∑ a ∈ bandCell c (2 ^ j),
      if ι_emb a = some w then uniformWeight (bandCell c (2 ^ j)) a else 0) ≠ 0) :
      ∃ a ∈ bandSet z m, ι_emb a = some w := by
    obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    exact ⟨a, hsub ha, by_contra fun hno => hne (ite_eq_right hno)⟩
  exact ⟨endpoint u (left_ne_zero_of_mul hcell), endpoint v (right_ne_zero_of_mul hcell)⟩

/-- The natural partial embedding of lattice sites into the finite volume. -/
def bandBoxEmb (Λ : Finset Site) (a : Site) : Option Λ :=
  if ha : a ∈ Λ then some ⟨a, ha⟩ else none

private lemma bandBoxEmb_eq_some {Λ : Finset Site} {a : Site} {u : Λ}
    (h : bandBoxEmb Λ a = some u) : a = u.val := by
  unfold bandBoxEmb at h
  split at h
  · exact congrArg Subtype.val (Option.some.inj h)
  · contradiction

/-- The support condition of `separated_joint_tail` for the natural embedding. -/
theorem bandLossMat_box_support (Λ : Finset Site) (z : Site) (ν : ℝ) (m : ℕ) (u v : Λ)
    (h : bandLossMat (bandBoxEmb Λ) z ν {m} u v ≠ 0) :
    u.val ∈ bandSet z m ∧ v.val ∈ bandSet z m := by
  obtain ⟨⟨a, ha, hu⟩, ⟨b, hb, hv⟩⟩ :=
    bandLossMat_singleton_support (bandBoxEmb Λ) z ν m u v h
  exact ⟨bandBoxEmb_eq_some hu ▸ ha, bandBoxEmb_eq_some hv ▸ hb⟩

/-- Every cube contained in the volume has the homogeneous interior bonds
needed by A.5, since every neighbour of an interior site lies in the cube. -/
theorem bandBoxEmb_homogeneous {Λ : Finset Site} {β : ℝ} {z : Site} {R : ℕ}
    (F : FiniteGraph Λ) (hJ : F.J = fun a b => coupling β a.val b.val)
    (hbox : closedCube z R ⊆ Λ) :
    IsHomogeneousInCube F (bandBoxEmb Λ) β z R where
  emb_some := fun a ha => by simp [bandBoxEmb, hbox ha]
  emb_inj := fun a ha b hb hab => by
    simpa only [bandBoxEmb, hbox ha, hbox hb, dite_true, Option.some.injEq,
      Subtype.mk.injEq] using hab
  interior_bonds := by
    intro a ha u hu v
    have hiff : (∃ b ∈ closedCube z R, bandBoxEmb Λ b = some v ∧ Adjacent a b) ↔
        Adjacent a v.val := by
      refine ⟨fun ⟨b, _, hb, hadj⟩ => bandBoxEmb_eq_some hb ▸ hadj, fun hadj => ?_⟩
      have hv : v.val ∈ closedCube z R :=
        AppA1Local261GProof.adjacent_mem_closedCube_of_pred (by omega)
          (AppA1Local261GProof.mem_closedCube_of_supDist_le (by omega)) hadj
      exact ⟨v.val, hv, by simp [bandBoxEmb, v.property], hadj⟩
    simp only [hJ, coupling, hiff]
    rw [bandBoxEmb_eq_some hu]

/-- A.5 on a singleton at radius `R = 8 * m`. Doubling the parameter absorbs
the square, and the one-band prefactor is included in `L`. -/
theorem one_band_exp_bound {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hOrd : OrderedExpQuadMoment) (ν : ℝ) (hν : 0 < ν) :
    ∃ cstar s L : ℝ, 0 < cstar ∧ 0 < s ∧ 1 ≤ L ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V)
          (ι_emb : Site → Option V) (z : Site) (m : ℕ),
          1 ≤ m → ((20 * (8 * m) : ℕ) : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ) →
          IsHomogeneousInCube F ι_emb β z (20 * (8 * m)) →
          twoCopyMean F.J 0 (fun p =>
            Real.exp (s * ∑ u : V, ∑ v : V, bandLossMat ι_emb z ν {m} u v *
              (F.pair u v - 2 * pqP p.1 p.2 u * pqP p.1 p.2 v))) ≤ Real.exp L := by
  obtain ⟨cstar, t, C, hc, ht, hC, hev⟩ := a5_two_copy_loss_of_ordered_exp h hOrd ν hν
  refine ⟨cstar, 2 * t, Real.log C + C, hc, mul_pos two_pos ht,
    hC.trans (le_add_of_nonneg_left (Real.log_nonneg hC)), ?_⟩
  filter_upwards [hev] with β hβ
  intro V _ _ F ι_emb z m hm hscale hhom
  have hsquare (a : ℝ) : Real.exp (t * a) ^ 2 = Real.exp (2 * t * a) := by
    rw [sq, ← Real.exp_add, ← two_mul, mul_assoc]
  rw [Real.exp_add, Real.exp_log (zero_lt_one.trans_le hC)]
  simpa only [Finset.card_singleton, Nat.cast_one, mul_one, hsquare, Pi.zero_def] using
    hβ F ι_emb z (8 * m) {m} (by omega) hscale hhom (by simp [hm]) (by simp)

/-- Direct band-family instance. The constants are uniform in the volume, marks,
centres, radii and number of tests. The separation estimate is on the bands. -/
theorem separated_band_joint_tail {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hOrd : OrderedExpQuadMoment) (ν : ℝ) (hν : 0 < ν) :
    ∃ cstar s L : ℝ, 0 < cstar ∧ 0 < s ∧ 1 ≤ L ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {Λ : Finset Site}
          (F : FiniteGraph Λ) (rc : RandomCurrentModel F) (x y : Λ)
          (z : ι → Site) (m : ι → ℕ) {n : ℕ} {C_sep D₀ H : ℝ},
          let S := fun i => bandSet (z i) (m i)
          F.J = (fun a b => coupling β a.val b.val) →
          (∀ i, 1 ≤ m i) →
          (∀ i, ((20 * (8 * m i) : ℕ) : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ)) →
          (∀ i, closedCube (z i) (20 * (8 * m i)) ⊆ Λ) →
          Pairwise (fun i j => Disjoint (S i) (S j)) →
          0 ≤ C_sep →
          (∀ i, ∀ D : Finset Site, D ⊆ (Finset.univ.erase i).biUnion S →
            ∀ τ, |logOdds (couplingLaw (coupling β) Λ 0 : Measure _) (S i) D τ| ≤ C_sep) →
          1 ≤ n → Fintype.card ι ≤ 3 * n → separatedThreshold C_sep L s D₀ ≤ H →
          (∑ D : Finset Λ, if H * (n : ℝ) <
              (∑ i, (1 + ∑ u : Λ, ∑ v : Λ, bandLossMat (bandBoxEmb Λ) (z i) ν {m i} u v *
                (F.pair u v - F.pairDeleted D u v)))
            then rc.compWeight x y D else 0) ≤ Real.exp (-(D₀ * (n : ℝ))) := by
  obtain ⟨cstar, s, L, hc, hs, hL, hev⟩ := one_band_exp_bound h hOrd ν hν
  refine ⟨cstar, s, L, hc, hs, hL, ?_⟩
  filter_upwards [hev] with β hβ
  intro ι _ _ Λ F rc x y z m n C_sep D₀ H S hJ hm hscale hbox hdisj hC hsep hn hcard hH
  have hS (i) : S i ⊆ Λ := by
    intro a ha
    exact hbox i (AppA1Local261GProof.closedCube_mono (z i)
      (by omega : 6 * m i ≤ 20 * (8 * m i)) (Finset.mem_sdiff.mp ha).1)
  exact separated_joint_tail F rc x y (fun i => bandLossMat (bandBoxEmb Λ) (z i) ν {m i})
    S hJ hS hdisj hC hsep (fun i => bandLossMat_box_support Λ (z i) ν (m i))
    (fun i => hβ F (bandBoxEmb Λ) (z i) (m i) (hm i) (hscale i)
      (bandBoxEmb_homogeneous F hJ (hbox i))) hs hn hcard hH

end IsingOrderedGap.AppBB10
