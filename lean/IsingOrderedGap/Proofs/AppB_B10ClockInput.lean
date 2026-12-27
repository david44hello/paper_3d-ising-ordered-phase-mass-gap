-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_CapacityChain
public import IsingOrderedGap.Proofs.AppB_B10Loss
public import IsingOrderedGap.Proofs.AppB_B10Active
public import IsingOrderedGap.Proofs.AppB_B10Kernel
public import IsingOrderedGap.Proofs.AppB_B10Scales
public import IsingOrderedGap.Proofs.AppB_B10Range
public import IsingOrderedGap.Proofs.AppB_B10Diagonal

/-!
# Appendix B.2 — The one-band clock estimate

Ordered (A.5) is applied to a deterministic deletion of the admissible box,
as in LowTemp v4, Lemma 3.17. The two reference energies, the loss conversion
and the choice of the clock radius are proved here.
-/

@[expose] public section

open scoped Classical
open Filter Topology IsingOrderedGap.AppAFull

namespace IsingOrderedGap.AppBB10
namespace Stack

variable {M k K : ℕ}

/-- Only the excess over one has units of inverse pair correlation.
The loss uses zero extension, including on the deleted diagonal. -/
noncomputable def ordLoss (s : Stack M k K) (ζ : ℝ) (y : Site) (v : ℕ)
    (D : Finset (cube M)) : ℝ :=
  1 + criticalA v / ordA v * (s.loss ζ y v D - 1)

/-- The empty stack supplies just the free box and its deletion loss.
Both depend only on the box size and coupling. -/
def clockBox (β : ℝ) (M : ℕ) : Stack M 0 0 where
  β := β
  ρ := 0
  y := Fin.elim0
  x := 0
  h0 := by simp [cube, Fintype.mem_piFinset, Finset.mem_Icc]
  hx := by simp [cube, Fintype.mem_piFinset, Finset.mem_Icc]

/-- Ordered v5, Appendix A.2, (A.5). There is just one center, one radius,
and an arbitrary deletion D. Both supports lie within N / 1000, since
the larger cutoff is 512v. Tests on the reference box restrict to the
survivors by zero extension of the pair. The kernel parameter is U_h,
so the rate-one clocks run for time 1 / U_h. -/
def OrderedClock (δ ζ : ℝ) : Prop :=
  ∀ L : ℝ, 1 ≤ L → ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
    ∀ᶠ β in 𝓝[>] criticalCoupling, 0 ≤ β →
      let N := ordFirstExcessScale β (δ / 8)
      ∀ {M : ℕ} [LinearOrder (cube M)] (y : Site), AdmissibleAt β N M y →
        ∀ v : ℕ, 1 ≤ v → 512000 * v ≤ N →
        let s := clockBox β M
        ∀ (D : Finset (cube M)) (i o : cube M → ℝ),
          (∀ x, 0 ≤ i x) → (∀ x, 0 ≤ o x) →
          (∑ x, i x) ≤ 1 → (∑ x, o x) ≤ 1 →
          (∀ x, i x ≠ 0 → supDist x.val y ≤ v) →
          (∀ x, o x ≠ 0 → 8 * v ≤ supDist x.val y ∧ supDist x.val y ≤ 512 * v) →
          s.F.pairMeasure i i ≤ L * ordA v → s.F.pairMeasure o o ≤ L * ordA v →
          s.ordLoss ζ y v D ≤ L →
          ∀ h : ℕ, 1 ≤ h → h ≤ v →
            (∑ T, bandKernel (activeW s.F) ((bandSet y v).subtype (· ∈ cube M))
                (ordU h) (Finset.univ \ D) T * s.F.pairMeasureDeleted (Finset.univ \ T) i o) ≤
              C * ((h : ℝ) / v) ^ a * ordA v

/-- Ordered fixes ζ = ε / 4 with 0 < ε < min (1/4) (pMinus - 1).
Only existence of a positive such exponent is needed downstream. -/
def OrderedClockInput (δ : ℝ) : Prop := ∃ ζ : ℝ, 0 < ζ ∧ OrderedClock δ ζ

private lemma clock_weight_nn (Q : Finset Site) (x : Site) : 0 ≤ uniformWeight Q x := by
  unfold uniformWeight
  split <;> positivity

/-- Bound a restricted uniform average by summing a majorant on a larger set. -/
private lemma clock_average_le {Λ Q B : Finset Site} (hsub : Q ⊆ B)
    (g : Λ → ℝ) (f : Site → ℝ) (hf : ∀ x ∈ B, 0 ≤ f x)
    (hle : ∀ x : Λ, x.val ∈ Q → g x ≤ f x.val) :
    ∑ x : Λ, uniformWeight Q x.val * g x ≤ (Q.card : ℝ)⁻¹ * ∑ y ∈ B, f y := by
  let S := Finset.univ.filter fun x : Λ => x.val ∈ Q
  let e : Λ ↪ Site := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : S.map e ⊆ B := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact hsub (Finset.mem_filter.mp hx).2
  have heq : (∑ x : Λ, uniformWeight Q x.val * g x) =
      (Q.card : ℝ)⁻¹ * ∑ x ∈ S, g x := by
    simp only [S, Finset.mul_sum, Finset.sum_filter, uniformWeight, ite_mul, zero_mul,
      mul_ite, mul_zero]
  rw [heq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hmap fun y hy _ => hf y hy)
  rw [Finset.sum_map]
  exact Finset.sum_le_sum fun x hx => hle x (Finset.mem_filter.mp hx).2

private lemma clock_mass_le (Λ Q : Finset Site) :
    (∑ x : Λ, uniformWeight Q x.val) ≤ 1 := by
  have h := clock_average_le (Λ := Λ) (Q := Q) (B := Q) (Finset.Subset.refl _)
    (fun _ => 1) (fun _ => 1) (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h
  by_cases hQ : (Q.card : ℝ) = 0
  · exact h.trans (by simp [hQ])
  exact h.trans_eq (inv_mul_cancel₀ hQ)

private lemma criticalA_le_ordA {v : ℕ} (hv : 1 ≤ v) (hA : 0 < criticalA v) :
    criticalA v ≤ ordA v := by
  linarith only [hA, (ordA_bounds hv hA).1]

/-- Cauchy–Schwarz on the A.3 squared row, followed by comparison from
the enclosing side t down to v using the lower critical power bound. -/
private lemma clock_row_bound {Δ E δ C : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hC : 0 < C) :
    ∃ H : ℝ, 0 < H ∧ ∀ (x p : Site) (v t : ℕ), 1 ≤ v → v ≤ t → p ∈ bandCell x t →
      ∑ y ∈ bandCell x t, C * criticalA (max 1 (supDist p y)) ≤
        (t : ℝ) ^ 3 * (H * ordA v) := by
  let pLo := (1 + 2 * Δ) / 2
  let pHi := (2 * Δ + 3 / 2) / 2
  have hp : 1 < pLo := by unfold pLo; linarith [h.critical.delta_gt]
  have hp' : pLo < 2 * Δ := by unfold pLo; linarith [h.critical.delta_gt]
  have hq : 2 * Δ < pHi := by unfold pHi; linarith [h.critical.delta_lt]
  have hq' : pHi < 3 / 2 := by unfold pHi; linarith [h.critical.delta_lt]
  obtain ⟨c, A, hc, hA, _, hr⟩ := h.critical.critical_pair_bounds pLo pHi hp hp' hq hq'
  let R := C ^ 2 * (A ^ 2 + 54 * A ^ 2 * (2 / (3 - 2 * pHi)))
  have hR : 0 < R := by
    have : 0 < 3 - 2 * pHi := by linarith
    unfold R
    positivity
  refine ⟨Real.sqrt R / c, by positivity, ?_⟩
  intro x p v t hv hvt hmem
  have ht := hv.trans hvt
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hpos := h.critical.criticalA_pos
  let f := fun y => C * criticalA (max 1 (supDist p y))
  have hrow := bandCell_sq_row_sum_le hp (hp'.trans hq) hq' hc hA hC.le hpos hr
    x p t ht hmem f (fun _ _ => mul_nonneg hC.le (hpos _).le) (fun _ _ => le_rfl)
  rw [zpow_neg, show (t : ℝ) ^ (3 : ℤ) = (t : ℝ) ^ 3 from rfl] at hrow
  have hsq : ∑ y ∈ bandCell x t, f y ^ 2 ≤ (t : ℝ) ^ 3 * (R * criticalA t ^ 2) :=
    (inv_mul_le_iff₀ (pow_pos ht' 3)).mp hrow
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (bandCell x t) (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_bandCell, Nat.cast_pow] at hcs
  have hdiv : 1 ≤ (t : ℝ) / (v : ℝ) :=
    (one_le_div (Nat.cast_pos.mpr hv)).mpr (by exact_mod_cast hvt)
  have hpow := le_mul_of_one_le_right hc.le (Real.one_le_rpow hdiv (by linarith : 0 ≤ pLo))
  have hcomp : criticalA t ≤ ordA v / c := by
    apply (le_div_iff₀' hc).mpr
    exact ((le_div_iff₀ (hpos t)).mp (hpow.trans (hr v t hv hvt).1)).trans
      (criticalA_le_ordA hv (hpos v))
  calc
    _ ≤ (t : ℝ) ^ 3 * (Real.sqrt R * criticalA t) := by
      refine le_of_sq_le_sq (hcs.trans ?_) (by have := hpos t; positivity)
      refine (mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ (t : ℝ) ^ 3)).trans_eq ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt hR.le]
      ring
    _ ≤ (t : ℝ) ^ 3 * (Real.sqrt R * (ordA v / c)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomp (Real.sqrt_nonneg _))
        (by positivity)
    _ = _ := by ring

/-- A single half-open cell contains both test bands. Its side is comparable
to each test radius, including the rounded inner radius. -/
private lemma clock_cell {v m : ℕ} (hv : 64 ≤ v) (hm : m ≤ 64 * v) (y : Site) :
    bandSet y m ⊆ bandCell (fun i => y i - (400 * v : ℕ)) (800 * v) := by
  intro z hz
  have hmem := (Finset.mem_sdiff.mp hz).1
  rw [closedCube, Fintype.mem_piFinset] at hmem
  refine mem_bandCell_iff.mpr fun i => ?_
  have hi := Finset.mem_Icc.mp (hmem i)
  change y i - ((400 * v : ℕ) : ℤ) ≤ z i ∧
    z i < y i - ((400 * v : ℕ) : ℤ) + ((800 * v : ℕ) : ℤ)
  omega

private lemma clock_card_ratio {v m : ℕ} (hv : 64 ≤ v) (hm : v / 64 ≤ m) (y : Site) :
    ((bandSet y m).card : ℝ)⁻¹ * ((800 * v : ℕ) : ℝ) ^ 3 ≤ 102400 ^ 3 := by
  have hm' : 1 ≤ m := by omega
  have hcard : (m : ℝ) ^ 3 ≤ ((bandSet y m).card : ℝ) := by
    exact_mod_cast AppA2OrderPropA14.card_bandSet_ge y hm'
  have hpos : 0 < ((bandSet y m).card : ℝ) :=
    (pow_pos (Nat.cast_pos.mpr hm') 3).trans_le hcard
  have ht : ((800 * v : ℕ) : ℝ) ≤ (m : ℝ) * 102400 := by
    exact_mod_cast (show 800 * v ≤ m * 102400 by omega)
  rw [inv_mul_le_iff₀ hpos]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) ht 3).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

/-- Reference energy of either uniform test. Only pairs within one
enclosing cell are used, even if the finite box truncates a test. -/
private lemma clock_band_energy {Λ : Finset Site} (F : FiniteGraph Λ)
    {C H : ℝ} (hC : 0 < C) (hH : 0 < H) (hA : ∀ t, 0 < criticalA t)
    (y : Site) {v m : ℕ} (hv : 64 ≤ v) (hlo : v / 64 ≤ m) (hhi : m ≤ 64 * v)
    (hub : ∀ u w : Λ, supDist u.val w.val < 800 * v →
      F.pair u w ≤ C * criticalA (max 1 (supDist u.val w.val)))
    (hrow : ∀ x p : Site, p ∈ bandCell x (800 * v) →
      ∑ z ∈ bandCell x (800 * v), C * criticalA (max 1 (supDist p z)) ≤
        ((800 * v : ℕ) : ℝ) ^ 3 * (H * ordA v)) :
    F.pairMeasure (fun u => uniformWeight (bandSet y m) u.val)
        (fun u => uniformWeight (bandSet y m) u.val) ≤
      102400 ^ 3 * H * ordA v := by
  let Q := bandSet y m
  let x : Site := fun i => y i - (400 * v : ℕ)
  let w : Λ → ℝ := fun u => uniformWeight Q u.val
  have hsub : Q ⊆ bandCell x (800 * v) := clock_cell hv hhi y
  have ho := (hA v).trans_le (criticalA_le_ordA (by omega) (hA v))
  have htest (u : Λ) (hu : u.val ∈ Q) :
      ∑ z : Λ, w z * F.pair u z ≤ 102400 ^ 3 * H * ordA v := by
    have hp := hsub hu
    calc
      _ ≤ (Q.card : ℝ)⁻¹ *
          ∑ z ∈ bandCell x (800 * v), C * criticalA (max 1 (supDist u.val z)) :=
        clock_average_le hsub (F.pair u) _ (fun _ _ => mul_nonneg hC.le (hA _).le)
          (fun z hz => hub u z (bandCell_supDist_lt hp (hsub hz)))
      _ ≤ (Q.card : ℝ)⁻¹ * (((800 * v : ℕ) : ℝ) ^ 3 * (H * ordA v)) :=
        mul_le_mul_of_nonneg_left (hrow _ _ hp) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc, mul_assoc (102400 ^ 3 : ℝ)]
        exact mul_le_mul_of_nonneg_right (clock_card_ratio hv hlo y) (by positivity)
  change F.pairMeasure w w ≤ _
  calc
    _ ≤ (∑ u, w u) * (102400 ^ 3 * H * ordA v) := by
      rw [FiniteGraph.pairMeasure, Finset.sum_mul]
      refine Finset.sum_le_sum fun u _ => ?_
      simp_rw [mul_assoc (w u), ← Finset.mul_sum]
      by_cases hu : u.val ∈ Q
      · exact mul_le_mul_of_nonneg_left (htest u hu) (clock_weight_nn Q _)
      · simp [w, uniformWeight, hu]
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (clock_mass_le Λ Q)

/-- Both chronological tests have uniformly bounded reference energy in
Ordered units. The constant is fixed before choosing the clock. -/
theorem clock_test_energy {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ β in 𝓝[>] criticalCoupling,
      ∀ {M k K : ℕ} (s : Stack M k K), s.β = β →
        ∀ (y : Site) (v m : ℕ), 64 ≤ v → v / 64 ≤ m → m ≤ 64 * v →
          800 * v ≤ firstExcessScale β δ →
          s.F.pairMeasure (fun u => uniformWeight (bandSet y m) u.val)
            (fun u => uniformWeight (bandSet y m) u.val) ≤ L * ordA v := by
  obtain ⟨C, hC, hub⟩ := stack_pair_upper h
  obtain ⟨H, hH, hrow⟩ := clock_row_bound h hC
  refine ⟨102400 ^ 3 * H, by positivity, ?_⟩
  filter_upwards [hub] with β hβ
  intro M k K s hs y v m hv hlo hhi ht
  exact clock_band_energy s.F hC hH h.critical.criticalA_pos y hv hlo hhi
    (fun u w hd => hβ s hs u w (hd.le.trans ht))
    (fun x p => hrow x p v (800 * v) (by omega) (by omega))

/-- The change from the mean over the cube to the units of Ordered
can only reduce the zero-extended loss. -/
theorem ordLoss_le_loss (s : Stack M k K) {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (ζ : ℝ) (y : Site) {v : ℕ} (hv : 1 ≤ v) (D : Finset (cube M)) :
    s.ordLoss ζ y v D ≤ s.loss ζ y v D := by
  have hA := h.critical.criticalA_pos v
  have hle := criticalA_le_ordA hv hA
  have hratio := (div_le_one (hA.trans_le hle)).mpr hle
  unfold ordLoss
  exact (add_le_add_right (mul_le_of_le_one_left
    (sub_nonneg.mpr (s.loss_ge_one h ζ y v D)) hratio) 1).trans_eq (add_sub_cancel _ _)

private lemma clock_small {C a b : ℝ} (hC : 0 < C) (ha : 0 < a) (hb : 0 < b) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ v : ℕ, 1 ≤ v →
      27 * (C * ((⌊η * (v : ℝ)⌋₊ : ℝ) / v) ^ a) ≤ b := by
  let z := b / (27 * C)
  have hz : 0 < z := by unfold z; positivity
  let η := min 1 (z ^ a⁻¹)
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η, hη, min_le_left _ _, ?_⟩
  intro v hv
  have hr : (⌊η * (v : ℝ)⌋₊ : ℝ) / v ≤ z ^ a⁻¹ :=
    ((div_le_iff₀ (Nat.cast_pos.mpr hv)).mpr (Nat.floor_le
      (by positivity : 0 ≤ η * (v : ℝ)))).trans (min_le_right _ _)
  have hp := Real.rpow_le_rpow (by positivity) hr ha.le
  rw [Real.rpow_inv_rpow hz.le ha.ne'] at hp
  rw [← mul_assoc]
  exact (le_div_iff₀' (by positivity : 0 < 27 * C)).mp hp

private lemma clock_weight_mem {Q : Finset Site} {z : Site}
    (hz : uniformWeight Q z ≠ 0) : z ∈ Q := by
  by_contra h
  exact hz (ite_eq_right h)

/-- LowTemp v4, Lemma 3.17, the conditional mean for a single step
(lines 3405–3412). The surviving set S is arbitrary. The threshold for
Ordered (A.5) covers both the given loss and the two reference energies.
The factor 27 is absorbed before fixing η, as in the paper, Lemma B.4. -/
theorem single_band_clock {Δ E δ ζ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (ho : OrderedClock δ ζ) (Mloss D d : ℝ) (hM : 1 ≤ Mloss) (hd : 0 < d) :
    ∃ η c : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < c ∧
      ∀ᶠ β in 𝓝[>] criticalCoupling, 0 ≤ β →
        ∀ {M k K r R : ℕ} (s : Stack M k K) [LinearOrder (cube M)], s.β = β →
          (r : ℝ) ≤ c * (firstExcessScale β δ : ℝ) → 3000 ≤ R →
          s.Window (ordFirstExcessScale β (δ / 8)) r R η →
          ∀ (j : Band k K) (S : Finset (cube M)),
            s.loss ζ (s.y j.1) (s.radius j) (Finset.univ \ S) ≤ Mloss →
            (∑ T, bandKernel (activeW s.F) ((s.band j).subtype (· ∈ cube M))
                (clockUnit η (s.radius j)) S T * s.pairRatio j (Finset.univ \ T)) ≤
              d * Real.exp (-(16 * (D + 3))) := by
  obtain ⟨L, _, henergy⟩ := clock_test_energy h
  obtain ⟨C, a, hC, ha, hclock⟩ := ho (max Mloss L) (hM.trans (le_max_left _ _))
  obtain ⟨η, hη, hη₁, hsmall⟩ := clock_small hC ha
    (mul_pos hd (Real.exp_pos (-(16 * (D + 3)))))
  obtain ⟨_, _, htime⟩ := clock_units h η hη hη₁
  refine ⟨η, 1, hη, hη₁, zero_lt_one, ?_⟩
  filter_upwards [henergy, hclock] with β heβ hcβ
  intro hβ M k K r R s inst hs hr hR w j S hloss
  subst β
  let v := s.radius j
  let y := s.y j.1
  have hv : 64 ≤ v := by
    have hmin := s.radius_min j
    have hρ := w.mark_pos
    norm_num at hmin
    unfold v
    omega
  have hv' : 1 ≤ v := by omega
  have hfit : 160 * (64 * v) ≤ r := w.auxRadius_fit hR (j, 2)
  have hbulk : 512000 * v ≤ ordFirstExcessScale s.β (δ / 8) := by
    have := w.bulk
    omega
  have hscale : 800 * v ≤ firstExcessScale s.β δ := by
    rw [one_mul] at hr
    exact (show 800 * v ≤ r by omega).trans (Nat.cast_le.mp hr)
  let test := fun (m : ℕ) (u : cube M) => uniformWeight (bandSet y m) u.val
  have he (m : ℕ) (hm : v / 64 ≤ m) (hm' : m ≤ 64 * v) :
      s.F.pairMeasure (test m) (test m) ≤ max Mloss L * ordA v := by
    have hA := h.critical.criticalA_pos v
    exact (heβ s rfl y v m hv hm hm' hscale).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (hA.trans_le (criticalA_le_ordA hv' hA)).le)
  have hi (u : cube M) (hu : test (v / 64) u ≠ 0) : supDist u.val y ≤ v := by
    have hm : u.val ∈ bandSet y (v / 64) := clock_weight_mem hu
    have hu' : supDist u.val y ≤ 6 * (v / 64) :=
      (auxBand_dist (s := s) (i := (j, 0)) (x := u.val) hm).2
    omega
  have hout (u : cube M) (hu : test (64 * v) u ≠ 0) :
      8 * v ≤ supDist u.val y ∧ supDist u.val y ≤ 512 * v := by
    have hm : u.val ∈ bandSet y (64 * v) := clock_weight_mem hu
    have hu' : 2 * (64 * v) ≤ supDist u.val y ∧ supDist u.val y ≤ 6 * (64 * v) :=
      auxBand_dist (s := s) (i := (j, 2)) (x := u.val) hm
    omega
  have hl := (s.ordLoss_le_loss h ζ y hv' (Finset.univ \ S)).trans
    (hloss.trans (le_max_left Mloss L))
  obtain ⟨ht, htv, _, _⟩ := htime v hv' (w.min_time j)
  have hmean := hcβ hβ (M := M) y (w.adm j.1) v hv' hbulk (Finset.univ \ S)
    (test (v / 64)) (test (64 * v))
    (fun _ => clock_weight_nn _ _) (fun _ => clock_weight_nn _ _)
    (clock_mass_le _ _) (clock_mass_le _ _) hi hout
    (he _ le_rfl (by omega)) (he _ (by omega) le_rfl) hl _ ht htv
  rw [show Finset.univ \ (Finset.univ \ S) = S by ext; simp] at hmean
  have hA := h.critical.criticalA_pos v
  simp only [pairRatio, ← mul_div_assoc, ← Finset.sum_div]
  apply (div_le_iff₀ hA).mpr
  refine hmean.trans ?_
  calc
    _ ≤ C * ((⌊η * (v : ℝ)⌋₊ : ℝ) / v) ^ a * (27 * criticalA v) :=
      mul_le_mul_of_nonneg_left (ordA_bounds hv' hA).2 (by positivity)
    _ = 27 * (C * ((⌊η * (v : ℝ)⌋₊ : ℝ) / v) ^ a) * criticalA v := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hsmall v hv') hA.le

end Stack
end IsingOrderedGap.AppBB10
