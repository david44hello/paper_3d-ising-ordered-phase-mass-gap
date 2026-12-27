-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_B4Source
public import IsingOrderedGap.Proofs.AppA_B4ManyTubes
import IsingOrderedGap.Proofs.Sec3_ThreeLawsComparison
import all IsingOrderedGap.Proofs.AppA_A3BandCut
import all IsingOrderedGap.Proofs.AppA_Identities

/-! # Appendix A.1, B4. Source loads for the inner and ordinary exterior families

The first component costs at most its full pair weight. The second contributes
two pins in the original graph. For exterior marks, summing the one-point
normalizations recovers the normalization of the entire measure.
-/

@[expose] public section

open scoped Classical
open Filter Topology Finset

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppAFull IsingOrderedGap.AppBB10

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Forget the exclusion of both second-arm endpoints. -/
lemma available_le_pair [LinearOrder V] (F : FiniteGraph V) (x a y b : V) :
    available F x a y b ≤ F.pair x a := by
  obtain ⟨rc⟩ := exists_randomCurrentModel F
  rw [available, arm, ← rc.compWeight_sum_eq_pair x a]
  refine sum_le_sum fun D _ => ?_
  rw [activeW_univ F rc]
  split
  · exact le_rfl
  · exact rc.compWeight_nonneg x a D

/-- Integrating the single-mark normalizations against an arbitrary measure. -/
lemma sum_pairMeasure_atoms (F : FiniteGraph V) (μ α : V → ℝ) :
    (∑ a, α a * F.pairMeasure μ (fun v => if v = a then 1 else 0)) =
      F.pairMeasure μ α := by
  simp [FiniteGraph.pairMeasure, mul_ite, ite_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The second exterior measure need not have mass one or positive pair weight. -/
lemma source_pin_far_sum_at {β δ cstar C : ℝ} (hrows : SourceRowsAt β δ cstar C)
    (F : FiniteGraph V) (ι : Site → Option V) (z : Site) (C₂ r : ℕ) (α : V → ℝ)
    (hC₂ : 60 ≤ C₂) (hr : 20 ≤ r)
    (hscale : ((C₂ * r : ℕ) : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ))
    (hf : IsHomogeneousInCube F ι β z (C₂ * r)) (hα : ∀ b, 0 ≤ α b)
    (hout : ∀ u ∈ closedCube z (2 * r), ∀ v, ι u = some v → α v = 0) :
    (∑ b, α b * pin F (univ \ O₀ ι z r) b) ≤
      C * F.pairMeasure (embeddedUniform ι (closedCube z r)) α / √(criticalA r) := by
  let μ := embeddedUniform ι (closedCube z r)
  calc
    _ ≤ ∑ b, α b * (C * F.pairMeasure μ (fun v => if v = b then 1 else 0) /
          √(criticalA r)) := by
      refine sum_le_sum fun b _ => ?_
      by_cases hb : α b = 0
      · simp [hb]
      refine mul_le_mul_of_nonneg_left
        (source_pin_far_at hrows F ι z C₂ r hC₂ hr hscale hf b ?_) (hα b)
      rintro ⟨u, hu, he⟩
      exact hb (hout u hu b he)
    _ = _ := by
      rw [← sum_pairMeasure_atoms F μ α, Finset.mul_sum, Finset.sum_div]
      exact sum_congr rfl fun _ _ => by ring

/-- Separate the two far sums before averaging over the possibly dependent
near marks. The bounds on the first row and the near pin need only hold on
the support of the joint law. -/
lemma ordinary_load_le [LinearOrder V] (F : FiniteGraph V) (N O : Finset V)
    (η : V → V → ℝ) (α₁ α₂ : V → ℝ) {A B D : ℝ}
    (hη : ∀ x y, 0 ≤ η x y) (sη : ∑ x, ∑ y, η x y = 1)
    (h₁ : ∀ a, 0 ≤ α₁ a) (h₂ : ∀ b, 0 ≤ α₂ b)
    (hxy : ∀ x y, η x y ≠ 0 →
      (∑ a, α₁ a * F.pair x a) ≤ A ∧ pin F (univ \ N) y ≤ B)
    (hfar : (∑ b, α₂ b * pin F (univ \ O) b) ≤ D) :
    (∑ x, ∑ y, ∑ a, ∑ b, η x y * α₁ a * α₂ b *
      (available F x a y b * sources F N O y b)) ≤ A * (B * D) := by
  have hd : 0 ≤ ∑ b, α₂ b * pin F (univ \ O) b :=
    sum_nonneg fun b _ => mul_nonneg (h₂ b) (pin_nonneg _ _ _)
  calc
    _ ≤ ∑ x, ∑ y, η x y * (A * (B * D)) := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      by_cases hz : η x y = 0
      · simp [hz]
      obtain ⟨ha, hb⟩ := hxy x y hz
      have ha₀ : 0 ≤ ∑ a, α₁ a * F.pair x a :=
        sum_nonneg fun a _ => mul_nonneg (h₁ a) (fg_pair_nonneg _ _ _)
      have hb₀ := pin_nonneg F (univ \ N) y
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (mul_le_mul ha (mul_le_mul hb hfar hd (hb₀.trans hb))
          (mul_nonneg hb₀ hd) (ha₀.trans ha)) (hη x y))
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (available_le_pair F x a y b) (sources_nn F N O y b))
        (mul_nonneg (mul_nonneg (hη x y) (h₁ a)) (h₂ b))).trans_eq ?_
      unfold sources pin
      ring
    _ = _ := by simp_rw [← Finset.sum_mul, sη, one_mul]

omit [DecidableEq V] in
private lemma ordinary_average_le {μ : V → ℝ} (f : V → ℝ) {D : ℝ}
    (hμ : ∀ a, 0 ≤ μ a) (sμ : ∑ a, μ a = 1) (hf : ∀ a, μ a ≠ 0 → f a ≤ D) :
    (∑ a, μ a * f a) ≤ D := by
  calc
    _ ≤ ∑ a, μ a * D := by
      refine sum_le_sum fun a _ => ?_
      by_cases ha : μ a = 0
      · simp [ha]
      exact mul_le_mul_of_nonneg_left (hf a ha) (hμ a)
    _ = _ := by rw [← Finset.sum_mul, sμ, one_mul]

private lemma ordinary_sqrt_le {A q H : ℝ} {m₀ r : ℕ}
    (hA : 0 < A) (hq : 0 ≤ q) (hq' : q ≤ 2) (hr : 0 < criticalA r)
    (hratio : criticalA m₀ / criticalA r ≤ A * ((r : ℝ) / m₀) ^ q)
    (hH : 2 ≤ H) (hrm : (r : ℝ) / m₀ ≤ 2 * H) :
    √(criticalA m₀) ≤ √A * H ^ 2 * √(criticalA r) := by
  have h2 : 2 * H ≤ H ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hH (zero_le_two.trans hH)
  have hp : ((r : ℝ) / m₀) ^ q ≤ (H ^ 2) ^ 2 := by
    refine (Real.rpow_le_rpow (by positivity) (hrm.trans h2) hq).trans ?_
    simpa only [Real.rpow_two] using
      Real.rpow_le_rpow_of_exponent_le (show 1 ≤ H ^ 2 by nlinarith only [hH]) hq'
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt hA.le, Real.sq_sqrt hr.le]
  exact (div_le_iff₀ hr).mp (hratio.trans (mul_le_mul_of_nonneg_left hp hA.le))

private lemma ordinary_shell_separation {x a z : Site} {m₀ r : ℕ}
    (hmr : 200 * m₀ ≤ r) (hx : x ∈ closedCube z m₀) (ha : a ∉ closedCube z (r / 4)) :
    r ≤ 5 * max 1 (supDist x a) := by
  have hx' := (mem_closedCube_iff_supDist _ _ _).mp hx
  have ha' := mt (mem_closedCube_iff_supDist z a (r / 4)).mpr ha
  have htri := supDist_triangle_bc a x z
  rw [supDist_symm_bc a x] at htri
  omega

/-- Loads at one temperature, in the same order of marks as the two-component
families. The exterior weights only have a support and a sign condition. -/
def OrdinaryLoadBounds (β scale C : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]
    (F : FiniteGraph V) (ι : Site → Option V) (z : Site) (C₂ r m₀ : ℕ) (H : ℝ),
    60 ≤ C₂ → 20 ≤ r → ((C₂ * r : ℕ) : ℝ) ≤ scale →
    IsHomogeneousInCube F ι β z (C₂ * r) →
    1 ≤ m₀ → 200 * m₀ ≤ r → 2 ≤ H → (r : ℝ) / m₀ ≤ 2 * H →
    let N := N₀ ι z m₀
    let O := O₀ ι z r
    (∀ π₁ π₂ ν₁ ν₂ : V → ℝ,
      (∀ x, 0 ≤ π₁ x) → (∀ y, 0 ≤ π₂ y) → (∀ a, 0 ≤ ν₁ a) → (∀ b, 0 ≤ ν₂ b) →
      (∑ x, π₁ x = 1) → (∑ y, π₂ y = 1) → (∑ a, ν₁ a = 1) → (∑ b, ν₂ b = 1) →
      (∀ x, π₁ x ≠ 0 → Within ι z m₀ x) → (∀ y, π₂ y ≠ 0 → Within ι z m₀ y) →
      (∀ a, ν₁ a ≠ 0 → Within ι z (2 * r) a ∧ ¬ Within ι z (r / 4) a) →
      (∀ b, ν₂ b ≠ 0 → Within ι z (2 * r) b ∧ ¬ Within ι z (r / 4) b) →
      (∑ x, ∑ y, ∑ a, ∑ b, π₁ x * π₂ y * ν₁ a * ν₂ b *
        (available F x a y b * sources F N O y b)) ≤ C * H ^ 2 * criticalA r ^ 2) ∧
    (∀ (η : V → V → ℝ) (α₁ α₂ : V → ℝ),
      (∀ x y, 0 ≤ η x y) → (∑ x, ∑ y, η x y = 1) →
      (∀ x y, η x y ≠ 0 → Within ι z m₀ x ∧ Within ι z m₀ y) →
      (∀ a, 0 ≤ α₁ a) → (∀ b, 0 ≤ α₂ b) →
      (∀ u ∈ closedCube z (2 * r), ∀ v, ι u = some v → α₁ v = 0 ∧ α₂ v = 0) →
      let μ := embeddedUniform ι (closedCube z r)
      (∑ x, ∑ y, ∑ a, ∑ b, η x y * α₁ a * α₂ b *
        (available F x a y b * sources F N O y b)) ≤
          C * H ^ 2 * (F.pairMeasure μ α₁ * F.pairMeasure μ α₂))

/-- A common scale and constant for the two ordinary loads. The inner
estimate uses (J1) across the gap between the supports. The exterior
estimate uses the row and the pinned-mean conclusions of A.4 separately. -/
theorem ordinary_load_bounds {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hrows : SourceRows δ) :
    ∃ cstar C : ℝ, 0 < cstar ∧ 0 < C ∧
      ∀ᶠ β in 𝓝[>] criticalCoupling,
        OrdinaryLoadBounds β (cstar * (firstExcessScale β δ : ℝ)) C := by
  obtain ⟨p, hp, hpΔ⟩ :=
    exists_between (show (1 : ℝ) < 2 * Δ by linarith only [h.critical.delta_gt])
  obtain ⟨q, hΔq, hq⟩ :=
    exists_between (show 2 * Δ < 3 / 2 by linarith only [h.critical.delta_lt])
  obtain ⟨c, A, hc, hA, _, hratio⟩ := h.critical.critical_pair_bounds p q hp hpΔ hΔq hq
  obtain ⟨c₁, _, M, _, _, _, hc₁, _, hM, _, _, _, hhom⟩ :=
    hom15_cell_bounds h hp (hpΔ.trans hΔq) hq hc hA hratio
  obtain ⟨t, a, L, _, _, ha, _, _, hcomp⟩ :=
    Sec3ThreeLawsComparison.exists_criticalA_ratio_bound h.critical
  let K := max a⁻¹ (L * (5 : ℝ) ^ t)
  have hK : 0 < K := (inv_pos.mpr ha).trans_le (le_max_left _ _)
  have hfive (r d : ℕ) (hr : 1 ≤ r) (hd : r ≤ 5 * d) :
      criticalA d ≤ K * criticalA r :=
    hcomp 5 (by norm_num) r d hr (by omega) (by exact_mod_cast hd)
  obtain ⟨c₂, B, hc₂, hB, hpins⟩ := source_pin_bounds h
  obtain ⟨c₃, R, hc₃, _, hrow⟩ := hrows
  let D := B * √A
  let I := M * K * (D * B)
  let W := R * (D * R)
  have hI : 0 < I := by dsimp [I, D]; positivity
  refine ⟨min c₁ (min c₂ c₃), max I W, lt_min hc₁ (lt_min hc₂ hc₃),
    hI.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hhom, hpins, hrow] with β hh hpin hrowsβ
  intro V _ _ _ F ι z C₂ r m₀ H hC₂ hr hscale hf hm hmr hH hrm N O
  have hsize {s : ℝ} (hs : min c₁ (min c₂ c₃) ≤ s) :=
    hscale.trans (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _))
  obtain ⟨hN, hO⟩ := hpin F ι z C₂ r hC₂ hr
    (hsize ((min_le_right _ _).trans (min_le_left _ _))) hf
  have hAr := h.critical.criticalA_pos r
  have hsqrt := ordinary_sqrt_le hA (by linarith only [hp, hpΔ, hΔq])
    (by linarith only [hq]) hAr (hratio m₀ r hm (by omega)).2 hH hrm
  have hnear (y : V) (hy : Within ι z m₀ y) :
      pin F (univ \ N) y ≤ D * H ^ 2 * √(criticalA r) := by
    refine (hN m₀ hm hmr y hy).trans
      ((mul_le_mul_of_nonneg_left hsqrt (zero_le_one.trans hB)).trans_eq ?_)
    dsimp only [D]
    ring
  have enlarge {k u : ℝ} (hk : k ≤ max I W) (hu : 0 ≤ u) :
      k * H ^ 2 * u ≤ max I W * H ^ 2 * u :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (sq_nonneg _)) hu
  constructor
  · intro π₁ π₂ ν₁ ν₂ hπ₁ hπ₂ hν₁ hν₂ sπ₁ sπ₂ sν₁ sν₂ p₁ p₂ n₁ n₂
    have h60 := Nat.mul_le_mul_right r hC₂
    have hpair := (hh.2 F ι z r (by omega)
      ((Nat.cast_le.mpr (by omega : 15 * r ≤ C₂ * r)).trans (hsize (min_le_left _ _)))
      (isHomogeneousInCube_mono (by omega)
        (AppA1Local261GProof.closedCube_mono z (by omega)) hf)).1
    have sπ : ∑ x, ∑ y, π₁ x * π₂ y = 1 := by
      simp_rw [← Finset.mul_sum, sπ₂, mul_one, sπ₁]
    have hxy (x y : V) (he : π₁ x * π₂ y ≠ 0) :
        (∑ a, ν₁ a * F.pair x a) ≤ M * K * criticalA r ∧
        pin F (univ \ N) y ≤ D * H ^ 2 * √(criticalA r) := by
      refine ⟨ordinary_average_le (F.pair x) hν₁ sν₁ ?_,
        hnear y (p₂ y (right_ne_zero_of_mul he))⟩
      intro v hv
      obtain ⟨u, hu, hux⟩ := p₁ x (left_ne_zero_of_mul he)
      obtain ⟨⟨w, hw, hwv⟩, hout⟩ := n₁ v hv
      have hsep := ordinary_shell_separation hmr hu (fun hq => hout ⟨w, hq, hwv⟩)
      rw [mul_assoc]
      exact (hpair u (AppA1Local261GProof.closedCube_mono z (by omega) hu)
        w (AppA1Local261GProof.closedCube_mono z (by omega) hw) x v hux hwv).trans
          (mul_le_mul_of_nonneg_left (hfive r _ (by omega) hsep) hM.le)
    have hfar := ordinary_average_le (pin F (univ \ O)) hν₂ sν₂
      (fun b hb => hO b (n₂ b hb).1 (n₂ b hb).2)
    refine (ordinary_load_le F N O (fun x y => π₁ x * π₂ y) ν₁ ν₂
      (fun x y => mul_nonneg (hπ₁ x) (hπ₂ y)) sπ hν₁ hν₂ hxy hfar).trans ?_
    refine le_trans (le_of_eq ?_) (enlarge (le_max_left _ _) (sq_nonneg _))
    rw [mul_mul_mul_comm (D * H ^ 2) _ B _, Real.mul_self_sqrt hAr.le]
    dsimp only [I]
    ring
  · intro η α₁ α₂ hη sη pη h₁ h₂ hout μ
    have hscale₃ := hsize ((min_le_right _ _).trans (min_le_right _ _))
    have hfirst := (hrowsβ F ι z C₂ r α₁ hC₂ hr hscale₃ hf h₁
      (fun u hu v he => (hout u hu v he).1)).1
    have hfar := source_pin_far_sum_at hrowsβ F ι z C₂ r α₂ hC₂ hr hscale₃ hf h₂
      (fun u hu v he => (hout u hu v he).2)
    have hxy (x y : V) (he : η x y ≠ 0) :
        (∑ a, α₁ a * F.pair x a) ≤ R * F.pairMeasure μ α₁ ∧
        pin F (univ \ N) y ≤ D * H ^ 2 * √(criticalA r) := by
      obtain ⟨⟨u, hu, hux⟩, hy⟩ := pη x y he
      exact ⟨(hfirst u x (AppA1Local261GProof.closedCube_mono z (by omega) hu) hux).2,
        hnear y hy⟩
    have hμ (α : V → ℝ) (hα : ∀ v, 0 ≤ α v) : 0 ≤ F.pairMeasure μ α :=
      sum_nonneg fun u _ => sum_nonneg fun v _ =>
        mul_nonneg (mul_nonneg (embeddedUniform_nonneg _ _ u) (hα v)) (fg_pair_nonneg F u v)
    refine (ordinary_load_le F N O η α₁ α₂ hη sη h₁ h₂ hxy hfar).trans ?_
    refine le_trans (le_of_eq ?_) (enlarge (le_max_right _ _) (mul_nonneg (hμ α₁ h₁) (hμ α₂ h₂)))
    rw [mul_assoc (D * H ^ 2), mul_div_cancel₀ _ (Real.sqrt_pos.mpr hAr).ne']
    dsimp only [W, μ]
    ring

end IsingOrderedGap.AppAB4
