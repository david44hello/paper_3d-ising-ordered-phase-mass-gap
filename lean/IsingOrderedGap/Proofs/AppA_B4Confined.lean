-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_B4Proj
public import IsingOrderedGap.Proofs.AppB_B10Tail
public import IsingOrderedGap.Proofs.AppA_A3DSS
public import Mathlib.Algebra.QuadraticDiscriminant
import all IsingOrderedGap.Proofs.AppA_A3BandCut

/-! # Appendix A.1, B4. Confinement of the new arm (LowTemp, Lemma A.7)

All component masses use the active vertices, including on the diagonal.
The hit kernel is built by exposing the vacuum components at successive
target sites. Each increment is a positive rank-one kernel. -/

@[expose] public section

open scoped Classical
open Filter Topology

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppAB6 IsingOrderedGap.AppBB10 IsingOrderedGap.AppAFull

variable {V : Type} [Fintype V] [DecidableEq V]

def hits (B : Finset V) : Event V := fun C => ¬ Disjoint C B

lemma arm_hits_add_avoid (W : Law V) (S B : Finset V) (i j : V) :
    arm W S i j (hits B) + arm W S i j (avoid B) = arm W S i j (all V) := by
  rw [arm_all, arm, arm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun C _ => ?_
  by_cases h : Disjoint C B <;> simp [hits, avoid, h]

section Hit

variable [LinearOrder V] (F : FiniteGraph V)

/-- The single-site visit identity, including missing rows. -/
theorem arm_visit (S : Finset V) (i j g : V) :
    arm (activeW F) S i j (fun C => g ∈ C) =
      F.pairDeleted (Finset.univ \ S) i g * F.pairDeleted (Finset.univ \ S) j g := by
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · by_cases hg : g ∈ S
      · let J := F.deleteVertices (Finset.univ \ S)
        obtain ⟨rc⟩ := exists_randomCurrentModel J
        have hc := rc.switching_cov i g j g
        have hz : (∑ C, rc.compWeight i g C * J.pairDeleted C g j) = 0 := by
          refine Finset.sum_eq_zero fun C _ => ?_
          by_cases h : g ∈ C
          · simp [FiniteGraph.pairDeleted, h]
          · rw [rc_compWeight_eq_edge J rc, compWeightEdge_eq_Ψ_pair]
            simp [h]
        rw [hz, add_zero] at hc
        have he : (fun σ : V → Bool => spin (σ i) * spin (σ g) * (spin (σ j) * spin (σ g))) =
            (fun σ => spin (σ i) * spin (σ j)) := by
          funext σ
          rw [mul_mul_mul_comm, spin_mul_self, mul_one]
        unfold FiniteGraph.cov gibbsCov at hc
        rw [he] at hc
        change J.pair i j - J.pair i g * J.pair j g = _ at hc
        simp only [FiniteGraph.pairDeleted, Finset.mem_sdiff, Finset.mem_univ, hi, hj, hg,
          not_true_eq_false, and_false, or_self, ite_false]
        change arm (activeW F) S i j _ = J.pair i g * J.pair j g
        have heq : J.pair i g * J.pair j g =
            J.pair i j - ∑ C, rc.compWeight i j C * J.pairDeleted C g g := by
          rw [← hc, sub_sub_cancel]
        rw [heq, ← rc.compWeight_sum_eq_pair i j, ← Finset.sum_sub_distrib]
        unfold arm
        refine Finset.sum_congr rfl fun C _ => ?_
        rw [activeW, ite_eq_left (show i ∈ S ∧ j ∈ S from ⟨hi,hj⟩),
          ← rc_compWeight_eq_edge J rc]
        by_cases h : g ∈ C <;> simp [FiniteGraph.pairDeleted, h, fg_pair_self]
      · have hz : arm (activeW F) S i j (fun C => g ∈ C) = 0 := by
          refine Finset.sum_eq_zero fun C _ => ?_
          split
          · rename_i h
            by_contra hn
            exact hg (((activeW_vacantCut F).support hn).2.2 h)
          · rfl
        simp [hz, FiniteGraph.pairDeleted, hg]
    · simp [arm, activeW, FiniteGraph.pairDeleted, hj]
  · simp [arm, activeW, FiniteGraph.pairDeleted, hi]

private lemma arm_hits_insert (S B : Finset V) (i j g : V) :
    arm (activeW F) S i j (hits (insert g B)) =
      F.pairDeleted (Finset.univ \ S) i g * F.pairDeleted (Finset.univ \ S) j g +
        step (activeW F) g 0 (fun T => arm (activeW F) T i j (hits B)) S := by
  rw [← arm_visit]
  unfold arm
  rw [step_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun C _ => ?_
  by_cases h : hits B C
  · simp only [h, ite_true]
    have he := step_commute (activeW_vacantCut F) g 0 i j C (fun _ => 1) S
    simp only [step_one (activeW_vacuum_sum F exists_randomCurrentModel), mul_one] at he
    have hh : hits (insert g B) C := fun hd =>
      h (Disjoint.mono_right (Finset.subset_insert g B) hd)
    rw [he, ite_eq_left hh]
    split <;> simp_all only [ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add]
  · have hz : step (activeW F) g 0 (fun _ => 0) S = 0 := by simp [step]
    simp only [h, ite_false, hz, add_zero]
    have hd : Disjoint C B := of_not_not h
    simp [hits, Finset.disjoint_insert_right, hd]

private lemma hit_quadratic (S B : Finset V) (i j : V) (t : ℝ) :
    0 ≤ arm (activeW F) S i i (hits B) * (t * t) +
      (2 * arm (activeW F) S i j (hits B)) * t + arm (activeW F) S j j (hits B) := by
  induction B using Finset.induction_on generalizing S with
  | empty => simp [arm, hits]
  | insert g B _ ih =>
    rw [arm_hits_insert, arm_hits_insert, arm_hits_insert]
    have hs := step_nonneg (activeW_vacuum_nonneg F exists_randomCurrentModel) g 0
      ⟨le_rfl, zero_le_one⟩ ih S
    have hsq := sq_nonneg (F.pairDeleted (Finset.univ \ S) i g * t +
      F.pairDeleted (Finset.univ \ S) j g)
    by_cases hg : g ∈ S
    · simp only [step, ite_eq_left hg, zero_mul, zero_add, sub_zero, one_mul] at hs ⊢
      simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul,
        mul_comm _ (2 : ℝ)] at hs
      simp only [mul_assoc (2 : ℝ), ← Finset.mul_sum] at hs
      linarith only [hs, hsq]
    · simp only [step, ite_eq_right hg] at hs ⊢
      linarith only [hs, hsq]

theorem arm_hits_sq_le (S B : Finset V) (i j : V) :
    arm (activeW F) S i j (hits B) ^ 2 ≤
      arm (activeW F) S i i (hits B) * arm (activeW F) S j j (hits B) := by
  have hd := discrim_le_zero (hit_quadratic F S B i j)
  unfold discrim at hd
  linarith only [hd]

private lemma arm_hits_diag (S B : Finset V) (i : V) :
    arm (activeW F) S i i (hits B) ≤
      ((F.deleteVertices (Finset.univ \ S)).condMeanOnConst B true (fun σ => spin (σ i))) ^ 2 := by
  by_cases hi : i ∈ S
  · let J := F.deleteVertices (Finset.univ \ S)
    by_cases hB : i ∈ B
    · have hm := fg_condMeanOnConst_mono (J := J) (F := J) (fun _ _ => le_rfl)
        (Finset.singleton_subset_iff.mpr hB) i
      rw [fg_condMeanOnConst_singleton, fg_pair_self] at hm
      have h := arm_hits_add_avoid (activeW F) S B i i
      rw [arm_all, activeW_vacuum_sum F exists_randomCurrentModel _ _ hi] at h
      have ha := arm_nn (activeW_nonneg F exists_randomCurrentModel) S i i (avoid B)
      change _ ≤ (J.condMeanOnConst B true (fun σ => spin (σ i))) ^ 2
      nlinarith only [h, ha, hm]
    · have hbd := (twoCurrConnectProb_bounds J i ∅ B hB).2.2
      have hdel : J.deleteVertices ∅ = J := by
        exact (show ∀ K : FiniteGraph V, K.deleteVertices ∅ = K from
          fun K => by cases K; simp [FiniteGraph.deleteVertices]) J
      rw [hdel, ← twoCurr_hit] at hbd
      refine le_trans (le_of_eq ?_) hbd
      refine Finset.sum_congr rfl fun C _ => ?_
      simp only [hits, Finset.not_disjoint_iff_nonempty_inter, activeW, hi, and_self, ite_true, J]
  · simpa [arm, activeW, hi] using sq_nonneg
      ((F.deleteVertices (Finset.univ \ S)).condMeanOnConst B true (fun σ => spin (σ i)))

/-- LowTemp, hitting and pinning, for the actual marked arm. -/
theorem arm_hits_le_pin_mul (S B : Finset V) (i j : V) :
    let J := F.deleteVertices (Finset.univ \ S)
    arm (activeW F) S i j (hits B) ≤
      J.condMeanOnConst B true (fun σ => spin (σ i)) *
      J.condMeanOnConst B true (fun σ => spin (σ j)) := by
  intro J
  apply le_of_sq_le_sq _ (mul_nonneg (fg_condMeanOnConst_nonneg J B i)
    (fg_condMeanOnConst_nonneg J B j))
  rw [mul_pow]
  exact (arm_hits_sq_le F S B i j).trans (mul_le_mul (arm_hits_diag F S B i)
    (arm_hits_diag F S B j) (arm_nn (activeW_nonneg F exists_randomCurrentModel) _ _ _ _)
    (sq_nonneg _))

end Hit

/-! ### A finite family of separating layers -/

/-- The two estimates of LowTemp (A.6). The coefficient R may be a
function of either the ordinary or the protected loss. -/
def BandPredictions (J : FiniteGraph V) (i : V) (μ : V → ℝ)
    (I : Finset ℕ) (D : ℕ → Finset V) (A R : ℝ) : Prop :=
  (I.card : ℝ)⁻¹ * ∑ t ∈ I, recEnergy J (D t) ^ 2 ≤ R / A ∧
  (I.card : ℝ)⁻¹ * ∑ t ∈ I, posPred J (D t) i ^ 2 ≤
    R * J.pairMeasure (fun v => if v = i then 1 else 0) μ ^ 2 / A

/-- The side U containing the pin may face either the interior or the exterior. -/
def PinSeparated (J : FiniteGraph V) (i : V) (P D : Finset V) : Prop :=
  ∃ U : Finset V, P ⊆ U ∧ Disjoint P D ∧ i ∉ U ∧ i ∉ D ∧
    ∀ a ∈ U, a ∉ D → ∀ b, b ∉ U → J.J a b = 0

private lemma le_avg_witness {I : Finset ℕ} (hne : I.Nonempty) (f : ℕ → ℝ)
    {a : ℝ} (h : (I.card : ℝ)⁻¹ * ∑ t ∈ I, f t ≤ a) :
    ∃ t ∈ I, f t ≤ a := by
  by_contra! hn
  have hp : (0 : ℝ) < I.card := Nat.cast_pos.mpr hne.card_pos
  have hlt := Finset.sum_lt_sum_of_nonempty hne hn
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  exact hlt.not_ge ((inv_mul_le_iff₀ hp).mp h)

/-- Minimize the sum of the two squares after scaling the first by the
band row. This also controls the product without dividing by a zero row. -/
private lemma common_layer {I : Finset ℕ} (hne : I.Nonempty) (e p : ℕ → ℝ)
    {r h : ℝ} (hr : 0 ≤ r) (hh : 0 ≤ h)
    (he : (I.card : ℝ)⁻¹ * ∑ t ∈ I, e t ^ 2 ≤ r)
    (hp : (I.card : ℝ)⁻¹ * ∑ t ∈ I, p t ^ 2 ≤ r * h ^ 2) :
    ∃ t ∈ I, e t ^ 2 ≤ 2 * r ∧ e t * p t ≤ r * h := by
  rcases hh.eq_or_lt with hz | hh
  · subst h
    obtain ⟨t, ht, ht'⟩ := le_avg_witness hne _ he
    have hi : (0 : ℝ) < I.card := Nat.cast_pos.mpr hne.card_pos
    have hs := (inv_mul_le_iff₀ hi).mp hp
    have ht0 := (Finset.single_le_sum (f := fun k => p k ^ 2)
      (fun _ _ => sq_nonneg _) ht).trans hs
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero] at ht0
    have hpt : p t = 0 := by nlinarith
    exact ⟨t, ht, by linarith, by simp [hpt]⟩
  have hsum : (I.card : ℝ)⁻¹ * ∑ t ∈ I, (h ^ 2 * e t ^ 2 + p t ^ 2) ≤ 2 * r * h ^ 2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, mul_left_comm _ (h ^ 2)]
    linarith only [hp, mul_le_mul_of_nonneg_left he (sq_nonneg h)]
  obtain ⟨t,ht,ht'⟩ := le_avg_witness hne _ hsum
  refine ⟨t,ht,le_of_mul_le_mul_left ?_ (sq_pos_of_pos hh),le_of_mul_le_mul_left ?_ hh⟩
  · linarith only [ht', sq_nonneg (p t)]
  · linarith only [ht', sq_nonneg (h * e t - p t)]

/-- The pin estimate in Lemma A.7 from simultaneous second-moment control. -/
theorem pin_le_of_predictions (hpos : HuangPositivePrediction) (J : FiniteGraph V)
    (i : V) (μ : V → ℝ) (P : Finset V) (I : Finset ℕ) (D : ℕ → Finset V)
    {A R u : ℝ} (hA : 0 < A) (hR : 0 ≤ R) (hu : 0 ≤ u) (hμ : ∀ v, 0 ≤ μ v)
    (hne : I.Nonempty) (hpred : BandPredictions J i μ I D A R)
    (hsep : ∀ t ∈ I, PinSeparated J i P (D t))
    (hpin : ∀ t ∈ I, ∀ v ∈ D t, J.condMeanOnConst P true (fun σ => spin (σ v)) ≤ u)
    (hsmall : 8 * R * u ^ 2 ≤ A) :
    J.condMeanOnConst P true (fun σ => spin (σ i)) ≤
      4 * u * (R / A) * J.pairMeasure (fun v => if v = i then 1 else 0) μ := by
  let h := J.pairMeasure (fun v => if v = i then 1 else 0) μ
  have hh : 0 ≤ h := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (ite_nonneg zero_le_one le_rfl) (hμ b)) (fg_pair_nonneg J a b)
  have hp : (I.card : ℝ)⁻¹ * ∑ t ∈ I, posPred J (D t) i ^ 2 ≤ R / A * h ^ 2 := by
    rw [div_mul_eq_mul_div]
    exact hpred.2
  obtain ⟨t,ht,he,hp'⟩ := common_layer hne _ _ (div_nonneg hR hA.le) hh hpred.1 hp
  obtain ⟨U,hU,hPD,hiU,hiD,hs⟩ := hsep t ht
  have hsm : 2 * u ^ 2 * recEnergy J (D t) ^ 2 ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * u ^ 2)).trans ?_
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hA]
    linarith only [hsmall]
  refine (lem_rj_confine hpos J U (D t) P i hu hU hPD hiU hiD hs (hpin t ht) hsm).trans ?_
  rw [mul_assoc (4 * u), mul_assoc (4 * u)]
  exact mul_le_mul_of_nonneg_left hp' (by positivity)

section Weighted

variable [LinearOrder V] (F : FiniteGraph V)

/-- An active initial mark makes the ordinary subgraph row equal to the
zero-extended row, even when the terminal distribution charges deleted sites. -/
lemma arm_all_row_eq (S : Finset V) (i : V) (hi : i ∈ S) (μ : V → ℝ) :
    (∑ v, μ v * arm (activeW F) S i v (all V)) =
      (F.deleteVertices (Finset.univ \ S)).pairMeasure (fun v => if v = i then 1 else 0) μ := by
  let J := F.deleteVertices (Finset.univ \ S)
  unfold FiniteGraph.pairMeasure
  symm
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [arm_all, activeW_sum_eq_pairDeleted F exists_randomCurrentModel]
    simp only [ite_true, one_mul]
    by_cases hv : v ∈ S
    · simp [FiniteGraph.pairDeleted, hi, hv]
    · have hne : i ≠ v := fun h => hv (h ▸ hi)
      have hz := fg_pairDeleted_eq_zero_of_sep J {v} ∅ v i
        (by simp) (by simp [hne]) (by simp) (by simp)
        (by intro a ha _ b _; simp only [Finset.mem_singleton] at ha; subst a
            simp [J, FiniteGraph.deleteVertices, hv])
      have hdel : ∀ K : FiniteGraph V, K.deleteVertices ∅ = K := by
        intro K; cases K; simp [FiniteGraph.deleteVertices]
      rw [hdel, fg_pair_symm] at hz
      simp [FiniteGraph.pairDeleted, hv, show (F.deleteVertices (Finset.univ \ S)).pair i v = 0 from hz]
  · intro a _ ha; simp [ha]
  · simp

/-- The two equivalent forms required by the cut and the protected change
of endpoint. All quantities are unnormalized weighted component masses. -/
def ConfinedArm (W : Law V) (S : Finset V) (i : V) (μ : V → ℝ) (P : Finset V) : Prop :=
  let h := ∑ v, μ v * arm W S i v (all V)
  (∑ v, μ v * arm W S i v (hits P)) ≤ 1 / 10 * h ∧
  9 / 10 * h ≤ ∑ v, μ v * arm W S i v (avoid P)

/-- LowTemp A.7 with a quantitative relative loss. -/
theorem arm_hits_le_of_predictions (hpos : HuangPositivePrediction)
    (S P : Finset V) (i : V) (μ : V → ℝ) (I : Finset ℕ) (D : ℕ → Finset V)
    {A R u : ℝ} (hA : 0 < A) (hR : 0 ≤ R) (hu : 0 ≤ u)
    (hμ : ∀ v, 0 ≤ μ v) (hmass : ∑ v, μ v ≤ 1) (hne : I.Nonempty)
    (hpred : BandPredictions (F.deleteVertices (Finset.univ \ S)) i μ I D A R)
    (hsep : ∀ t ∈ I, PinSeparated (F.deleteVertices (Finset.univ \ S)) i P (D t))
    (hpin : ∀ v, μ v ≠ 0 ∨ (∃ t ∈ I, v ∈ D t) →
      (F.deleteVertices (Finset.univ \ S)).condMeanOnConst P true (fun σ => spin (σ v)) ≤ u)
    (hsmall : 8 * R * u ^ 2 ≤ A) :
    (∑ v, μ v * arm (activeW F) S i v (hits P)) ≤
      (4 * R * u ^ 2 / A) * ∑ v, μ v * arm (activeW F) S i v (all V) := by
  by_cases hi : i ∈ S
  · let J := F.deleteVertices (Finset.univ \ S)
    let m := J.condMeanOnConst P true (fun σ => spin (σ i))
    have hm : 0 ≤ m := fg_condMeanOnConst_nonneg J P i
    have hmi := pin_le_of_predictions hpos J i μ P I D hA hR hu hμ hne hpred hsep
      (fun t ht v hv => hpin v (.inr ⟨t,ht,hv⟩)) hsmall
    rw [arm_all_row_eq F S i hi]
    calc
      _ ≤ ∑ v, μ v * (m * u) := by
        refine Finset.sum_le_sum fun v _ => ?_
        by_cases hv : μ v = 0
        · simp [hv]
        exact mul_le_mul_of_nonneg_left ((arm_hits_le_pin_mul F S P i v).trans
          (mul_le_mul_of_nonneg_left (hpin v (.inl hv)) hm)) (hμ v)
      _ ≤ m * u := by
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left (mul_nonneg hm hu) hmass
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_right hmi hu).trans (le_of_eq ?_)
        dsimp only [J]
        ring
  · simp [arm, activeW, hi]

/-- Finite-graph interface for both the ordinary and protected cuts. -/
theorem arm_confined_of_predictions (hpos : HuangPositivePrediction)
    (S P : Finset V) (i : V) (μ : V → ℝ) (I : Finset ℕ) (D : ℕ → Finset V)
    {A R u : ℝ} (hA : 0 < A) (hR : 0 ≤ R) (hu : 0 ≤ u)
    (hμ : ∀ v, 0 ≤ μ v) (hmass : ∑ v, μ v ≤ 1) (hne : I.Nonempty)
    (hpred : BandPredictions (F.deleteVertices (Finset.univ \ S)) i μ I D A R)
    (hsep : ∀ t ∈ I, PinSeparated (F.deleteVertices (Finset.univ \ S)) i P (D t))
    (hpin : ∀ v, μ v ≠ 0 ∨ (∃ t ∈ I, v ∈ D t) →
      (F.deleteVertices (Finset.univ \ S)).condMeanOnConst P true (fun σ => spin (σ v)) ≤ u)
    (hsmall : 40 * R * u ^ 2 ≤ A) :
    ConfinedArm (activeW F) S i μ P := by
  have h := arm_hits_le_of_predictions F hpos S P i μ I D hA hR hu hμ hmass hne
    hpred hsep hpin (by linarith only [hsmall, hA])
  have hs : 4 * R * u ^ 2 / A ≤ 1 / 10 := (div_le_iff₀ hA).mpr (by linarith only [hsmall])
  have hle := h.trans (mul_le_mul_of_nonneg_right hs (Finset.sum_nonneg fun v _ =>
    mul_nonneg (hμ v) (arm_nn (activeW_nonneg F exists_randomCurrentModel) _ _ _ _)))
  refine ⟨hle, ?_⟩
  have hadd := Finset.sum_congr (rfl : (Finset.univ : Finset V) = Finset.univ)
    (fun v _ => congrArg (μ v * ·) (arm_hits_add_avoid (activeW F) S P i v))
  simp only [mul_add, Finset.sum_add_distrib] at hadd
  linarith only [hle, hadd]

end Weighted

/-! ### Geometry for the two orientations of the cut -/

def confineRadii (m : ℕ) : Finset ℕ := Finset.Icc (3 * m + m / 2) (4 * m + m / 2)

def confineLayer (ι : Site → Option V) (z : Site) (m : ℕ) (i : V) (s : ℕ) : Finset V :=
  ((closedCube z (6 * m)).filter fun q => supDist q z = s).image (fun q => (ι q).getD i)

def Within (ι : Site → Option V) (z : Site) (s : ℕ) (v : V) : Prop :=
  ∃ q ∈ closedCube z s, ι q = some v

/-- The false branch includes arbitrary exterior marks. -/
def OnBandSide (ι : Site → Option V) (z : Site) (m : ℕ) (i : V) (inner : Bool) : Prop :=
  if inner then Within ι z m i else ¬ Within ι z (8 * m - 1) i

private lemma getD_eq {F : FiniteGraph V} {ι : Site → Option V} {z : Site} {R : ℕ} {β : ℝ}
    (hf : IsHomogeneousInCube F ι β z R) (i : V) {q : Site} (hq : q ∈ closedCube z R) :
    ι q = some ((ι q).getD i) := by
  have h := hf.emb_some q hq
  cases he : ι q with
  | none => simp [he] at h
  | some v => rfl

omit [Fintype V] [DecidableEq V] in
private lemma within_mono {ι : Site → Option V} {z : Site} {r s : ℕ} {v : V}
    (hrs : r ≤ s) (h : Within ι z r v) : Within ι z s v := by
  obtain ⟨x,hx,hι⟩ := h
  exact ⟨x, AppA1Local261GProof.closedCube_mono z hrs hx, hι⟩

private lemma layer_separation {F J : FiniteGraph V} {ι : Site → Option V}
    {z : Site} {m s : ℕ} {β : ℝ} (hm : 1 ≤ m) (hs : 3 * m ≤ s ∧ s ≤ 5 * m)
    (hf : IsHomogeneousInCube F ι β z (15 * m)) (hj : J.IsSubgraph F)
    (i : V) (P : Finset V)
    (h : (Within ι z (s - 1) i ∧ ∀ v ∈ P, ¬ Within ι z s v) ∨
      (¬ Within ι z s i ∧ ∀ v ∈ P, Within ι z (s - 1) v)) :
    PinSeparated J i P (confineLayer ι z m i s) := by
  let U := (closedCube z s).image (fun q => (ι q).getD i)
  let D := confineLayer ι z m i s
  have hsep : ∀ a ∈ U, a ∉ D → ∀ b, b ∉ U → J.J a b = 0 :=
    layer_separates_inner_outer F J ι β z m s i hm (by omega) hf hj
  have hDU : D ⊆ U := Finset.image_subset_image fun q hq =>
    (mem_closedCube_iff_supDist z q s).mpr (Finset.mem_filter.mp hq).2.le
  have hout (v : V) (hv : ¬ Within ι z s v) : v ∉ U := by
    rintro hvU
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hvU
    exact hv ⟨q,hq,getD_eq hf i (AppA1Local261GProof.closedCube_mono z (by omega) hq)⟩
  have hin (v : V) (hv : Within ι z (s - 1) v) : v ∈ U ∧ v ∉ D := by
    obtain ⟨x,hx,hι⟩ := hv
    refine ⟨Finset.mem_image.mpr ⟨x,AppA1Local261GProof.closedCube_mono z (by omega) hx,
      by rw [hι]; rfl⟩, ?_⟩
    intro hvD
    obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hvD
    obtain ⟨hq6,hqs⟩ := Finset.mem_filter.mp hq
    have hq15 := AppA1Local261GProof.closedCube_mono z (by omega : 6*m ≤ 15*m) hq6
    have heq := hf.emb_inj q hq15 x (AppA1Local261GProof.closedCube_mono z (by omega) hx)
      ((getD_eq hf i hq15).trans ((congrArg some he).trans hι.symm))
    subst q
    have := (mem_closedCube_iff_supDist z x (s-1)).mp hx
    omega
  rcases h with ⟨hi,hP⟩ | ⟨hi,hP⟩
  · obtain ⟨hiU,hiD⟩ := hin _ hi
    refine ⟨(Finset.univ \ U) ∪ D, fun v hv => Finset.mem_union_left _ (Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _,hout v (hP v hv)⟩), Finset.disjoint_left.mpr
      (fun v hv hd => hout v (hP v hv) (hDU hd)), by simp [hiU,hiD], hiD, ?_⟩
    intro a ha had b hb
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and] at ha hb
    rw [J.symm]
    exact hsep b (by tauto) (by tauto) a (ha.resolve_right had)
  · exact ⟨U, fun v hv => (hin v (hP v hv)).1,
      Finset.disjoint_left.mpr (fun v hv => (hin v (hP v hv)).2),
      hout i hi, fun hd => hout i hi (hDU hd), hsep⟩

private lemma side_separation {F J : FiniteGraph V} {ι : Site → Option V}
    {z : Site} {m s : ℕ} {β : ℝ} (hm : 1 ≤ m) (hs : 3 * m ≤ s ∧ s ≤ 5 * m)
    (hf : IsHomogeneousInCube F ι β z (15 * m)) (hj : J.IsSubgraph F)
    {i : V} {inner : Bool} (hi : OnBandSide ι z m i inner) (P : Finset V)
    (hP : ∀ v ∈ P, if inner then ¬ Within ι z s v else Within ι z (s-1) v) :
    PinSeparated J i P (confineLayer ι z m i s) := by
  apply layer_separation hm hs hf hj
  cases inner <;> simp only [OnBandSide, Bool.false_eq_true, ite_false, ite_true] at hi hP
  · exact .inr ⟨fun hin => hi (within_mono (by omega) hin), hP⟩
  · exact .inl ⟨within_mono (by omega) hi, hP⟩

/-! ### Application to the embedded uniform band -/

/-- A pin in the opposite far region. For inner marks this includes every
exterior vertex, whether or not it has lattice coordinates. -/
def FarExclusion (ι : Site → Option V) (z : Site) (m L : ℕ)
    (inner : Bool) (P : Finset V) : Prop :=
  ∀ v ∈ P, if inner then ¬ Within ι z (L*m) v else Within ι z (m/L) v

lemma BandPredictions.mono {J : FiniteGraph V} {i : V} {μ : V → ℝ}
    {I : Finset ℕ} {D : ℕ → Finset V} {A R R' : ℝ}
    (h : BandPredictions J i μ I D A R) (hA : 0 ≤ A) (hR : R ≤ R') :
    BandPredictions J i μ I D A R' :=
  ⟨h.1.trans (div_le_div_of_nonneg_right hR hA),
   h.2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hR (sq_nonneg _)) hA)⟩

omit [Fintype V] in
private lemma protectedBandLayer_eq_sdiff (ι : Site → Option V) (z : Site) (m : ℕ) (T : Finset V)
    (i : V) (s : ℕ) :
    protectedBandLayer ι z m T i s = confineLayer ι z m i s \ T := by
  ext v
  simp only [protectedBandLayer, protectedBandSites, confineLayer, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨q,⟨hq,hs,hT⟩,rfl⟩
    exact ⟨⟨q,⟨hq,hs⟩,rfl⟩,hT⟩
  · rintro ⟨⟨q,⟨hq,hs⟩,rfl⟩,hT⟩
    exact ⟨q,⟨hq,hs,hT⟩,rfl⟩

lemma PinSeparated.trim {J : FiniteGraph V} {i : V} {P D T : Finset V}
    (h : PinSeparated J i P D) (hT : ∀ a ∈ T, ∀ b, J.J a b = 0) :
    PinSeparated J i P (D \ T) := by
  obtain ⟨U,hU,hD,hi,hid,hs⟩ := h
  refine ⟨U,hU,hD.mono_right Finset.sdiff_subset,hi,fun ha => hid (Finset.sdiff_subset ha),?_⟩
  intro a ha had b hb
  by_cases ht : a ∈ T
  · exact hT a ht b
  · exact hs a ha (fun h => had (Finset.mem_sdiff.mpr ⟨h,ht⟩)) b hb

private lemma radii_mem {s m : ℕ} (hs : s ∈ confineRadii m) : 3*m ≤ s ∧ s ≤ 5*m := by
  have := Finset.mem_Icc.mp hs
  omega

private lemma far_separated {F J : FiniteGraph V} {ι : Site → Option V}
    {z : Site} {m L : ℕ} {β : ℝ} (hm : 1 ≤ m) (hL : 30 ≤ L)
    (hf : IsHomogeneousInCube F ι β z (15*m)) (hj : J.IsSubgraph F)
    {i : V} {inner : Bool} (hi : OnBandSide ι z m i inner)
    {P : Finset V} (hp : FarExclusion ι z m L inner P) (s : ℕ) (hs : s ∈ confineRadii m) :
    PinSeparated J i P (confineLayer ι z m i s) := by
  have hsb := radii_mem hs
  refine side_separation hm hsb hf hj hi P fun v hv => ?_
  have h := hp v hv
  have hLm := Nat.mul_le_mul_right m hL
  have hdiv := Nat.div_le_self m L
  split_ifs at h ⊢
  · exact fun hv' => h (within_mono (by omega) hv')
  · exact within_mono (by omega) h

private lemma layer_in_band {F : FiniteGraph V} {ι : Site → Option V}
    {z : Site} {m : ℕ} {β : ℝ} (hf : IsHomogeneousInCube F ι β z (15*m))
    (i v : V) (hv : embeddedUniform ι (bandSet z m) v ≠ 0 ∨
      ∃ t ∈ confineRadii m, v ∈ confineLayer ι z m i t) :
    ∃ q ∈ bandSet z m, ι q = some v := by
  rcases hv with hv | ⟨t,ht,hv⟩
  · by_contra! h
    exact hv (Finset.sum_eq_zero fun q hq => ite_eq_right (h q hq))
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨hq6,hqt⟩ := Finset.mem_filter.mp hq
  refine ⟨q, Finset.mem_sdiff.mpr ⟨hq6,?_⟩,getD_eq hf i
    (AppA1Local261GProof.closedCube_mono z (by omega) hq6)⟩
  intro hopen
  have hlt : supDist q z < 2*m := by
    have hm0 : 0 < 2*m := by
      have := (Finset.mem_Ioo.mp ((Fintype.mem_piFinset.mp hopen) 0))
      omega
    unfold supDist supNorm
    apply (Finset.sup_lt_iff hm0).mpr
    intro k _
    have hk := Finset.mem_Ioo.mp ((Fintype.mem_piFinset.mp hopen) k)
    change (q k - z k).natAbs < 2*m
    omega
  have := radii_mem ht
  omega

private lemma active_subgraph (F : FiniteGraph V) (S : Finset V) :
    (F.deleteVertices (Finset.univ \ S)).IsSubgraph F := by
  intro a b
  simp only [FiniteGraph.deleteVertices]
  split
  · exact F.nonneg _ _
  · exact le_rfl

/-- The required layer estimates may come from a modified loss with T
isolated. In particular no bound on the unprotected loss is needed here. -/
theorem arm_confined_at_band [LinearOrder V] (hpos : HuangPositivePrediction)
    (F : FiniteGraph V) (S P T : Finset V) (ι : Site → Option V) (z : Site)
    (m L : ℕ) (i : V) (inner : Bool) {β R u : ℝ}
    (hm : 1 ≤ m) (hL : 30 ≤ L) (hf : IsHomogeneousInCube F ι β z (15*m))
    (hi : OnBandSide ι z m i inner) (hp : FarExclusion ι z m L inner P)
    (hA : 0 < criticalA m) (hR : 0 ≤ R) (hu : 0 ≤ u)
    (hT : ∀ a ∈ T, ∀ b, (F.deleteVertices (Finset.univ \ S)).J a b = 0)
    (hpred : BandPredictions (F.deleteVertices (Finset.univ \ S)) i
      (embeddedUniform ι (bandSet z m)) (confineRadii m) (protectedBandLayer ι z m T i)
      (criticalA m) R)
    (hpin : ∀ q ∈ bandSet z m, ∀ v, ι q = some v →
      (F.deleteVertices (Finset.univ \ S)).condMeanOnConst P true (fun σ => spin (σ v)) ≤ u)
    (hsmall : 40 * R * u ^ 2 ≤ criticalA m) :
    ConfinedArm (activeW F) S i (embeddedUniform ι (bandSet z m)) P := by
  have hmass : ∑ v, embeddedUniform ι (bandSet z m) v ≤ 1 := by
    rcases (bandSet z m).eq_empty_or_nonempty with h | h
    · simp [h, embeddedUniform, embeddedWeight]
    exact (embeddedUniform_sum_eq_one ι _ h fun q hq => hf.emb_some q
      (AppA1Local261GProof.closedCube_mono z (by omega : 6*m ≤ 15*m)
        (Finset.mem_sdiff.mp hq).1)).le
  refine arm_confined_of_predictions F hpos S P i _ _ _ hA hR hu (embeddedUniform_nonneg _ _)
    hmass (Finset.nonempty_Icc.mpr (by omega)) hpred ?_ ?_ hsmall
  · intro s hs
    rw [protectedBandLayer_eq_sdiff]
    exact (far_separated hm hL hf (active_subgraph F S) hi hp s hs).trim hT
  · intro v hv
    obtain ⟨q,hq,he⟩ := layer_in_band hf i v (hv.imp_right (by
      rintro ⟨s,hs,hv⟩
      rw [protectedBandLayer_eq_sdiff] at hv
      exact ⟨s,hs,Finset.sdiff_subset hv⟩))
    exact hpin q hq v he

/-! ### The effect of the two far pins

The exterior target only needs a box around the observed spin. For an
interior target use the wired-patch estimate at m and 2m, since the
latter covers the portion of the band beyond radius 5m. -/

def confineRadius (m L : ℕ) (inner : Bool) : ℕ :=
  if inner then L*m else 30*m

private lemma radius_ge {m L : ℕ} (hL : 30 ≤ L) (inner : Bool) :
    30*m ≤ confineRadius m L inner := by
  unfold confineRadius
  split
  · exact Nat.mul_le_mul_right _ hL
  · exact le_rfl

private lemma band_distance {q z : Site} {m : ℕ} (hq : q ∈ bandSet z m) :
    2*m ≤ supDist q z ∧ supDist q z ≤ 6*m := by
  obtain ⟨h6,h2⟩ := Finset.mem_sdiff.mp hq
  refine ⟨?_, (mem_closedCube_iff_supDist _ _ _).mp h6⟩
  by_contra! h
  apply h2
  simp only [openCube, Fintype.mem_piFinset, Finset.mem_Ioo]
  intro k
  have hk : ((q-z) k).natAbs < 2*m := lt_of_le_of_lt
    (Finset.le_sup (f := fun j : Fin 3 => ((q-z) j).natAbs) (Finset.mem_univ k)) h
  simp only [Pi.sub_apply] at hk
  omega

private lemma self_cube (q : Site) (m : ℕ) : q ∈ closedCube q m := by
  simp [closedCube, Fintype.mem_piFinset]

private lemma exterior_pin {F J : FiniteGraph V} {ι : Site → Option V}
    {z : Site} {m L : ℕ} {β : ℝ} (hm : 1 ≤ m) (hL : 30 ≤ L)
    (hf : IsHomogeneousInCube F ι β z (L*m)) (hj : J.IsSubgraph F)
    {P : Finset V} (hP : FarExclusion ι z m L true P)
    (q : Site) (hq : q ∈ bandSet z m) (v : V) (hv : ι q = some v) :
    let d := (L-7)*m
    J.condMeanOnConst P true (fun σ => spin (σ v)) ≤
      boxMean β (closedCube q d) (boundaryField β (closedCube q d) (fun _ => 1)) q := by
  intro d
  have hLm := Nat.mul_le_mul_right m hL
  have hsub : closedCube q d ⊆ closedCube z (L*m-1) := by
    intro w hw
    have hdist := (mem_closedCube_iff_supDist _ _ _).mp hw
    have hq6 := (band_distance hq).2
    have := supDist_triangle_bc w q z
    apply (mem_closedCube_iff_supDist _ _ _).mpr
    dsimp [d] at hdist
    rw [Nat.sub_mul] at hdist
    omega
  refine fg_condMeanOnConst_le_boxMean_plus F J ι β z (L*m) (by omega) hf hj
    (closedCube q d) hsub q (self_cube q d) v hv P ?_
  intro w hw a ha hap
  have h : ¬ Within ι z (L*m) a := by simpa using hP a hap
  exact h ⟨w,AppA1Local261GProof.closedCube_mono z (by omega) (hsub hw),ha⟩

private lemma pin_ratio {p c : ℝ} (hc : 0 < c) (hp : 1 < p)
    (hA : ∀ r, 0 < criticalA r)
    (hratio : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
      c * ((b : ℝ) / (a : ℝ)) ^ p ≤ criticalA a / criticalA b)
    {a b : ℕ} {w : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hw : 0 ≤ w) (hw' : w * a ≤ b) :
    c * w ^ p * criticalA b ≤ criticalA a := by
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hle := Real.rpow_le_rpow hw ((le_div_iff₀ ha').mpr hw') (zero_le_one.trans hp.le)
  exact (le_div_iff₀ (hA b)).mp ((mul_le_mul_of_nonneg_left hle hc.le).trans (hratio a b ha hab))

/-- The pin bound is uniform in the graph outside the specified homogeneous
cube, the surviving subgraph and all far sets of the indicated orientation. -/
theorem far_pin_bounds {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) :
    ∃ cstar C p : ℝ, ∃ Lmin : ℕ, 0 < cstar ∧ 0 < C ∧ 1 < p ∧ 30 ≤ Lmin ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        ∀ {V : Type} [Fintype V] [DecidableEq V] (F J : FiniteGraph V) (ι : Site → Option V)
          (z : Site) (m L : ℕ) (inner : Bool) (P : Finset V),
          1 ≤ m → Lmin ≤ L → (inner = false → L ≤ m) →
          (confineRadius m L inner : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ) →
          IsHomogeneousInCube F ι β z (confineRadius m L inner) → J.IsSubgraph F →
          FarExclusion ι z m L inner P →
          ∃ u : ℝ, 0 ≤ u ∧ ((L : ℝ) / 2) ^ p * u ^ 2 ≤ C * criticalA m ∧
            ∀ q ∈ bandSet z m, ∀ v, ι q = some v →
              J.condMeanOnConst P true (fun σ => spin (σ v)) ≤ u := by
  let p : ℝ := (1 + 2 * Δ) / 2
  let p' : ℝ := (2 * Δ + 3 / 2) / 2
  have hp : 1 < p := by dsimp [p]; linarith [h.critical.delta_gt]
  have hpΔ : p < 2 * Δ := by dsimp [p]; linarith [h.critical.delta_gt]
  have hΔp : 2 * Δ < p' := by dsimp [p']; linarith [h.critical.delta_lt]
  have hp' : p' < 3 / 2 := by dsimp [p']; linarith [h.critical.delta_lt]
  obtain ⟨c, C, hc, hC, _, hrat⟩ :=
    h.critical.critical_pair_bounds p p' hp hpΔ hΔp hp'
  have hA := h.critical.criticalA_pos
  have hr {a b : ℕ} {w : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
      (hw : 0 ≤ w) (hw' : w * a ≤ b) :=
    pin_ratio hc hp hA (fun a b ha hb => (hrat a b ha hb).1) ha hab hw hw'
  obtain ⟨cl, _, B, hcl, _, hB, hl⟩ := h.upstream.local_est.exists_cstar
  obtain ⟨cw, M, W, hcw, _, hW, hw⟩ :=
    dss_wired_pin_bound h hp (hpΔ.trans hΔp) hp' hc hC hrat
  obtain ⟨N,hN⟩ := exists_nat_gt M
  let D := max B (max W (W / c))
  have hD : 0 < D := hB.trans_le (le_max_left _ _)
  have hWD : W ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hWD' : W / c ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨min cl cw, D ^ 2 / c, p, max 30 N, lt_min hcl hcw, by positivity,
    hp, le_max_left _ _, ?_⟩
  filter_upwards [hl, hw] with β hlβ hwβ
  intro V _ _ F J ι z m L inner P hm hL hLm hscale hf hj hP
  have h30 : 30 ≤ L := (le_max_left _ _).trans hL
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hAm := hA m
  cases inner
  · have hLm' := hLm rfl
    let s := m / L
    have hs : 1 ≤ s := (Nat.le_div_iff_mul_le (by omega : 0 < L)).mpr (by simpa using hLm')
    have hsm : s ≤ m := Nat.div_le_self _ _
    have hsL : (L : ℝ) * s ≤ m := by exact_mod_cast Nat.mul_div_le m L
    have hMs : M * s ≤ m := (mul_le_mul_of_nonneg_right
      (hN.le.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hL))) (Nat.cast_nonneg _)).trans hsL
    have hsm' : (L : ℝ) / 2 * s ≤ m := by linarith only [hsL, hm']
    have hratio := hr hs hsm (by positivity) hsm'
    have hAs := hA s
    refine ⟨D * criticalA m / √(criticalA s), by positivity, ?_, ?_⟩
    · rw [div_pow, Real.sq_sqrt hAs.le, ← mul_div_assoc, div_mul_eq_mul_div,
        div_le_div_iff₀ hAs hc]
      linarith only [mul_le_mul_of_nonneg_left hratio
        (by positivity : 0 ≤ D ^ 2 * criticalA m)]
    intro q hq v hv
    have hwpoint (r : ℕ) (hrm : m ≤ r) (hr2 : r ≤ 2*m)
        (hqr : 2*r ≤ supDist q z) (hqr' : supDist q z ≤ 5*r) :
        J.condMeanOnConst P true (fun σ => spin (σ v)) ≤ W * criticalA r / √(criticalA s) := by
      have hr30 : 15*r ≤ confineRadius m L false := by
        change 15*r ≤ 30*m
        omega
      have hscale' := (Nat.cast_le.mpr hr30 : ((15*r : ℕ) : ℝ) ≤ _).trans
        (hscale.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)))
      exact hwβ F J ι z z q r s v P (hm.trans hrm) hs (hMs.trans (Nat.cast_le.mpr hrm))
        hscale' (isHomogeneousInCube_mono (by omega)
          (AppA1Local261GProof.closedCube_mono z hr30) hf) hj
        (self_cube z r) ((mem_closedCube_iff_supDist _ _ _).mpr hqr') hqr hv
        (fun w hw => by simpa [s,Within] using hP w hw)
    obtain ⟨hlo,hhi⟩ := band_distance hq
    by_cases h5 : supDist q z ≤ 5*m
    · exact (hwpoint m le_rfl (by omega) hlo h5).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hWD hAm.le) (Real.sqrt_nonneg _))
    · refine (hwpoint (2*m) (by omega) le_rfl (by omega) (by omega)).trans
        (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      have h2 := hr (a := m) (b := 2*m) (w := 1) hm (by omega) zero_le_one
        (by rw [one_mul]; exact_mod_cast (by omega : m ≤ 2*m))
      rw [Real.one_rpow, mul_one] at h2
      have hWDc := (div_le_iff₀ hc).mp hWD'
      exact (mul_le_mul_of_nonneg_right hWDc (hA (2*m)).le).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hD.le)
  · let d := (L-7)*m
    have hd : m ≤ d := Nat.le_mul_of_pos_left m (by omega)
    have hd' : d ≤ confineRadius m L true := Nat.mul_le_mul_right m (Nat.sub_le L 7)
    have hscale' := (Nat.cast_le.mpr hd' : (d : ℝ) ≤ _).trans
      (hscale.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)))
    have hhalf : (L : ℝ) / 2 ≤ ((L-7 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 7 ≤ L)]
      have h30' : (30 : ℝ) ≤ L := by exact_mod_cast h30
      push_cast
      linarith
    have hdm : (L : ℝ) / 2 * m ≤ d := by
      dsimp [d]; rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right hhalf hm'.le
    have hratio := hr hm hd (by positivity) hdm
    have hAd := hA d
    refine ⟨D * √(criticalA d), by positivity, ?_, ?_⟩
    · rw [mul_pow, Real.sq_sqrt hAd.le, div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith only [mul_le_mul_of_nonneg_left hratio (sq_nonneg D)]
    intro q hq v hv
    exact (exterior_pin hm h30 hf hj hP q hq v hv).trans
      ((hlβ.1 q d (hm.trans hd) hscale').2.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))

/-- Uniform large-ratio version. The two layer bounds supplied on the
active graph may use any loss controlling the coefficient R. The only
condition on T is isolation in this graph. -/
theorem arm_confined_at_ratio {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hpos : HuangPositivePrediction) :
    ∃ cstar : ℝ, 0 < cstar ∧ ∀ R : ℝ, 0 ≤ R →
      ∃ L₀ : ℕ, 30 ≤ L₀ ∧ ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        ∀ {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]
          (F : FiniteGraph V) (S P T : Finset V) (ι : Site → Option V) (z : Site)
          (m L : ℕ) (i : V) (inner : Bool),
          1 ≤ m → L₀ ≤ L → (inner = false → L ≤ m) →
          (confineRadius m L inner : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ) →
          IsHomogeneousInCube F ι β z (confineRadius m L inner) →
          OnBandSide ι z m i inner → FarExclusion ι z m L inner P →
          let J := F.deleteVertices (Finset.univ \ S)
          let Vm := embeddedUniform ι (bandSet z m)
          (∀ a ∈ T, ∀ b, J.J a b = 0) →
          BandPredictions J i Vm (confineRadii m) (protectedBandLayer ι z m T i) (criticalA m) R →
          ConfinedArm (activeW F) S i Vm P := by
  obtain ⟨cstar,C,p,Lmin,hc,hC,hp,hmin,hpin⟩ := far_pin_bounds h
  refine ⟨cstar,hc,?_⟩
  intro R hR
  obtain ⟨n,hn⟩ := exists_nat_gt (2 * (40 * R * C))
  refine ⟨max Lmin n,hmin.trans (le_max_left _ _),?_⟩
  filter_upwards [hpin] with β hpinβ
  intro V _ _ _ F S P T ι z m L i inner hm hL hLm hscale hf hi hP J Vm hT hpred
  have hl : Lmin ≤ L := (le_max_left _ _).trans hL
  have h30 := hmin.trans hl
  have hf' : IsHomogeneousInCube F ι β z (15*m) := isHomogeneousInCube_mono
    (by omega) (AppA1Local261GProof.closedCube_mono z
      ((by omega : 15*m ≤ 30*m).trans (radius_ge h30 inner))) hf
  obtain ⟨u,hu,hpow,hband⟩ := hpinβ F J ι z m L inner P hm hl hLm hscale hf (active_subgraph F S) hP
  refine arm_confined_at_band hpos F S P T ι z m L i inner hm h30 hf' hi hP
    (h.critical.criticalA_pos m) hR hu hT hpred hband ?_
  have h30' : (30 : ℝ) ≤ L := by exact_mod_cast h30
  have hl1 : 1 ≤ (L : ℝ) / 2 := by linarith only [h30']
  have hl2 : 40 * R * C ≤ (L : ℝ) / 2 := by
    have hn' : (n : ℝ) ≤ L := Nat.cast_le.mpr ((le_max_right _ _).trans hL)
    linarith only [hn,hn']
  have hlarge : 40 * R * C ≤ ((L : ℝ) / 2) ^ p :=
    hl2.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hl1 hp.le)
  apply le_of_mul_le_mul_left _ hC
  linarith only [hpow,mul_le_mul_of_nonneg_right hlarge (sq_nonneg u)]

/-! ### Comparing the cell normalizations -/

private lemma loss_weight_le {r c x a b κ ν p : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hc : 0 < c) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hscale : c * (r⁻¹) ^ p ≤ a / b) (hexp : 3 + ν ≤ 2 + κ + p) :
    r ^ (2 + κ) * (x / a) ≤ c⁻¹ * (r ^ (3 + ν) * (x / b)) := by
  rw [Real.inv_rpow hr.le, ← div_eq_mul_inv] at hscale
  have h := (div_le_div_iff₀ (Real.rpow_pos_of_pos hr p) hb).mp hscale
  calc
    _ ≤ c⁻¹ * (r ^ (2 + κ + p) * (x / b)) := by
      rw [Real.rpow_add hr (2 + κ) p, mul_assoc (r ^ (2 + κ)), mul_left_comm c⁻¹ (r ^ (2 + κ))]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hr.le _)
      field_simp
      linarith only [mul_le_mul_of_nonneg_right h hx]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hr hr1 hexp) (div_nonneg hx hb.le)) (inv_nonneg.mpr hc.le)

/-- The extra power from A_m / A_u pays for the change of grid weight
from 3+ν to 2+κ. This comparison is uniform in the protected set. -/
theorem protectedBandLoss_le_bandLoss {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (F J : FiniteGraph V)
      (ι : Site → Option V) (z : Site) (m : ℕ) (T : Finset V) (ν : ℝ),
      1 ≤ m → J.IsSubgraph F → ν ≤ 5 * protectedBandExponent Δ →
      protectedBandLoss F J ι z m T (protectedBandExponent Δ) ≤ C * bandLoss F J ι z m ν := by
  let p : ℝ := (1 + 2 * Δ) / 2
  let p' : ℝ := (2 * Δ + 3 / 2) / 2
  have hp : 1 < p := by dsimp [p]; linarith [h.critical.delta_gt]
  have hpΔ : p < 2 * Δ := by dsimp [p]; linarith [h.critical.delta_gt]
  have hΔp : 2 * Δ < p' := by dsimp [p']; linarith [h.critical.delta_lt]
  have hp' : p' < 3 / 2 := by dsimp [p']; linarith [h.critical.delta_lt]
  obtain ⟨c, _, hc, _, _, hrat⟩ :=
    h.critical.critical_pair_bounds p p' hp hpΔ hΔp hp'
  have hA := h.critical.criticalA_pos
  refine ⟨max 1 c⁻¹,le_max_left _ _,?_⟩
  intro V _ _ F J ι z m T ν hm hj hν
  have hexp : 3 + ν ≤ 2 + protectedBandExponent Δ + p := by
    dsimp [protectedBandExponent,p] at *
    linarith only [hν]
  unfold protectedBandLoss bandLoss
  rw [mul_add, mul_one, Finset.mul_sum]
  refine add_le_add (le_max_left _ _) (Finset.sum_le_sum fun j hj' => ?_)
  let u := 2 ^ j
  have hu : 1 ≤ u := Nat.one_le_pow _ _ (by omega)
  have hum : u ≤ m := (Nat.pow_le_pow_right (by omega : 0 < 2)
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj'))).trans (Nat.pow_log_le_self _ (by omega))
  have hr : 0 < (u : ℝ) / m := div_pos (Nat.cast_pos.mpr hu) (Nat.cast_pos.mpr hm)
  have hr1 : (u : ℝ) / m ≤ 1 := (div_le_one (Nat.cast_pos.mpr hm)).mpr (Nat.cast_le.mpr hum)
  have hscale : c * ((u : ℝ) / m)⁻¹ ^ p ≤ criticalA u / criticalA m := by
    rw [inv_div]; exact (hrat u m hu hum).1
  let loss (x : Site) :=
    let α := embeddedUniform ι (bandCell x u)
    F.pairMeasure α α - J.pairMeasure α α
  have hnn (x : Site) : 0 ≤ loss x := sub_nonneg.mpr <|
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (fg_pair_mono hj _ _)
        (mul_nonneg (embeddedUniform_nonneg ι _ a) (embeddedUniform_nonneg ι _ b))
  change ((u : ℝ) / m) ^ (2 + protectedBandExponent Δ) *
      (∑ x ∈ protectedBandGridCorners ι z m u T, loss x / criticalA u) ≤
    max 1 c⁻¹ * (((u : ℝ) / m) ^ (3 + ν) * ∑ x ∈ bandGridCorners z m u, loss x / criticalA m)
  have hnn' (x : Site) : 0 ≤ loss x / criticalA m := div_nonneg (hnn x) (hA m).le
  calc
    _ ≤ c⁻¹ * (((u : ℝ) / m) ^ (3 + ν) *
        ∑ x ∈ protectedBandGridCorners ι z m u T, loss x / criticalA m) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => loss_weight_le hr hr1 hc (hnn x) (hA u) (hA m) hscale hexp
    _ ≤ _ := mul_le_mul (le_max_right _ _)
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun x _ _ => hnn' x)) (Real.rpow_nonneg hr.le _))
      (mul_nonneg (Real.rpow_nonneg hr.le _) (Finset.sum_nonneg fun x _ => hnn' x))
      (zero_le_one.trans (le_max_left _ _))

/-- Both averaged estimates follow from the A3 loss analysis on the
unmodified band. This form allows any initial mark on the exterior side. -/
theorem band_predictions_of_loss {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hPosPred : HuangPositivePrediction) (hVisit : HuangVisitMoments) :
    ∃ cstar P C : ℝ, 0 < cstar ∧ 1 ≤ P ∧ 0 < C ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        ∀ {V : Type} [Fintype V] [DecidableEq V] (F J : FiniteGraph V) (ι : Site → Option V)
          (z : Site) (m : ℕ) (i : V) (inner : Bool) (ν K₀ : ℝ),
          1 ≤ m → ((15 * m : ℕ) : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ) →
          IsHomogeneousInCube F ι β z (15 * m) → J.IsSubgraph F →
          OnBandSide ι z m i inner → ν ≤ 5 * protectedBandExponent Δ →
          bandLoss F J ι z m ν ≤ K₀ →
          BandPredictions J i (embeddedUniform ι (bandSet z m)) (confineRadii m)
            (confineLayer ι z m i) (criticalA m) (C * K₀ ^ P) := by
  obtain ⟨M,hM,hcmp⟩ := protectedBandLoss_le_bandLoss h
  obtain ⟨c,p,C,hc,hp,hC,hb⟩ := protected_band_predictions_15m h hPosPred hVisit
  have hM' := zero_lt_one.trans_le hM
  have hC' := zero_lt_one.trans_le hC
  refine ⟨c,p,C * M ^ p,hc,hp,by positivity,?_⟩
  filter_upwards [hb] with β hbβ
  intro V _ _ F J ι z m i inner ν K₀ hm hscale hf hj hi hν hK
  have hs : (∃ x ∈ closedCube z m, ι x = some i) ∨
      (∀ y ∈ closedCube z (8*m-1), ι y ≠ some i) := by
    cases inner <;> simp only [OnBandSide, Bool.false_eq_true, ite_true, ite_false] at hi
    · exact .inr (fun y hy he => hi ⟨y,hy,he⟩)
    · exact .inl hi
  have hle := (hcmp F J ι z m ∅ ν hm hj hν).trans (mul_le_mul_of_nonneg_left hK hM'.le)
  have hnn := zero_le_one.trans (one_le_protectedBandLoss hj h.critical.criticalA_pos ι z m ∅
    (protectedBandExponent Δ))
  have hpow := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnn hle (zero_le_one.trans hp)) hC'.le
  rw [Real.mul_rpow hM'.le (nonneg_of_mul_nonneg_right (hnn.trans hle) hM'), ← mul_assoc] at hpow
  have he : protectedBandLayer ι z m ∅ i = confineLayer ι z m i := by
    funext s; simp [protectedBandLayer_eq_sdiff]
  rw [← he]
  exact BandPredictions.mono (hbβ F J ι z m ∅ hm hscale hf hj (by simp) i i hs)
    (h.critical.criticalA_pos m).le hpow

/-- LowTemp A.7 for an ordinary bounded loss. The excluded set P can be
any subset of the opposite far region. In the inner orientation the
conclusion holds for all m ≥ 1. Only an interior pin needs L ≤ m. -/
theorem arm_confined_of_loss {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hpos : HuangPositivePrediction) (hvisit : HuangVisitMoments) :
    ∃ cstar : ℝ, 0 < cstar ∧ ∀ K₀ : ℝ, 1 ≤ K₀ →
      ∃ L₀ : ℕ, 30 ≤ L₀ ∧ ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        ∀ {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]
          (F : FiniteGraph V) (D P : Finset V) (ι : Site → Option V) (z : Site)
          (m L : ℕ) (i : V) (inner : Bool) (ν : ℝ),
          1 ≤ m → L₀ ≤ L → (inner = false → L ≤ m) →
          (confineRadius m L inner : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ) →
          IsHomogeneousInCube F ι β z (confineRadius m L inner) →
          OnBandSide ι z m i inner → FarExclusion ι z m L inner P →
          ν ≤ 5 * protectedBandExponent Δ → bandLoss F (F.deleteVertices D) ι z m ν ≤ K₀ →
          ConfinedArm (activeW F) (Finset.univ \ D) i (embeddedUniform ι (bandSet z m)) P := by
  obtain ⟨ca,hca,ha⟩ := arm_confined_at_ratio h hpos
  obtain ⟨cb,p,C,hcb,_,hC,hb⟩ := band_predictions_of_loss h hpos hvisit
  refine ⟨min ca cb,lt_min hca hcb,?_⟩
  intro K₀ hK₀
  have hR := mul_nonneg hC.le (Real.rpow_nonneg (zero_le_one.trans hK₀) p)
  obtain ⟨L₀,hL₀,ha'⟩ := ha _ hR
  refine ⟨L₀,hL₀,?_⟩
  filter_upwards [ha',hb] with β haβ hbβ
  intro V _ _ _ F D P ι z m L i inner ν hm hL hLm hscale hf hi hP hν hK
  refine haβ F (Finset.univ \ D) P ∅ ι z m L i inner hm hL hLm (hscale.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))) hf hi hP (by simp) ?_
  have hsize := (by omega : 15*m ≤ 30*m).trans (radius_ge (hL₀.trans hL) inner)
  have hscale' := (Nat.cast_le.mpr hsize : ((15*m : ℕ) : ℝ) ≤ _).trans
    (hscale.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)))
  have hf' := isHomogeneousInCube_mono (by omega : 1 ≤ 15*m)
    (AppA1Local261GProof.closedCube_mono z hsize) hf
  have he : protectedBandLayer ι z m ∅ i = confineLayer ι z m i := by
    funext s; simp [protectedBandLayer_eq_sdiff]
  have hdel := Finset.sdiff_sdiff_eq_self (Finset.subset_univ D)
  have hj := active_subgraph F (Finset.univ \ D)
  rw [hdel] at hj
  rw [hdel, he]
  exact hbβ F _ ι z m i inner ν K₀ hm hscale' hf' hj hi hν hK

/-- Confinement with an isolated protected set, obtained by applying
the protected layer estimates to the active graph. -/
theorem arm_confined_of_protected_loss {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hpos : HuangPositivePrediction) (hvisit : HuangVisitMoments) :
    ∃ cstar : ℝ, 0 < cstar ∧ ∀ K₀ : ℝ, 1 ≤ K₀ →
      ∃ L₀ : ℕ, 30 ≤ L₀ ∧ ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        ∀ {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]
          (F : FiniteGraph V) (S P T : Finset V) (ι : Site → Option V) (z : Site)
          (m L : ℕ) (i : V) (inner : Bool),
          1 ≤ m → L₀ ≤ L → (inner = false → L ≤ m) →
          (confineRadius m L inner : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ) →
          IsHomogeneousInCube F ι β z (confineRadius m L inner) →
          OnBandSide ι z m i inner → FarExclusion ι z m L inner P →
          let J := F.deleteVertices (Finset.univ \ S)
          (∀ a ∈ T, ∀ b, J.J a b = 0) →
          protectedBandLoss F J ι z m T (protectedBandExponent Δ) ≤ K₀ →
          ConfinedArm (activeW F) S i (embeddedUniform ι (bandSet z m)) P := by
  obtain ⟨ca,hca,ha⟩ := arm_confined_at_ratio h hpos
  obtain ⟨cb,p,C,hcb,hp,hC,hb⟩ := protected_band_predictions_15m h hpos hvisit
  refine ⟨min ca cb, lt_min hca hcb, ?_⟩
  intro K₀ hK₀
  have hC' := zero_le_one.trans hC
  have hR := mul_nonneg hC' (Real.rpow_nonneg (zero_le_one.trans hK₀) p)
  obtain ⟨L₀,hL₀,ha'⟩ := ha _ hR
  refine ⟨L₀,hL₀,?_⟩
  filter_upwards [ha',hb] with β haβ hbβ
  intro V _ _ _ F S P T ι z m L i inner hm hL hLm hscale hf hi hP J hT hK
  refine haβ F S P T ι z m L i inner hm hL hLm (hscale.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))) hf hi hP hT ?_
  have hsize := (by omega : 15*m ≤ 30*m).trans (radius_ge (hL₀.trans hL) inner)
  have hscale' := (Nat.cast_le.mpr hsize : ((15*m : ℕ) : ℝ) ≤ _).trans
    (hscale.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)))
  have hf' := isHomogeneousInCube_mono (by omega : 1 ≤ 15*m)
    (AppA1Local261GProof.closedCube_mono z hsize) hf
  have hj : J.IsSubgraph F := active_subgraph F S
  have hs : (∃ x ∈ closedCube z m, ι x = some i) ∨
      (∀ y ∈ closedCube z (8*m-1), ι y ≠ some i) := by
    cases inner <;> simp only [OnBandSide, Bool.false_eq_true, ite_true, ite_false] at hi
    · exact .inr (fun y hy he => hi ⟨y,hy,he⟩)
    · exact .inl hi
  have hnn := zero_le_one.trans (one_le_protectedBandLoss hj h.critical.criticalA_pos ι z m T
    (protectedBandExponent Δ))
  refine BandPredictions.mono ?_ (h.critical.criticalA_pos m).le
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnn hK (zero_le_one.trans hp)) hC')
  exact hbβ F J ι z m T hm hscale' hf' hj hT i i hs

/-! ### Protected endpoint change for the second cut -/

omit [DecidableEq V] in
/-- The loss from restricting the new endpoint is a factor 10/9. -/
theorem ConfinedArm.project {W : Law V} {S P : Finset V} {i : V} {μ : V → ℝ}
    (h : ConfinedArm W S i μ P) (j : V) {G : ℝ} (hG : 0 ≤ G)
    (hcut : arm W S i j (all V) ≤ G * ∑ v, μ v * arm W S i v (all V)) :
    arm W S i j (all V) ≤ (10 / 9 * G) * ∑ v, μ v * arm W S i v (avoid P) := by
  linarith only [hcut, mul_le_mul_of_nonneg_left h.2 hG]

private lemma pair_cut_of_sides (J : FiniteGraph V) (ι : Site → Option V)
    (z : Site) (m : ℕ) (i j : V) (inner : Bool) (μ : V → ℝ) (R A : ℝ)
    (hi : OnBandSide ι z m i inner) (hj : OnBandSide ι z m j (!inner))
    (hcut : ∀ (x : Site) (a b : V), x ∈ closedCube z m → ι x = some a →
      (∀ y ∈ closedCube z (8*m-1), ι y ≠ some b) →
      J.pair a b ≤ R * J.pairMeasure (fun v => if v = a then 1 else 0) μ *
        J.pairMeasure (fun v => if v = b then 1 else 0) μ / A) :
    J.pair i j ≤ R * J.pairMeasure (fun v => if v = i then 1 else 0) μ *
      J.pairMeasure (fun v => if v = j then 1 else 0) μ / A := by
  cases inner <;> simp [OnBandSide] at hi hj
  · obtain ⟨x,hx,he⟩ := hj
    rw [fg_pair_symm, mul_right_comm R]
    exact hcut x j i hx he (fun y hy hyi => hi ⟨y,hy,hyi⟩)
  · obtain ⟨x,hx,he⟩ := hi
    exact hcut x i j hx he (fun y hy hyj => hj ⟨y,hy,hyj⟩)

/-- Raise only the discarded row to the reference graph. -/
lemma active_arm_project [LinearOrder V] (F : FiniteGraph V) (S P : Finset V)
    (i j : V) (μ : V → ℝ) (hμ : ∀ v, 0 ≤ μ v) {R R₀ A : ℝ}
    (hR : 0 ≤ R) (hR₀ : R ≤ R₀) (hA : 0 < A)
    (hconf : ConfinedArm (activeW F) S i μ P)
    (hcut : let J := F.deleteVertices (Finset.univ \ S)
      J.pair i j ≤ R * J.pairMeasure (fun v => if v = i then 1 else 0) μ *
        J.pairMeasure (fun v => if v = j then 1 else 0) μ / A) :
    arm (activeW F) S i j (all V) ≤
      (10 / 9 * (R₀ * F.pairMeasure (fun v => if v = j then 1 else 0) μ / A)) *
        ∑ v, μ v * arm (activeW F) S i v (avoid P) := by
  by_cases hi : i ∈ S
  · let J := F.deleteVertices (Finset.univ \ S)
    let row (H : FiniteGraph V) (a : V) := H.pairMeasure (fun v => if v = a then 1 else 0) μ
    have hr (H : FiniteGraph V) (a : V) : 0 ≤ row H a :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (mul_nonneg (ite_nonneg zero_le_one le_rfl) (hμ y)) (fg_pair_nonneg H x y)
    have hj : row J j ≤ row F j := Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (fg_pair_mono (active_subgraph F S) x y)
        (mul_nonneg (ite_nonneg zero_le_one le_rfl) (hμ y))
    apply hconf.project j (div_nonneg (mul_nonneg (hR.trans hR₀) (hr F j)) hA.le)
    rw [arm_all_row_eq F S i hi,arm_all,activeW_sum_eq_pairDeleted F exists_randomCurrentModel]
    have hle : F.pairDeleted (Finset.univ \ S) i j ≤ J.pair i j := by
      unfold FiniteGraph.pairDeleted
      split
      · exact fg_pair_nonneg J i j
      · exact le_rfl
    refine (hle.trans hcut).trans ?_
    change R * row J i * row J j / A ≤ R₀ * row F j / A * row J i
    rw [mul_right_comm R, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul hR₀ hj (hr J j) (hR.trans hR₀)) (hr J i)) hA.le
  · simp [arm,activeW,hi]

/-- Protected projection after erasure. At a fixed surviving set S this is
the projection premise for the second cut, with a coefficient independent
of the surviving graph. -/
theorem protected_arm_projection {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hpos : HuangPositivePrediction) (hvisit : HuangVisitMoments) :
    ∃ cstar p C : ℝ, 0 < cstar ∧ 1 ≤ p ∧ 1 ≤ C ∧ ∀ K₀ : ℝ, 1 ≤ K₀ →
      ∃ L₀ : ℕ, 30 ≤ L₀ ∧ ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        ∀ {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]
          (F : FiniteGraph V) (S P T : Finset V) (ι : Site → Option V) (z : Site)
          (m L : ℕ) (i j : V) (inner : Bool),
          1 ≤ m → L₀ ≤ L → (inner = false → L ≤ m) →
          (confineRadius m L inner : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ) →
          IsHomogeneousInCube F ι β z (confineRadius m L inner) →
          OnBandSide ι z m i inner → OnBandSide ι z m j (!inner) →
          FarExclusion ι z m L inner P →
          let J := F.deleteVertices (Finset.univ \ S)
          let Vm := embeddedUniform ι (bandSet z m)
          (∀ a ∈ T, ∀ b, J.J a b = 0) →
          protectedBandLoss F J ι z m T (protectedBandExponent Δ) ≤ K₀ →
          arm (activeW F) S i j (all V) ≤
            (C * K₀ ^ p * F.pairMeasure (fun v => if v = j then 1 else 0) Vm / criticalA m) *
              ∑ v, Vm v * arm (activeW F) S i v (avoid P) := by
  obtain ⟨ca,hca,ha⟩ := arm_confined_of_protected_loss h hpos hvisit
  obtain ⟨cb,p,C,hcb,hp,hC,hb⟩ := protected_band_cut_15m h hpos hvisit
  refine ⟨min ca cb,p,10 / 9 * C,lt_min hca hcb,hp,by linarith only [hC],?_⟩
  intro K₀ hK₀
  obtain ⟨L₀,hL₀,ha'⟩ := ha K₀ hK₀
  refine ⟨L₀,hL₀,?_⟩
  filter_upwards [ha',hb] with β haβ hbβ
  intro V _ _ _ F S P T ι z m L i j inner hm hL hLm hscale hf hi hj hP J Vm hT hK
  have hconf := haβ F S P T ι z m L i inner hm hL hLm (hscale.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))) hf hi hP hT hK
  have hsize := (by omega : 15*m ≤ 30*m).trans (radius_ge (hL₀.trans hL) inner)
  have hscale' := (Nat.cast_le.mpr hsize : ((15*m : ℕ) : ℝ) ≤ _).trans
    (hscale.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)))
  have hf' := isHomogeneousInCube_mono (by omega : 1 ≤ 15*m)
    (AppA1Local261GProof.closedCube_mono z hsize) hf
  have hJF : J.IsSubgraph F := active_subgraph F S
  let K := protectedBandLoss F J ι z m T (protectedBandExponent Δ)
  have hnn : 0 ≤ K := zero_le_one.trans (one_le_protectedBandLoss hJF
    h.critical.criticalA_pos ι z m T (protectedBandExponent Δ))
  have hcut := pair_cut_of_sides J ι z m i j inner Vm (C * K ^ p) (criticalA m) hi hj
    (hbβ F J ι z m T hm hscale' hf' hJF hT)
  have hC' := zero_le_one.trans hC
  refine (active_arm_project F S P i j Vm (embeddedUniform_nonneg _ _)
    (mul_nonneg hC' (Real.rpow_nonneg hnn p))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnn hK (zero_le_one.trans hp)) hC')
    (h.critical.criticalA_pos m) hconf hcut).trans (le_of_eq ?_)
  ring

end IsingOrderedGap.AppAB4
