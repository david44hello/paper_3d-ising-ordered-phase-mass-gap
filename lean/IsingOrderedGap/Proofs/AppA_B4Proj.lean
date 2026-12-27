-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_A3Pass
import all IsingOrderedGap.Proofs.AppA_A3BandCut
import all IsingOrderedGap.Proofs.AppA_Identities

/-!
# Appendix A.1 — Projection through a band with an isolated tube

The layer cuts and the first-failure cover use sites outside the tube. The comparison
on a passing cell still uses the uniform measure on the entire cell. This keeps the
A.3 row estimates available even for cells meeting both the tube and its complement.
-/

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped Classical BigOperators ENNReal

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppAFull

section Loss

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Omit precisely the grid cells embedded wholly in the protected tube. -/
noncomputable def protectedBandGridCorners (ι : Site → Option V) (z : Site) (m u : ℕ)
    (T : Finset V) : Finset Site :=
  (bandGridCorners z m u).filter fun x =>
    ¬ ∀ q ∈ bandCell x u, ∃ v ∈ T, ι q = some v

/-- The protected loss normalizes each cell by the critical value at its own scale. -/
noncomputable def protectedBandLoss (F J : FiniteGraph V) (ι : Site → Option V)
    (z : Site) (m : ℕ) (T : Finset V) (κ : ℝ) : ℝ :=
  1 + ∑ j ∈ Finset.range (Nat.log 2 m + 1),
    let u : ℕ := 2 ^ j
    ((u : ℝ) / (m : ℝ)) ^ (2 + κ) *
      ∑ x ∈ protectedBandGridCorners ι z m u T,
        let α := embeddedUniform ι (bandCell x u)
        (F.pairMeasure α α - J.pairMeasure α α) / criticalA u

variable {F J : FiniteGraph V}

private lemma protected_cell_nonneg (hJF : J.IsSubgraph F) (hA_pos : ∀ r, 0 < criticalA r)
    (ι : Site → Option V) (u : ℕ) (x : Site) :
    let α := embeddedUniform ι (bandCell x u)
    0 ≤ (F.pairMeasure α α - J.pairMeasure α α) / criticalA u := by
  intro α
  refine div_nonneg (sub_nonneg.mpr ?_) (hA_pos u).le
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (fg_pair_mono hJF a b)
      (mul_nonneg (embeddedUniform_nonneg ι _ a) (embeddedUniform_nonneg ι _ b))

theorem one_le_protectedBandLoss (hJF : J.IsSubgraph F) (hA_pos : ∀ r, 0 < criticalA r)
    (ι : Site → Option V) (z : Site) (m : ℕ) (T : Finset V) (κ : ℝ) :
    1 ≤ protectedBandLoss F J ι z m T κ :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Finset.sum_nonneg fun x _ =>
      protected_cell_nonneg hJF hA_pos ι _ x))

/-- Each failing protected cell contributes at least (u/m)^(2+κ+ν) to the loss. -/
theorem protected_failing_cubes_card_le (hJF : J.IsSubgraph F) (hA_pos : ∀ r, 0 < criticalA r)
    (ι : Site → Option V) (z : Site) (m k : ℕ) (T : Finset V) (κ ν : ℝ)
    (hm : 1 ≤ m) (hk : k ≤ Nat.log 2 m) :
    let u : ℕ := 2 ^ k
    let fail : Finset Site := (protectedBandGridCorners ι z m u T).filter fun x =>
      let α := embeddedUniform ι (bandCell x u)
      ((u : ℝ) / (m : ℝ)) ^ ν * criticalA u < F.pairMeasure α α - J.pairMeasure α α
    (fail.card : ℝ) ≤ protectedBandLoss F J ι z m T κ * ((m : ℝ) / (u : ℝ)) ^ (2 + κ + ν) := by
  intro u fail
  let loss (r : ℕ) (x : Site) :=
    let α := embeddedUniform ι (bandCell x r)
    (F.pairMeasure α α - J.pairMeasure α α) / criticalA r
  let term (j : ℕ) :=
    let r : ℕ := 2 ^ j
    ((r : ℝ) / (m : ℝ)) ^ (2 + κ) * ∑ x ∈ protectedBandGridCorners ι z m r T, loss r x
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hu_pos : (0 : ℝ) < u := by positivity
  have hum : 0 < (u : ℝ) / m := div_pos hu_pos hm_pos
  have hterm : term k ≤ protectedBandLoss F J ι z m T κ := by
    refine le_trans (b := ∑ j ∈ Finset.range (Nat.log 2 m + 1), term j) ?_
      (le_add_of_nonneg_left zero_le_one)
    exact Finset.single_le_sum (f := term) (fun j _ =>
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (Finset.sum_nonneg fun x _ =>
        protected_cell_nonneg hJF hA_pos ι _ x)) (Finset.mem_range.mpr (by omega))
  have hsum : (fail.card : ℝ) * ((u : ℝ) / m) ^ ν ≤
      ∑ x ∈ protectedBandGridCorners ι z m u T, loss u x := by
    calc
      _ = ∑ _x ∈ fail, ((u : ℝ) / m) ^ ν := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ fail, loss u x := Finset.sum_le_sum fun x hx =>
        (le_div_iff₀ (hA_pos u)).mpr (Finset.mem_filter.mp hx).2.le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ =>
        protected_cell_nonneg hJF hA_pos ι u x
  rw [← inv_div (u : ℝ) (m : ℝ), Real.inv_rpow hum.le, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hum _)).mpr
  rw [Real.rpow_add hum, mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hum.le _)).trans hterm

end Loss

/-- The shell through which a path in J must pass. -/
def protectedBandSites {V : Type*} [DecidableEq V] (emb : Site → V) (z : Site) (m : ℕ)
    (T : Finset V) (t : ℕ) : Finset Site :=
  (closedCube z (6 * m)).filter fun q => supDist q z = t ∧ emb q ∉ T

/-- The A.3 estimates used for each choice of the top scale. All cell measures
in these estimates retain their full support. -/
private structure BandCellEstimates {V : Type} [Fintype V] [DecidableEq V]
    (F J : FiniteGraph V) (ι : Site → Option V) (z : Site) (m j_off j₀ : ℕ)
    (pMinus c_F C_F C_sh C_row : ℝ) : Prop where
  hpass_row : ∀ (p : Site) (k_hi : ℕ) (vp : V),
      ι p = some vp → (∀ k ≤ k_hi, 2 ^ k ≤ m) →
      (∀ q ∈ bandCell (dyadicCorner z p (2 ^ k_hi)) (2 ^ k_hi), (ι q).isSome) →
      (∀ q₁ ∈ bandCell (dyadicCorner z p (2 ^ k_hi)) (2 ^ k_hi),
       ∀ q₂ ∈ bandCell (dyadicCorner z p (2 ^ k_hi)) (2 ^ k_hi), ι q₁ = ι q₂ → q₁ = q₂) →
      (∀ q₁ ∈ bandCell (dyadicCorner z p (2 ^ k_hi)) (2 ^ k_hi),
       ∀ q₂ ∈ bandCell (dyadicCorner z p (2 ^ k_hi)) (2 ^ k_hi),
       ∀ v₁ v₂ : V, ι q₁ = some v₁ → ι q₂ = some v₂ →
         F.pair v₁ v₂ ≤ C_F * criticalA (max 1 (supDist q₁ q₂))) →
      (∀ k ≤ k_hi,
        let B_k := bandCell (dyadicCorner z p (2 ^ k)) (2 ^ k)
        let α_k := embeddedUniform ι B_k
        c_F * criticalA (2 ^ k) ≤ F.pairMeasure (fun v => if v = vp then 1 else 0) α_k ∧
        F.pairMeasure (fun v => if v = vp then 1 else 0) α_k ≤ C_F * criticalA (2 ^ k) ∧
        (∀ y ∈ B_k, ∀ vy : V, ι y = some vy →
          F.pairMeasure (fun v => if v = vy then 1 else 0) α_k ≤ C_F * criticalA (2 ^ k)) ∧
        (∀ y ∈ B_k, ∀ y' ∈ B_k, ∀ (v_d : ℕ) (vy vy' : V), supDist y y' ≤ v_d →
          ι y = some vy → ι y' = some vy' →
          |F.pairMeasure (fun v => if v = vy then 1 else 0) α_k -
           F.pairMeasure (fun v => if v = vy' then 1 else 0) α_k| ≤
            C_sh * ((v_d : ℝ) / ((2 ^ k : ℕ) : ℝ) +
              (((2 ^ k : ℕ) : ℝ) / (m : ℝ)) ^ pMinus) * criticalA (2 ^ k)) ∧
        F.pairMeasure α_k α_k - J.pairMeasure α_k α_k ≤
          (((2 ^ k : ℕ) : ℝ) / (m : ℝ)) ^ ((pMinus - 1) / 4) * criticalA (2 ^ k)) →
      ∀ k ≤ k_hi, j₀ ≤ Nat.log 2 m - k →
        let B_k := bandCell (dyadicCorner z p (2 ^ k)) (2 ^ k)
        let α_k := embeddedUniform ι B_k
        (1 / 2 : ℝ) * F.pairMeasure (fun v => if v = vp then 1 else 0) α_k ≤
          J.pairMeasure (fun v => if v = vp then 1 else 0) α_k
  hpw_6m : ∀ a ∈ closedCube z (6 * m), ∀ b ∈ closedCube z (6 * m), ∀ va vb : V,
      ι a = some va → ι b = some vb →
      F.pair va vb ≤ C_F * criticalA (max 1 (supDist a b))
  hrow_6m : ∀ y ∈ closedCube z (6 * m), ∀ vy : V, ι y = some vy →
      F.pairMeasure (fun v => if v = vy then 1 else 0) (embeddedUniform ι (bandSet z m)) ≤
        C_row * criticalA m
  hcell_6m : ∀ (x : Site) (k : ℕ),
      let u : ℕ := 2 ^ k
      let B := bandCell x u
      let α := embeddedUniform ι B
      B ⊆ closedCube z (6 * m) → 2 ^ j_off * u ≤ m →
      (∀ y ∈ B, ∀ vy : V, ι y = some vy →
        c_F * criticalA u ≤ F.pairMeasure (fun v => if v = vy then 1 else 0) α ∧
        F.pairMeasure (fun v => if v = vy then 1 else 0) α ≤ C_F * criticalA u) ∧
      (∀ y ∈ B, ∀ y' ∈ B, ∀ (v_d : ℕ) (vy vy' : V), supDist y y' ≤ v_d →
        ι y = some vy → ι y' = some vy' →
        |F.pairMeasure (fun v => if v = vy then 1 else 0) α -
         F.pairMeasure (fun v => if v = vy' then 1 else 0) α| ≤
          C_sh * ((v_d : ℝ) / (u : ℝ) + ((u : ℝ) / (m : ℝ)) ^ pMinus) * criticalA u)

set_option maxHeartbeats 1200000 in
/-- Split the active layer at the first failing scale. The loss pays for the
failing cells because each one has a witness outside T. The remaining exponent
is 1 + pMinus − (2 + ν₀ + ν₀) = (pMinus − 1)/2. -/
private theorem protected_layer_pass_fail {V : Type} [Fintype V] [DecidableEq V]
    {pMinus pPlus c_A C_A c_F C_F C_sh C_row : ℝ} {j_off j₀ : ℕ}
    (hpM1 : 1 < pMinus) (hc_A : 0 < c_A) (hc_F : 0 < c_F) (hC_F : 0 < C_F)
    (hjoff2 : 2 ≤ j_off)
    (hA_pos : ∀ r, 0 < criticalA r)
    (hA_ratio : ∀ r r' : ℕ, 1 ≤ r → r ≤ r' →
      c_A * ((r' : ℝ) / (r : ℝ)) ^ pMinus ≤ criticalA r / criticalA r' ∧
      criticalA r / criticalA r' ≤ C_A * ((r' : ℝ) / (r : ℝ)) ^ pPlus)
    (F J : FiniteGraph V) (ι : Site → Option V) (β : ℝ) (z : Site) (m k_top : ℕ)
    (v_def : V) (hm1 : 1 ≤ m) (hHom : IsHomogeneousInCube F ι β z (15 * m))
    (hJF : J.IsSubgraph F) (T : Finset V)
    (hk_top : 2 ^ (max j_off (j₀ + 1)) * 2 ^ k_top ≤ m)
    (cells : BandCellEstimates F J ι z m j_off j₀ pMinus c_F C_F C_sh C_row)
    (I : Finset ℕ) (hI : ∀ t ∈ I, 3 * m ≤ t ∧ t ≤ 5 * m) :
    let ν₀ : ℝ := (pMinus - 1) / 4
    let ζ : ℝ := (pMinus - 1) / 2
    let emb : Site → V := fun q => (ι q).getD v_def
    let S_layer := protectedBandSites emb z m T
    let D_layer (t : ℕ) : Finset V := (S_layer t).image emb
    let Vm := embeddedUniform ι (bandSet z m)
    let K := protectedBandLoss F J ι z m T ν₀
    let c_pass : ℝ := (c_F / (2 * (13 : ℝ) ^ 3)) * c_A
    let C_cell : ℝ := max (criticalA 1) (32 * C_F / c_F ^ 2 * c_A⁻¹)
    let C_fail : ℝ := C_cell * c_A⁻¹ * ((2 : ℝ) ^ ζ / ((2 : ℝ) ^ ζ - 1))
    ∃ (G_pass D_fail : ℕ → Finset V),
      (∀ t ∈ I, D_layer t ⊆ G_pass t ∪ D_fail t ∧ G_pass t ⊆ D_layer t ∧ D_fail t ⊆ D_layer t) ∧
      (∀ t ∈ I, ∀ v ∈ G_pass t,
        c_pass * (((2 ^ k_top : ℕ) : ℝ) / (m : ℝ)) ^ (3 - pMinus) * criticalA m ≤
          J.pairMeasure (fun w => if w = v then 1 else 0) Vm ∧
        J.pairMeasure (fun w => if w = v then 1 else 0) Vm ≤ C_row * criticalA m) ∧
      (∑ t ∈ I, recEnergy J (D_fail t) ^ 2 ≤
        C_fail * (m : ℝ) * (K / criticalA m) * (((2 ^ k_top : ℕ) : ℝ) / (m : ℝ)) ^ ζ) := by
  classical
  intro ν₀ ζ emb S_layer D_layer Vm K c_pass C_cell C_fail
  have hζ_pos : 0 < ζ := by dsimp [ζ]; linarith
  have h2ζ_gt1 : 1 < (2 : ℝ) ^ ζ := Real.one_lt_rpow one_lt_two hζ_pos
  have h6_sub15 : closedCube z (6 * m) ⊆ closedCube z (15 * m) :=
    AppA1Local261GProof.closedCube_mono z (by omega)
  have hemb_eq : ∀ q ∈ closedCube z (15 * m), ι q = some (emb q) := fun q hq => by
    have hsome := hHom.emb_some q hq
    dsimp [emb]; cases h : ι q with
    | none => simp [h] at hsome
    | some v => rfl
  -- Check `2^j_off * 2^k ≤ m` and `j₀ ≤ Nat.log 2 m - k` for all `k ≤ k_top`
  have hk_props : ∀ k ≤ k_top,
      2 ^ j_off * 2 ^ k ≤ m ∧ 4 * 2 ^ k ≤ m ∧ 2 ^ k ≤ m ∧ k ≤ Nat.log 2 m ∧ j₀ ≤ Nat.log 2 m - k := by
    intro k hk
    have hpow_le : 2 ^ k ≤ 2 ^ k_top := Nat.pow_le_pow_right (by omega) hk
    have h1 : 2 ^ j_off * 2 ^ k ≤ m :=
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (le_max_left _ _)) hpow_le).trans hk_top
    have h2 : 4 * 2 ^ k ≤ m :=
      (Nat.mul_le_mul_right _ (show 4 ≤ 2 ^ j_off by
        exact (show 2 ^ 2 ≤ 2 ^ j_off from Nat.pow_le_pow_right (by omega) hjoff2))).trans h1
    have h3 : 2 ^ k ≤ m := by omega
    have h4 : 2 ^ (k + j₀ + 1) ≤ m := by
      have hle : 2 ^ (j₀ + 1) * 2 ^ k ≤ m :=
        (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (le_max_right _ _)) hpow_le).trans hk_top
      rw [show k + j₀ + 1 = (j₀ + 1) + k by omega, pow_add]; exact hle
    have hlog : k + j₀ + 1 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by omega) h4
    exact ⟨h1, h2, h3, by omega, by omega⟩
  -- Define failing condition for a cube `(k, x)`
  let fails (k : ℕ) (x : Site) : Prop :=
    let α := embeddedUniform ι (bandCell x (2 ^ k))
    (((2 ^ k : ℕ) : ℝ) / (m : ℝ)) ^ ν₀ * criticalA (2 ^ k) <
      F.pairMeasure α α - J.pairMeasure α α
  let S_pass (t : ℕ) : Finset Site :=
    (S_layer t).filter fun q => ∀ k ≤ k_top, ¬ fails k (dyadicCorner z q (2 ^ k))
  let S_fail (t : ℕ) : Finset Site :=
    (S_layer t).filter fun q => ∃ k ≤ k_top, fails k (dyadicCorner z q (2 ^ k))
  let G_pass (t : ℕ) : Finset V := (S_pass t).image emb
  let D_fail (t : ℕ) : Finset V := (S_fail t).image emb
  -- Invoke `cells.hpass_row` for any `q ∈ S_layer t` (`t ∈ I`) passing all `j ≤ k_hi ≤ k_top`
  have hpass_apply : ∀ t ∈ I, ∀ q ∈ S_layer t, ∀ k_hi ≤ k_top,
      (∀ k ≤ k_hi, ¬ fails k (dyadicCorner z q (2 ^ k))) →
      let B := bandCell (dyadicCorner z q (2 ^ k_hi)) (2 ^ k_hi)
      let α := embeddedUniform ι B
      (c_F / 2) * criticalA (2 ^ k_hi) ≤
        J.pairMeasure (fun w => if w = emb q then 1 else 0) α ∧
      J.pairMeasure α α ≤ C_F * criticalA (2 ^ k_hi) := by
    intro t ht q hq k_hi hk_hi hnop B α
    have hqt : supDist q z = t := (Finset.mem_filter.mp hq).2.1
    have ht_bd := hI t ht
    have hq_in6 : q ∈ closedCube z (6 * m) := (Finset.mem_filter.mp hq).1
    have hB_grid : ∀ k ≤ k_hi, dyadicCorner z q (2 ^ k) ∈ bandGridCorners z m (2 ^ k) := fun k hk =>
      bandCell_dyadicCorner_sub_bandSet (Nat.one_le_pow k 2 (by omega))
        (hk_props k (hk.trans hk_hi)).2.1 (by omega) (by omega)
    have hB_sub6 : ∀ k ≤ k_hi, bandCell (dyadicCorner z q (2 ^ k)) (2 ^ k) ⊆ closedCube z (6 * m) :=
      fun k hk => ((Finset.mem_filter.mp (hB_grid k hk)).2.2).trans Finset.sdiff_subset
    have hrow_ge := cells.hpass_row q k_hi (emb q) (hemb_eq q (h6_sub15 hq_in6))
      (fun k hk => (hk_props k (hk.trans hk_hi)).2.2.1)
      (fun w hw => hHom.emb_some w (h6_sub15 (hB_sub6 k_hi le_rfl hw)))
      (fun w₁ hw₁ w₂ hw₂ => hHom.emb_inj w₁ (h6_sub15 (hB_sub6 k_hi le_rfl hw₁))
        w₂ (h6_sub15 (hB_sub6 k_hi le_rfl hw₂)))
      (fun w₁ hw₁ w₂ hw₂ v₁ v₂ => cells.hpw_6m w₁ (hB_sub6 k_hi le_rfl hw₁) w₂ (hB_sub6 k_hi le_rfl hw₂) v₁ v₂)
      (fun k hk => by
        have hc := cells.hcell_6m (dyadicCorner z q (2 ^ k)) k (hB_sub6 k hk) (hk_props k (hk.trans hk_hi)).1
        have hq_inB : q ∈ bandCell (dyadicCorner z q (2 ^ k)) (2 ^ k) :=
          mem_bandCell_dyadicCorner z q (Nat.one_le_pow k 2 (by omega))
        have hq_bd := hc.1 q hq_inB (emb q) (hemb_eq q (h6_sub15 hq_in6))
        have hnf : ¬ fails k (dyadicCorner z q (2 ^ k)) := hnop k hk
        dsimp [fails] at hnf; push Not at hnf
        exact ⟨hq_bd.1, hq_bd.2, fun y hy vy hιy => (hc.1 y hy vy hιy).2, hc.2, hnf⟩)
      k_hi le_rfl (hk_props k_hi hk_hi).2.2.2.2
    have hc_hi := cells.hcell_6m (dyadicCorner z q (2 ^ k_hi)) k_hi (hB_sub6 k_hi le_rfl) (hk_props k_hi hk_hi).1
    have hq_inB : q ∈ B := mem_bandCell_dyadicCorner z q (Nat.one_le_pow k_hi 2 (by omega))
    have hF_lo := (hc_hi.1 q hq_inB (emb q) (hemb_eq q (h6_sub15 hq_in6))).1
    have hJ_lo : (c_F / 2) * criticalA (2 ^ k_hi) ≤
        J.pairMeasure (fun w => if w = emb q then 1 else 0) α := by
      have h1 := mul_le_mul_of_nonneg_left hF_lo (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith
    have hJ_en : J.pairMeasure α α ≤ C_F * criticalA (2 ^ k_hi) := by
      have hα_nn : ∀ v, 0 ≤ α v := fun v =>
        Finset.sum_nonneg fun w _ => by unfold uniformWeight; split_ifs <;> positivity
      have hJ_le_F : J.pairMeasure α α ≤ F.pairMeasure α α := by
        unfold FiniteGraph.pairMeasure
        exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (fg_pair_mono hJF a b) (mul_nonneg (hα_nn a) (hα_nn b))
      have hF_en : F.pairMeasure α α ≤ C_F * criticalA (2 ^ k_hi) := by
        have hrew := pairMeasure_embeddedUniform_self_eq F ι β z (15 * m) hHom B
          (h6_sub15.trans' (hB_sub6 k_hi le_rfl)) v_def
        rw [hrew]
        have hsum_w : ∑ w ∈ B, uniformWeight B w = 1 := by
          unfold uniformWeight
          have hne : B.card ≠ 0 := by rw [card_bandCell]; positivity
          rw [Finset.sum_congr rfl (fun w hw => ite_eq_left hw), Finset.sum_const, nsmul_eq_mul,
              mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hne)]
        calc ∑ w ∈ B, uniformWeight B w * F.pairMeasure (fun v => if v = emb w then 1 else 0) α
            ≤ ∑ w ∈ B, uniformWeight B w * (C_F * criticalA (2 ^ k_hi)) :=
              Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left
                (hc_hi.1 w hw (emb w) (hemb_eq w (h6_sub15 (hB_sub6 k_hi le_rfl hw)))).2
                (by unfold uniformWeight; rw [ite_eq_left hw]; positivity)
          _ = C_F * criticalA (2 ^ k_hi) := by rw [← Finset.sum_mul, hsum_w, one_mul]
      exact hJ_le_F.trans hF_en
    exact ⟨hJ_lo, hJ_en⟩
  refine ⟨G_pass, D_fail, ?_, ?_, ?_⟩
  · -- (1) Cover & subset properties
    intro t _
    refine ⟨?_, Finset.image_subset_image (Finset.filter_subset _ _),
      Finset.image_subset_image (Finset.filter_subset _ _)⟩
    intro v hv
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
    by_cases hp : ∀ k ≤ k_top, ¬ fails k (dyadicCorner z q (2 ^ k))
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hp⟩, rfl⟩)
    · push Not at hp
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hp⟩, rfl⟩)
  · -- (2) Passing group row bounds against `Vm`
    intro t ht v hv
    obtain ⟨q, hq_pass, rfl⟩ := Finset.mem_image.mp hv
    have hq_layer : q ∈ S_layer t := (Finset.mem_filter.mp hq_pass).1
    have hq_nop : ∀ k ≤ k_top, ¬ fails k (dyadicCorner z q (2 ^ k)) := (Finset.mem_filter.mp hq_pass).2
    have hq_in6 : q ∈ closedCube z (6 * m) := (Finset.mem_filter.mp hq_layer).1
    have hqt : supDist q z = t := (Finset.mem_filter.mp hq_layer).2.1
    have ht_bd := hI t ht
    -- Upper bound from `cells.hrow_6m` + `J ≤ F`
    have hhi : J.pairMeasure (fun w => if w = emb q then 1 else 0) Vm ≤ C_row * criticalA m := by
      have hVm_nn : ∀ w, 0 ≤ Vm w := fun w =>
        Finset.sum_nonneg fun y _ => by unfold uniformWeight; split_ifs <;> positivity
      have hJF_row : J.pairMeasure (fun w => if w = emb q then 1 else 0) Vm ≤
          F.pairMeasure (fun w => if w = emb q then 1 else 0) Vm := by
        unfold FiniteGraph.pairMeasure
        exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (fg_pair_mono hJF a b)
            (mul_nonneg (show (0 : ℝ) ≤ if a = emb q then 1 else 0 by split_ifs <;> norm_num) (hVm_nn b))
      exact hJF_row.trans (cells.hrow_6m q hq_in6 (emb q) (hemb_eq q (h6_sub15 hq_in6)))
    -- Compare `α_{B_{k_top}}` to `Vm` for the lower bound.
    set u_top : ℕ := 2 ^ k_top
    set B_top := bandCell (dyadicCorner z q u_top) u_top
    set α_top := embeddedUniform ι B_top
    have hB_grid : dyadicCorner z q u_top ∈ bandGridCorners z m u_top :=
      bandCell_dyadicCorner_sub_bandSet (Nat.one_le_pow k_top 2 (by omega))
        (hk_props k_top le_rfl).2.1 (by omega) (by omega)
    have hB_sub_band : B_top ⊆ bandSet z m := (Finset.mem_filter.mp hB_grid).2.2
    have hband_card_le : (bandSet z m).card ≤ (13 * m) ^ 3 := by
      have h1 : (bandSet z m).card ≤ (closedCube z (6 * m)).card :=
        Finset.card_le_card Finset.sdiff_subset
      rw [card_closedCube_eq] at h1
      exact h1.trans (Nat.pow_le_pow_left (by omega) 3)
    have hα_le_Vm : ∀ w : V, (((u_top : ℝ) / (13 * (m : ℝ))) ^ 3) * α_top w ≤ Vm w := by
      intro w
      dsimp [α_top, Vm]; unfold embeddedUniform embeddedWeight
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun y hy => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hB_sub_band fun y _ _ => by
          unfold uniformWeight; split_ifs <;> positivity)
      split_ifs with hιy
      · unfold uniformWeight
        rw [ite_eq_left hy, ite_eq_left (hB_sub_band hy), card_bandCell]
        have hband_pos : (0 : ℝ) < ((bandSet z m).card : ℝ) := by
          have : 0 < B_top.card := by rw [card_bandCell]; positivity
          exact Nat.cast_pos.mpr (this.trans_le (Finset.card_le_card hB_sub_band))
        have hle_inv : (((13 * m : ℕ) : ℝ) ^ 3)⁻¹ ≤ ((bandSet z m).card : ℝ)⁻¹ :=
          inv_anti₀ hband_pos (by exact_mod_cast hband_card_le)
        have hu_ne : (u_top : ℝ) ≠ 0 := by positivity
        calc ((u_top : ℝ) / (13 * (m : ℝ))) ^ 3 * ((u_top ^ 3 : ℕ) : ℝ)⁻¹
            = (((13 * m : ℕ) : ℝ) ^ 3)⁻¹ := by push_cast; field_simp [hu_ne]
          _ ≤ ((bandSet z m).card : ℝ)⁻¹ := hle_inv
      · simp
    have hJ_lo_top := (hpass_apply t ht q hq_layer k_top le_rfl hq_nop).1
    have hJ_Vm_ge : ((u_top : ℝ) / (13 * (m : ℝ))) ^ 3 *
        J.pairMeasure (fun w => if w = emb q then 1 else 0) α_top ≤
        J.pairMeasure (fun w => if w = emb q then 1 else 0) Vm := by
      unfold FiniteGraph.pairMeasure
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      have h1 := mul_le_mul_of_nonneg_left (hα_le_Vm b)
        (mul_nonneg (show (0 : ℝ) ≤ if a = emb q then 1 else 0 by split_ifs <;> norm_num)
          (fg_pair_nonneg J a b))
      linarith
    have hAu_ge : c_A * ((m : ℝ) / (u_top : ℝ)) ^ pMinus * criticalA m ≤ criticalA u_top :=
      (le_div_iff₀ (hA_pos m)).mp (hA_ratio u_top m (Nat.one_le_pow k_top 2 (by omega))
        (hk_props k_top le_rfl).2.2.1).1
    have hum_pos : 0 < (u_top : ℝ) / (m : ℝ) := by positivity
    have hpow_comb : ((u_top : ℝ) / (m : ℝ)) ^ 3 * ((m : ℝ) / (u_top : ℝ)) ^ pMinus =
        ((u_top : ℝ) / (m : ℝ)) ^ (3 - pMinus) := by
      rw [show ((u_top : ℝ) / (m : ℝ)) ^ 3 = ((u_top : ℝ) / (m : ℝ)) ^ (3 : ℝ) by norm_cast,
          show ((m : ℝ) / (u_top : ℝ)) ^ pMinus = ((u_top : ℝ) / (m : ℝ)) ^ (-pMinus) by
            rw [Real.rpow_neg hum_pos.le, ← Real.inv_rpow hum_pos.le, inv_div],
          ← Real.rpow_add hum_pos, sub_eq_add_neg]
    have hlo : c_pass * ((u_top : ℝ) / (m : ℝ)) ^ (3 - pMinus) * criticalA m ≤
        J.pairMeasure (fun w => if w = emb q then 1 else 0) Vm := by
      calc c_pass * ((u_top : ℝ) / (m : ℝ)) ^ (3 - pMinus) * criticalA m
          = ((u_top : ℝ) / (13 * (m : ℝ))) ^ 3 *
              ((c_F / 2) * (c_A * ((m : ℝ) / (u_top : ℝ)) ^ pMinus * criticalA m)) := by
              rw [← hpow_comb]; dsimp [c_pass]; ring
        _ ≤ ((u_top : ℝ) / (13 * (m : ℝ))) ^ 3 * ((c_F / 2) * criticalA u_top) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAu_ge (by positivity)) (by positivity)
        _ ≤ ((u_top : ℝ) / (13 * (m : ℝ))) ^ 3 *
              J.pairMeasure (fun w => if w = emb q then 1 else 0) α_top :=
              mul_le_mul_of_nonneg_left hJ_lo_top (by positivity)
        _ ≤ J.pairMeasure (fun w => if w = emb q then 1 else 0) Vm := hJ_Vm_ge
    exact ⟨hlo, hhi⟩
  · -- (3) Failing-cube reciprocal energy sum over `t ∈ I`
    let fail_set (k : ℕ) : Finset Site :=
      (protectedBandGridCorners ι z m (2 ^ k) T).filter (fails k)
    let F_cell (t k : ℕ) (x : Site) : Finset V :=
      ((S_layer t).filter fun q =>
        (∀ j < k, ¬ fails j (dyadicCorner z q (2 ^ j))) ∧
        dyadicCorner z q (2 ^ k) = x).image emb
    -- Cover `D_fail t` by `⋃_{k ≤ k_top} ⋃_{x ∈ fail_set k} F_cell t k x`
    have hcover_t : ∀ t ∈ I,
        recEnergy J (D_fail t) ^ 2 ≤
          ∑ k ∈ Finset.range (k_top + 1), ∑ x ∈ fail_set k, recEnergy J (F_cell t k x) ^ 2 := by
      intro t ht
      let idx : Finset (Σ _ : ℕ, Site) := (Finset.range (k_top + 1)).sigma fail_set
      have hsub_u : D_fail t ⊆ idx.biUnion fun p => F_cell t p.1 p.2 := by
        intro v hv
        obtain ⟨q, hqf, rfl⟩ := Finset.mem_image.mp hv
        have hq_layer : q ∈ S_layer t := (Finset.mem_filter.mp hqf).1
        have hex : ∃ k, k ≤ k_top ∧ fails k (dyadicCorner z q (2 ^ k)) := (Finset.mem_filter.mp hqf).2
        let k_min : ℕ := Nat.find hex
        have hk_spec : k_min ≤ k_top ∧ fails k_min (dyadicCorner z q (2 ^ k_min)) := Nat.find_spec hex
        have hk_min_prop : ∀ j < k_min, ¬ fails j (dyadicCorner z q (2 ^ j)) := fun j hj => by
          have := Nat.find_min hex hj
          push Not at this; exact this (by omega)
        have hqt : supDist q z = t := (Finset.mem_filter.mp hq_layer).2.1
        have ht_bd := hI t ht
        have hx_grid : dyadicCorner z q (2 ^ k_min) ∈ bandGridCorners z m (2 ^ k_min) :=
          bandCell_dyadicCorner_sub_bandSet (Nat.one_le_pow k_min 2 (by omega))
            (hk_props k_min hk_spec.1).2.1 (by omega) (by omega)
        have hx_keep : dyadicCorner z q (2 ^ k_min) ∈
            protectedBandGridCorners ι z m (2 ^ k_min) T := by
          refine Finset.mem_filter.mpr ⟨hx_grid, ?_⟩
          intro hall
          obtain ⟨v, hv, hqv⟩ := hall q
            (mem_bandCell_dyadicCorner z q (Nat.one_le_pow k_min 2 (by omega)))
          have heq := hemb_eq q (h6_sub15 (Finset.mem_filter.mp hq_layer).1)
          have he : emb q = v := Option.some.inj (heq.symm.trans hqv)
          exact (Finset.mem_filter.mp hq_layer).2.2 (he.symm ▸ hv)
        refine Finset.mem_biUnion.mpr ⟨⟨k_min, dyadicCorner z q (2 ^ k_min)⟩, ?_, ?_⟩
        · exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk_spec.1),
            Finset.mem_filter.mpr ⟨hx_keep, hk_spec.2⟩⟩
        · exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq_layer, hk_min_prop, rfl⟩, rfl⟩
      exact (recEnergy_sq_subadd J (D_fail t) idx (fun p => F_cell t p.1 p.2) hsub_u).trans_eq
        (Finset.sum_sigma _ _ _)
    -- Per-cell energy bound `recEnergy J (F_cell t k x) ^ 2 ≤ C_cell / A_{2^k}`
    have hcell_en : ∀ t ∈ I, ∀ k ≤ k_top, ∀ x ∈ fail_set k,
        recEnergy J (F_cell t k x) ^ 2 ≤ C_cell / criticalA (2 ^ k) := by
      intro t ht k hk x hx
      cases k with
      | zero =>
          have hsub1 : F_cell t 0 x ⊆ {emb x} := by
            intro v hv
            obtain ⟨q, hqf, rfl⟩ := Finset.mem_image.mp hv
            have hdc : dyadicCorner z q 1 = x := (Finset.mem_filter.mp hqf).2.2
            have hqx : q = x := by
              have hin := mem_bandCell_dyadicCorner z q le_rfl
              rw [hdc, mem_bandCell_iff] at hin
              funext i; have hi := hin i; omega
            rw [hqx, Finset.mem_singleton]
          by_cases hemp : (F_cell t 0 x).Nonempty
          · obtain ⟨v, hv⟩ := hemp
            have heq : F_cell t 0 x = {emb x} := by
              ext w; constructor
              · exact fun hw => hsub1 hw
              · intro hw; rw [Finset.mem_singleton.mp hw]
                have hveq : v = emb x := Finset.mem_singleton.mp (hsub1 hv)
                exact hveq ▸ hv
            rw [heq]
            have h1 := pow_le_pow_left₀ (recEnergy_nonneg J {emb x}) (recEnergy_singleton_le J (emb x)) 2
            simp only [one_pow, pow_zero] at h1 ⊢
            calc recEnergy J {emb x} ^ 2 ≤ 1 := h1
              _ = criticalA 1 / criticalA 1 := (div_self (hA_pos 1).ne').symm
              _ ≤ C_cell / criticalA 1 :=
                  div_le_div_of_nonneg_right (le_max_left _ _) (hA_pos 1).le
          · have heq : F_cell t 0 x = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
            have h0 : recEnergy J (F_cell t 0 x) = 0 := by
              rw [heq]; unfold recEnergy
              have hset : {r : ℝ | r = 0 ∨ ∃ π : V → ℝ, (∀ v, 0 ≤ π v) ∧ (∀ v, v ∉ (∅ : Finset V) → π v = 0) ∧
                  (∑ v ∈ (∅ : Finset V), π v = 1) ∧ 0 < J.pairMeasure π π ∧ r = 1 / √(J.pairMeasure π π)} = {0} := by
                ext r; simp
              rw [hset, csSup_singleton]
            rw [h0, zero_pow two_ne_zero]
            exact div_nonneg (lt_of_lt_of_le (hA_pos 1) (le_max_left _ _)).le (hA_pos _).le
      | succ k' =>
          obtain ⟨children, hch_card, hch_cov, hch_dvd⟩ := bandCell_eight_children x k'
          have hx_dvd : ∀ i : Fin 3, ((2 ^ (k' + 1) : ℕ) : ℤ) ∣ x i - z i :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).2.1
          let F_child (c : Site) : Finset V :=
            ((S_layer t).filter fun q =>
              (∀ j < k' + 1, ¬ fails j (dyadicCorner z q (2 ^ j))) ∧
              dyadicCorner z q (2 ^ (k' + 1)) = x ∧
              q ∈ bandCell c (2 ^ k')).image emb
          have hsub_ch : F_cell t (k' + 1) x ⊆ children.biUnion F_child := by
            intro v hv
            obtain ⟨q, hqf, rfl⟩ := Finset.mem_image.mp hv
            have hq_layer := (Finset.mem_filter.mp hqf).1
            have hq_nop := (Finset.mem_filter.mp hqf).2.1
            have hq_dc := (Finset.mem_filter.mp hqf).2.2
            have hq_inB : q ∈ bandCell x (2 ^ (k' + 1)) := by
              rw [← hq_dc]; exact mem_bandCell_dyadicCorner z q (Nat.one_le_pow _ 2 (by omega))
            obtain ⟨c, hc_mem, hq_inc⟩ := hch_cov q hq_inB
            exact Finset.mem_biUnion.mpr ⟨c, hc_mem, Finset.mem_image.mpr
              ⟨q, Finset.mem_filter.mpr ⟨hq_layer, hq_nop, hq_dc, hq_inc⟩, rfl⟩⟩
          have hch_bound : ∀ c ∈ children,
              recEnergy J (F_child c) ^ 2 ≤ (4 * C_F / c_F ^ 2) / criticalA (2 ^ k') := by
            intro c hc
            by_cases hne : (F_child c).Nonempty
            · obtain ⟨v0, hv0⟩ := hne
              obtain ⟨q0, hq0, _⟩ := Finset.mem_image.mp hv0
              have hq0_layer := (Finset.mem_filter.mp hq0).1
              have hq0_nop := (Finset.mem_filter.mp hq0).2.1
              have hq0_inc := (Finset.mem_filter.mp hq0).2.2.2
              have hdc0 : dyadicCorner z q0 (2 ^ k') = c :=
                dyadicCorner_eq_of_mem (Nat.one_le_pow k' 2 (by omega)) (hch_dvd z hx_dvd c hc) hq0_inc
              let α_c := embeddedUniform ι (bandCell c (2 ^ k'))
              have hα_en : J.pairMeasure α_c α_c ≤ C_F * criticalA (2 ^ k') := by
                have h := (hpass_apply t ht q0 hq0_layer k' (by omega)
                  (fun j hj => hq0_nop j (by omega))).2
                rwa [hdc0] at h
              have hrow_lo : ∀ v ∈ F_child c,
                  (c_F / 2) * criticalA (2 ^ k') ≤
                    J.pairMeasure (fun w => if w = v then 1 else 0) α_c := by
                intro v hv
                obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
                have hq_layer := (Finset.mem_filter.mp hq).1
                have hq_nop := (Finset.mem_filter.mp hq).2.1
                have hq_inc := (Finset.mem_filter.mp hq).2.2.2
                have hdc : dyadicCorner z q (2 ^ k') = c :=
                  dyadicCorner_eq_of_mem (Nat.one_le_pow k' 2 (by omega)) (hch_dvd z hx_dvd c hc) hq_inc
                have h := (hpass_apply t ht q hq_layer k' (by omega)
                  (fun j hj => hq_nop j (by omega))).1
                rwa [hdc] at h
              have hrec := recEnergy_sq_of_row_lower J (F_child c) α_c
                (mul_pos (by positivity) (hA_pos _))
                (mul_nonneg hC_F.le (hA_pos _).le) hrow_lo hα_en
              refine hrec.trans (le_of_eq ?_)
              have hA_ne : criticalA (2 ^ k') ≠ 0 := (hA_pos _).ne'
              field_simp [hc_F.ne', hA_ne]; ring
            · have heq : F_child c = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
              have h0 : recEnergy J (F_child c) = 0 := by
                rw [heq]; unfold recEnergy
                have hset : {r : ℝ | r = 0 ∨ ∃ π : V → ℝ, (∀ v, 0 ≤ π v) ∧ (∀ v, v ∉ (∅ : Finset V) → π v = 0) ∧
                    (∑ v ∈ (∅ : Finset V), π v = 1) ∧ 0 < J.pairMeasure π π ∧ r = 1 / √(J.pairMeasure π π)} = {0} := by
                  ext r; simp
                rw [hset, csSup_singleton]
              have hA_nn : 0 ≤ criticalA (2 ^ k') := (hA_pos _).le
              rw [h0, zero_pow two_ne_zero]; positivity
          have hsum_ch : recEnergy J (F_cell t (k' + 1) x) ^ 2 ≤
              (32 * C_F / c_F ^ 2) / criticalA (2 ^ k') := by
            have hA_nn : 0 ≤ criticalA (2 ^ k') := (hA_pos _).le
            calc recEnergy J (F_cell t (k' + 1) x) ^ 2
                ≤ ∑ c ∈ children, recEnergy J (F_child c) ^ 2 :=
                  recEnergy_sq_subadd J (F_cell t (k' + 1) x) children F_child hsub_ch
              _ ≤ ∑ _c ∈ children, ((4 * C_F / c_F ^ 2) / criticalA (2 ^ k')) :=
                  Finset.sum_le_sum hch_bound
              _ = (children.card : ℝ) * ((4 * C_F / c_F ^ 2) / criticalA (2 ^ k')) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ 8 * ((4 * C_F / c_F ^ 2) / criticalA (2 ^ k')) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hch_card) (by positivity)
              _ = (32 * C_F / c_F ^ 2) / criticalA (2 ^ k') := by ring
          have hA_step : criticalA (2 ^ (k' + 1)) ≤ c_A⁻¹ * criticalA (2 ^ k') := by
            have hrat := (hA_ratio (2 ^ k') (2 ^ (k' + 1)) (Nat.one_le_pow k' 2 (by omega))
              (Nat.pow_le_pow_right (by omega) (by omega))).1
            have hge1 : (1 : ℝ) ≤ ((2 ^ (k' + 1) : ℕ) : ℝ) / ((2 ^ k' : ℕ) : ℝ) := by
              rw [one_le_div (by positivity)]; exact_mod_cast (Nat.pow_le_pow_right (by omega) (by omega))
            have hca : c_A * criticalA (2 ^ (k' + 1)) ≤ criticalA (2 ^ k') :=
              (le_div_iff₀ (hA_pos _)).mp
                ((le_mul_of_one_le_right hc_A.le (Real.one_le_rpow hge1 (by linarith))).trans hrat)
            calc criticalA (2 ^ (k' + 1))
                = c_A⁻¹ * (c_A * criticalA (2 ^ (k' + 1))) := by field_simp [hc_A.ne']
              _ ≤ c_A⁻¹ * criticalA (2 ^ k') := mul_le_mul_of_nonneg_left hca (inv_nonneg.mpr hc_A.le)
          have hinv_A : (criticalA (2 ^ k'))⁻¹ ≤ c_A⁻¹ * (criticalA (2 ^ (k' + 1)))⁻¹ := by
            have h1 := mul_le_mul_of_nonneg_left hA_step (inv_nonneg.mpr (hA_pos (2 ^ k')).le)
            have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (hA_pos (2 ^ (k' + 1))).le)
            have hne1 : criticalA (2 ^ k') ≠ 0 := (hA_pos _).ne'
            have hne2 : criticalA (2 ^ (k' + 1)) ≠ 0 := (hA_pos _).ne'
            have h3 : (criticalA (2 ^ k'))⁻¹ * criticalA (2 ^ (k' + 1)) * (criticalA (2 ^ (k' + 1)))⁻¹ =
                (criticalA (2 ^ k'))⁻¹ := by field_simp [hne2]
            have h4 : (criticalA (2 ^ k'))⁻¹ * (c_A⁻¹ * criticalA (2 ^ k')) * (criticalA (2 ^ (k' + 1)))⁻¹ =
                c_A⁻¹ * (criticalA (2 ^ (k' + 1)))⁻¹ := by field_simp [hne1]
            linarith
          calc recEnergy J (F_cell t (k' + 1) x) ^ 2
              ≤ (32 * C_F / c_F ^ 2) * (criticalA (2 ^ k'))⁻¹ := by
                simpa [div_eq_mul_inv] using hsum_ch
            _ ≤ (32 * C_F / c_F ^ 2) * (c_A⁻¹ * (criticalA (2 ^ (k' + 1)))⁻¹) :=
                mul_le_mul_of_nonneg_left hinv_A (by positivity)
            _ = (32 * C_F / c_F ^ 2 * c_A⁻¹) / criticalA (2 ^ (k' + 1)) := by ring
            _ ≤ C_cell / criticalA (2 ^ (k' + 1)) :=
                div_le_div_of_nonneg_right (le_max_right _ _) (hA_pos _).le
    -- Sum over `t ∈ I`, swap with `k` and `x ∈ fail_set k`
    have hswap_sum : ∑ t ∈ I, recEnergy J (D_fail t) ^ 2 ≤
        ∑ k ∈ Finset.range (k_top + 1),
          ∑ x ∈ fail_set k, ∑ t ∈ I, recEnergy J (F_cell t k x) ^ 2 := by
      calc ∑ t ∈ I, recEnergy J (D_fail t) ^ 2
          ≤ ∑ t ∈ I, ∑ k ∈ Finset.range (k_top + 1), ∑ x ∈ fail_set k,
              recEnergy J (F_cell t k x) ^ 2 := Finset.sum_le_sum hcover_t
        _ = ∑ k ∈ Finset.range (k_top + 1), ∑ t ∈ I, ∑ x ∈ fail_set k,
              recEnergy J (F_cell t k x) ^ 2 := Finset.sum_comm
        _ = ∑ k ∈ Finset.range (k_top + 1), ∑ x ∈ fail_set k, ∑ t ∈ I,
              recEnergy J (F_cell t k x) ^ 2 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    -- For each `(k, x)`, at most `2^k` layers `t ∈ I` have `F_cell t k x` nonempty
    have hper_kx : ∀ k ∈ Finset.range (k_top + 1), ∀ x ∈ fail_set k,
        ∑ t ∈ I, recEnergy J (F_cell t k x) ^ 2 ≤
          ((2 ^ k : ℕ) : ℝ) * (C_cell / criticalA (2 ^ k)) := by
      intro k hk_mem x hx
      have hk : k ≤ k_top := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
      let p_hit : ℕ → Prop := fun t =>
        ∃ q ∈ bandCell x (2 ^ k), supDist q z = t ∧ emb q ∉ T
      let hit : Finset ℕ := I.filter p_hit
      have hsub_hit : ∑ t ∈ I, recEnergy J (F_cell t k x) ^ 2 =
          ∑ t ∈ hit, recEnergy J (F_cell t k x) ^ 2 := by
        symm; refine Finset.sum_subset (Finset.filter_subset p_hit I) fun t ht hnhit => ?_
        have hemp : F_cell t k x = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro v hv
          obtain ⟨q, hqf, _⟩ := Finset.mem_image.mp hv
          have hactive := (Finset.mem_filter.mp (Finset.mem_filter.mp hqf).1).2
          have hq_dc : dyadicCorner z q (2 ^ k) = x := (Finset.mem_filter.mp hqf).2.2
          have hq_inB : q ∈ bandCell x (2 ^ k) :=
            hq_dc ▸ mem_bandCell_dyadicCorner z q (Nat.one_le_pow k 2 (by omega))
          exact hnhit (Finset.mem_filter.mpr ⟨ht, q, hq_inB, hactive⟩)
        have h0 : recEnergy J (F_cell t k x) = 0 := by
          rw [hemp]; unfold recEnergy
          have hset : {r : ℝ | r = 0 ∨ ∃ π : V → ℝ, (∀ v, 0 ≤ π v) ∧ (∀ v, v ∉ (∅ : Finset V) → π v = 0) ∧
              (∑ v ∈ (∅ : Finset V), π v = 1) ∧ 0 < J.pairMeasure π π ∧ r = 1 / √(J.pairMeasure π π)} = {0} := by
            ext r; simp
          rw [hset, csSup_singleton]
        rw [h0, zero_pow two_ne_zero]
      rw [hsub_hit]
      have hcard_hit : hit.card ≤ 2 ^ k :=
        bandCell_layers_card_le hit z x (2 ^ k) (Nat.one_le_pow k 2 (by omega))
          (fun t ht => by
            obtain ⟨q, hq, hqt, _⟩ := (Finset.mem_filter.mp ht).2
            exact ⟨q, hq, hqt⟩)
      calc ∑ t ∈ hit, recEnergy J (F_cell t k x) ^ 2
          ≤ ∑ _t ∈ hit, (C_cell / criticalA (2 ^ k)) :=
            Finset.sum_le_sum fun t ht => hcell_en t (Finset.mem_filter.mp ht).1 k hk x hx
        _ = (hit.card : ℝ) * (C_cell / criticalA (2 ^ k)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 ^ k : ℕ) : ℝ) * (C_cell / criticalA (2 ^ k)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_hit)
              (div_nonneg (lt_of_lt_of_le (hA_pos 1) (le_max_left _ _)).le (hA_pos _).le)
    -- Bound each scale `k` and sum geometric series `∑_{k=0}^{k_top} (2^k / m)^ζ`
    have hscale_k : ∀ k ∈ Finset.range (k_top + 1),
        ∑ x ∈ fail_set k, ∑ t ∈ I, recEnergy J (F_cell t k x) ^ 2 ≤
          C_cell * c_A⁻¹ * (m : ℝ) * (K / criticalA m) *
            (((2 ^ k : ℕ) : ℝ) / (m : ℝ)) ^ ζ := by
      intro k hk_mem
      have hk : k ≤ k_top := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
      set u : ℕ := 2 ^ k
      have hu1 : 1 ≤ u := Nat.one_le_pow k 2 (by omega)
      have hu_m : u ≤ m := (hk_props k hk).2.2.1
      have hA_lo := (hA_ratio u m hu1 hu_m).1
      have hfail_card : ((fail_set k).card : ℝ) ≤
          K * ((m : ℝ) / (u : ℝ)) ^ (2 + ν₀ + ν₀) :=
        protected_failing_cubes_card_le hJF hA_pos ι z m k T ν₀ ν₀ hm1
          (hk_props k hk).2.2.2.1
      have hAm_over_Au : criticalA m / criticalA u ≤ c_A⁻¹ * ((u : ℝ) / (m : ℝ)) ^ pMinus := by
        have hca : c_A * ((m : ℝ) / (u : ℝ)) ^ pMinus * criticalA m ≤ criticalA u :=
          (le_div_iff₀ (hA_pos m)).mp hA_lo
        have hinv : (((m : ℝ) / (u : ℝ)) ^ pMinus)⁻¹ = ((u : ℝ) / (m : ℝ)) ^ pMinus := by
          rw [← Real.inv_rpow (by positivity), inv_div]
        rw [div_le_iff₀ (hA_pos u)]
        calc criticalA m
            = (c_A * ((m : ℝ) / (u : ℝ)) ^ pMinus)⁻¹ *
                (c_A * ((m : ℝ) / (u : ℝ)) ^ pMinus * criticalA m) := by
                have hne : c_A * ((m : ℝ) / (u : ℝ)) ^ pMinus ≠ 0 := by positivity
                field_simp [hne]
          _ ≤ (c_A * ((m : ℝ) / (u : ℝ)) ^ pMinus)⁻¹ * criticalA u :=
              mul_le_mul_of_nonneg_left hca (by positivity)
          _ = c_A⁻¹ * ((u : ℝ) / (m : ℝ)) ^ pMinus * criticalA u := by
              rw [mul_inv, hinv]
      have hum_pos : 0 < (u : ℝ) / (m : ℝ) := by positivity
      have hexp_eq : ((m : ℝ) / (u : ℝ)) ^ (2 + ν₀ + ν₀) *
          (((u : ℝ) / (m : ℝ)) * ((u : ℝ) / (m : ℝ)) ^ pMinus) =
          ((u : ℝ) / (m : ℝ)) ^ ζ := by
        have h1 : ((m : ℝ) / (u : ℝ)) ^ (2 + ν₀ + ν₀) =
            ((u : ℝ) / (m : ℝ)) ^ (-(2 + ν₀ + ν₀)) := by
          rw [Real.rpow_neg hum_pos.le, ← Real.inv_rpow hum_pos.le, inv_div]
        calc ((m : ℝ) / (u : ℝ)) ^ (2 + ν₀ + ν₀) *
              (((u : ℝ) / (m : ℝ)) * ((u : ℝ) / (m : ℝ)) ^ pMinus)
            = ((u : ℝ) / (m : ℝ)) ^ (-(2 + ν₀ + ν₀)) *
                (((u : ℝ) / (m : ℝ)) ^ (1 : ℝ) * ((u : ℝ) / (m : ℝ)) ^ pMinus) := by
              rw [h1, Real.rpow_one]
          _ = ((u : ℝ) / (m : ℝ)) ^ (-(2 + ν₀ + ν₀) + (1 + pMinus)) := by
              rw [← Real.rpow_add hum_pos, ← Real.rpow_add hum_pos]
          _ = ((u : ℝ) / (m : ℝ)) ^ ζ := by congr 1; dsimp [ν₀, ζ]; ring
      have hK_nn : 0 ≤ K := zero_le_one.trans (one_le_protectedBandLoss hJF hA_pos ι z m T ν₀)
      have hCcell_nn : 0 ≤ C_cell := (lt_of_lt_of_le (hA_pos 1) (le_max_left _ _)).le
      have hAu_nn : 0 ≤ criticalA u := (hA_pos u).le
      have hAm_nn : 0 ≤ criticalA m := (hA_pos m).le
      have hAm_ne : criticalA m ≠ 0 := (hA_pos m).ne'
      have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm1).ne'
      calc ∑ x ∈ fail_set k, ∑ t ∈ I, recEnergy J (F_cell t k x) ^ 2
          ≤ ∑ _x ∈ fail_set k, ((u : ℝ) * (C_cell / criticalA u)) :=
            Finset.sum_le_sum fun x hx => hper_kx k hk_mem x hx
        _ = ((fail_set k).card : ℝ) * ((u : ℝ) * (C_cell / criticalA u)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (K * ((m : ℝ) / (u : ℝ)) ^ (2 + ν₀ + ν₀)) *
              ((u : ℝ) * (C_cell / criticalA u)) :=
            mul_le_mul_of_nonneg_right hfail_card (by positivity)
        _ = C_cell * (m : ℝ) * (K / criticalA m) *
              (((m : ℝ) / (u : ℝ)) ^ (2 + ν₀ + ν₀) * ((u : ℝ) / (m : ℝ))) *
              (criticalA m / criticalA u) := by
            field_simp [hAm_ne, hm_ne]
        _ ≤ C_cell * (m : ℝ) * (K / criticalA m) *
              (((m : ℝ) / (u : ℝ)) ^ (2 + ν₀ + ν₀) * ((u : ℝ) / (m : ℝ))) *
              (c_A⁻¹ * ((u : ℝ) / (m : ℝ)) ^ pMinus) :=
            mul_le_mul_of_nonneg_left hAm_over_Au (by positivity)
        _ = C_cell * c_A⁻¹ * (m : ℝ) * (K / criticalA m) *
              (((m : ℝ) / (u : ℝ)) ^ (2 + ν₀ + ν₀) *
                (((u : ℝ) / (m : ℝ)) * ((u : ℝ) / (m : ℝ)) ^ pMinus)) := by ring
        _ = _ := by rw [hexp_eq]
    -- Geometric series `∑_{k=0}^{k_top} (2^k / m)^ζ ≤ (2^ζ / (2^ζ - 1)) * (2^{k_top} / m)^ζ`
    have hgeom : ∑ k ∈ Finset.range (k_top + 1), (((2 ^ k : ℕ) : ℝ) / (m : ℝ)) ^ ζ ≤
        ((2 : ℝ) ^ ζ / ((2 : ℝ) ^ ζ - 1)) * (((2 ^ k_top : ℕ) : ℝ) / (m : ℝ)) ^ ζ := by
      let r : ℝ := (2 : ℝ) ^ ζ
      have hr_gt1 : 1 < r := h2ζ_gt1
      have hterm : ∀ k : ℕ, (((2 ^ k : ℕ) : ℝ) / (m : ℝ)) ^ ζ = r ^ k * ((m : ℝ) ^ ζ)⁻¹ := by
        intro k
        rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv]
        congr 1; push_cast
        rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two, mul_comm,
            Real.rpow_mul zero_le_two, Real.rpow_natCast]
      simp_rw [hterm, ← Finset.sum_mul]
      have hgs : ∑ k ∈ Finset.range (k_top + 1), r ^ k = (r ^ (k_top + 1) - 1) / (r - 1) := by
        rw [geom_sum_eq hr_gt1.ne']
      rw [hgs]
      have hle : (r ^ (k_top + 1) - 1) / (r - 1) ≤ (r / (r - 1)) * r ^ k_top := by
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by linarith)]
        rw [pow_succ]; linarith
      calc ((r ^ (k_top + 1) - 1) / (r - 1)) * ((m : ℝ) ^ ζ)⁻¹
          ≤ ((r / (r - 1)) * r ^ k_top) * ((m : ℝ) ^ ζ)⁻¹ :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (r / (r - 1)) * (r ^ k_top * ((m : ℝ) ^ ζ)⁻¹) := by ring
    have hK_nn : 0 ≤ K := zero_le_one.trans (one_le_protectedBandLoss hJF hA_pos ι z m T ν₀)
    have hCcell_nn : 0 ≤ C_cell := (lt_of_lt_of_le (hA_pos 1) (le_max_left _ _)).le
    have hAm_nn : 0 ≤ criticalA m := (hA_pos m).le
    calc ∑ t ∈ I, recEnergy J (D_fail t) ^ 2
        ≤ ∑ k ∈ Finset.range (k_top + 1),
            C_cell * c_A⁻¹ * (m : ℝ) * (K / criticalA m) *
              (((2 ^ k : ℕ) : ℝ) / (m : ℝ)) ^ ζ :=
          hswap_sum.trans (Finset.sum_le_sum hscale_k)
      _ = C_cell * c_A⁻¹ * (m : ℝ) * (K / criticalA m) *
            ∑ k ∈ Finset.range (k_top + 1), (((2 ^ k : ℕ) : ℝ) / (m : ℝ)) ^ ζ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C_cell * c_A⁻¹ * (m : ℝ) * (K / criticalA m) *
            (((2 : ℝ) ^ ζ / ((2 : ℝ) ^ ζ - 1)) * (((2 ^ k_top : ℕ) : ℝ) / (m : ℝ)) ^ ζ) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = C_fail * (m : ℝ) * (K / criticalA m) * (((2 ^ k_top : ℕ) : ℝ) / (m : ℝ)) ^ ζ := by
          dsimp [C_fail]; ring

set_option maxHeartbeats 800000 in
/-- Average reciprocal energy of the active middle layers, including small m. -/
private theorem protected_recEnergy_I0_avg_le {V : Type} [Fintype V] [DecidableEq V]
    {pMinus pPlus c_A C_A c_F C_F C_sh C_row : ℝ} {j_off j₀ : ℕ}
    (hpM1 : 1 < pMinus) (hpM_lt : pMinus < 3 / 2)
    (hc_A : 0 < c_A) (hc_F : 0 < c_F) (hC_F : 0 < C_F) (hC_row : 0 < C_row)
    (hjoff2 : 2 ≤ j_off)
    (hA_pos : ∀ r, 0 < criticalA r)
    (hA_ratio : ∀ r r' : ℕ, 1 ≤ r → r ≤ r' →
      c_A * ((r' : ℝ) / (r : ℝ)) ^ pMinus ≤ criticalA r / criticalA r' ∧
      criticalA r / criticalA r' ≤ C_A * ((r' : ℝ) / (r : ℝ)) ^ pPlus)
    (F J : FiniteGraph V) (ι : Site → Option V) (β : ℝ) (z : Site) (m : ℕ)
    (v_def : V) (hm1 : 1 ≤ m) (hHom : IsHomogeneousInCube F ι β z (15 * m))
    (hJF : J.IsSubgraph F) (T : Finset V)
    (cells : BandCellEstimates F J ι z m j_off j₀ pMinus c_F C_F C_sh C_row) :
    let ν₀ : ℝ := (pMinus - 1) / 4
    let ζ : ℝ := (pMinus - 1) / 2
    let J_off : ℕ := max j_off (j₀ + 1)
    let emb : Site → V := fun q => (ι q).getD v_def
    let S_layer := protectedBandSites emb z m T
    let D_layer (t : ℕ) : Finset V := (S_layer t).image emb
    let I0 : Finset ℕ := Finset.Icc (3 * m + m / 2) (4 * m + m / 2)
    let K := protectedBandLoss F J ι z m T ν₀
    let c_pass : ℝ := (c_F / (2 * (13 : ℝ) ^ 3)) * c_A
    let C_cell : ℝ := max (criticalA 1) (32 * C_F / c_F ^ 2 * c_A⁻¹)
    let C_fail : ℝ := C_cell * c_A⁻¹ * ((2 : ℝ) ^ ζ / ((2 : ℝ) ^ ζ - 1))
    let C_rec : ℝ := max ((13 * ((2 ^ J_off : ℕ) : ℝ)) ^ 3 * (criticalA 1 / c_A))
      ((C_row / c_pass ^ 2) * ((2 ^ (J_off + 1) : ℕ) : ℝ) ^ (6 - 2 * pMinus) + C_fail)
    (I0.card : ℝ)⁻¹ * ∑ t ∈ I0, recEnergy J (D_layer t) ^ 2 ≤ C_rec * K / criticalA m := by
  classical
  intro ν₀ ζ J_off emb S_layer D_layer I0 K c_pass C_cell C_fail C_rec
  have hζ_pos : 0 < ζ := by dsimp [ζ]; linarith
  have h2ζ_gt1 : 1 < (2 : ℝ) ^ ζ := Real.one_lt_rpow one_lt_two hζ_pos
  have hI0_card : I0.card = m + 1 := by
    dsimp [I0]; rw [Nat.card_Icc]; omega
  have hI0_pos : (0 : ℝ) < (I0.card : ℝ) := by rw [hI0_card]; positivity
  have hK_ge1 : 1 ≤ K := one_le_protectedBandLoss hJF hA_pos ι z m T ν₀
  have hAm_le_A1 : criticalA m ≤ c_A⁻¹ * criticalA 1 := by
    have hrat := (hA_ratio 1 m le_rfl hm1).1
    have hge1 : (1 : ℝ) ≤ (m : ℝ) / ((1 : ℕ) : ℝ) := by simp; exact_mod_cast hm1
    have hca : c_A * criticalA m ≤ criticalA 1 :=
      (le_div_iff₀ (hA_pos m)).mp
        ((le_mul_of_one_le_right hc_A.le (Real.one_le_rpow hge1 (by linarith))).trans hrat)
    calc criticalA m = c_A⁻¹ * (c_A * criticalA m) := by field_simp [hc_A.ne']
      _ ≤ c_A⁻¹ * criticalA 1 := mul_le_mul_of_nonneg_left hca (inv_nonneg.mpr hc_A.le)
  by_cases hm_small : m < 2 ^ J_off
  · -- For `m < 2^{J_off}`, use the singleton bound `recEnergy J (D_layer t)^2 ≤ |D_layer t| ≤ (13 m)^3`
    have htriv : ∀ t ∈ I0, recEnergy J (D_layer t) ^ 2 ≤ (13 * ((2 ^ J_off : ℕ) : ℝ)) ^ 3 := by
      intro t _
      have hbi : D_layer t ⊆ (D_layer t).biUnion (fun v => ({v} : Finset V)) := fun v hv =>
        Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_singleton_self v⟩
      have hsub := recEnergy_sq_subadd J (D_layer t) (D_layer t) (fun v => {v}) hbi
      have hcard_D : (D_layer t).card ≤ (13 * 2 ^ J_off) ^ 3 := by
        calc (D_layer t).card
            ≤ (S_layer t).card := Finset.card_image_le
          _ ≤ (closedCube z (6 * m)).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = (2 * (6 * m) + 1) ^ 3 := card_closedCube_eq z (6 * m)
          _ ≤ (13 * 2 ^ J_off) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      calc recEnergy J (D_layer t) ^ 2
          ≤ ∑ v ∈ D_layer t, recEnergy J {v} ^ 2 := hsub
        _ ≤ ∑ _v ∈ D_layer t, (1 : ℝ) :=
            Finset.sum_le_sum fun v _ => by
              have := pow_le_pow_left₀ (recEnergy_nonneg J {v}) (recEnergy_singleton_le J v) 2
              simpa using this
        _ = ((D_layer t).card : ℝ) := by simp
        _ ≤ (13 * ((2 ^ J_off : ℕ) : ℝ)) ^ 3 := by exact_mod_cast hcard_D
    have havg : (I0.card : ℝ)⁻¹ * ∑ t ∈ I0, recEnergy J (D_layer t) ^ 2 ≤
        (13 * ((2 ^ J_off : ℕ) : ℝ)) ^ 3 := by
      calc (I0.card : ℝ)⁻¹ * ∑ t ∈ I0, recEnergy J (D_layer t) ^ 2
          ≤ (I0.card : ℝ)⁻¹ * ∑ _t ∈ I0, (13 * ((2 ^ J_off : ℕ) : ℝ)) ^ 3 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum htriv) (by positivity)
        _ = (13 * ((2 ^ J_off : ℕ) : ℝ)) ^ 3 := by
            rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hI0_pos.ne']
    have h1_le : (1 : ℝ) ≤ (criticalA 1 / c_A) / criticalA m := by
      rw [one_le_div (hA_pos m)]
      simpa [div_eq_mul_inv, mul_comm] using hAm_le_A1
    calc (I0.card : ℝ)⁻¹ * ∑ t ∈ I0, recEnergy J (D_layer t) ^ 2
        ≤ (13 * ((2 ^ J_off : ℕ) : ℝ)) ^ 3 * 1 * 1 := by linarith
      _ ≤ (13 * ((2 ^ J_off : ℕ) : ℝ)) ^ 3 * ((criticalA 1 / c_A) / criticalA m) * K :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1_le (by positivity)) hK_ge1 zero_le_one (by positivity)
      _ = ((13 * ((2 ^ J_off : ℕ) : ℝ)) ^ 3 * (criticalA 1 / c_A)) * K / criticalA m := by ring
      _ ≤ C_rec * K / criticalA m :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) (hA_pos m).le
  · -- For `m ≥ 2^{J_off}`, choose `k_top = Nat.log 2 (m / 2^{J_off})`
    push Not at hm_small
    let k_top : ℕ := Nat.log 2 (m / 2 ^ J_off)
    have hq_pos : 1 ≤ m / 2 ^ J_off := Nat.div_pos hm_small (Nat.one_le_pow _ 2 (by omega))
    have hk_top_le : 2 ^ J_off * 2 ^ k_top ≤ m := by
      have h1 : 2 ^ k_top ≤ m / 2 ^ J_off := Nat.pow_log_le_self 2 (by omega)
      calc 2 ^ J_off * 2 ^ k_top ≤ 2 ^ J_off * (m / 2 ^ J_off) := Nat.mul_le_mul_left _ h1
        _ ≤ m := Nat.mul_div_le m (2 ^ J_off)
    have hk_top_ge : m < 2 ^ (J_off + 1) * 2 ^ k_top := by
      have h1 : m / 2 ^ J_off < 2 ^ (k_top + 1) := Nat.lt_pow_succ_log_self (by omega) _
      have h2 : m < 2 ^ J_off * (m / 2 ^ J_off + 1) := by
        have := Nat.div_add_mod m (2 ^ J_off)
        have hmod := Nat.mod_lt m (Nat.pow_pos (show 0 < 2 by omega) (n := J_off))
        nlinarith
      have h3 : m / 2 ^ J_off + 1 ≤ 2 ^ (k_top + 1) := h1
      calc m < 2 ^ J_off * (m / 2 ^ J_off + 1) := h2
        _ ≤ 2 ^ J_off * 2 ^ (k_top + 1) := Nat.mul_le_mul_left _ h3
        _ = 2 ^ (J_off + 1) * 2 ^ k_top := by rw [pow_succ, pow_succ]; ring
    have hI0_bd : ∀ t ∈ I0, 3 * m ≤ t ∧ t ≤ 5 * m := fun t ht => by
      have := Finset.mem_Icc.mp ht; omega
    obtain ⟨G_pass, D_fail, hcov, hpass_bd, hfail_sum⟩ :=
      protected_layer_pass_fail hpM1 hc_A hc_F hC_F hjoff2 hA_pos hA_ratio
        F J ι β z m k_top v_def hm1 hHom hJF T hk_top_le cells I0 hI0_bd
    -- `J.pairMeasure Vm Vm ≤ C_row * A_m`
    let Vm := embeddedUniform ι (bandSet z m)
    have h6_sub15 : closedCube z (6 * m) ⊆ closedCube z (15 * m) :=
      AppA1Local261GProof.closedCube_mono z (by omega)
    have hemb_eq : ∀ q ∈ closedCube z (15 * m), ι q = some (emb q) := fun q hq => by
      have hsome := hHom.emb_some q hq
      dsimp [emb]; cases h : ι q with
      | none => simp [h] at hsome
      | some v => rfl
    have hVm_en : J.pairMeasure Vm Vm ≤ C_row * criticalA m := by
      have hVm_nn : ∀ w, 0 ≤ Vm w := fun w =>
        Finset.sum_nonneg fun y _ => by unfold uniformWeight; split_ifs <;> positivity
      have hJ_le_F : J.pairMeasure Vm Vm ≤ F.pairMeasure Vm Vm := by
        unfold FiniteGraph.pairMeasure
        exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (fg_pair_mono hJF a b) (mul_nonneg (hVm_nn a) (hVm_nn b))
      have hF_en : F.pairMeasure Vm Vm ≤ C_row * criticalA m := by
        have hB := Finset.sdiff_subset (s := closedCube z (6 * m)) (t := openCube z (2 * m))
        have hrew := pairMeasure_embeddedUniform_self_eq F ι β z (15 * m) hHom (bandSet z m)
          (hB.trans h6_sub15) v_def
        rw [hrew]
        have hband_ne : (bandSet z m).Nonempty := by
          refine ⟨z + fun _ => (2 * m : ℤ), ?_⟩
          unfold bandSet; rw [Finset.mem_sdiff, mem_closedCube_iff_supDist]
          refine ⟨?_, ?_⟩
          · unfold supDist supNorm; refine Finset.sup_le fun i _ => ?_
            change ((z i + (2 * m : ℤ)) - z i).natAbs ≤ 6 * m; omega
          · intro hopen; unfold openCube at hopen; rw [Fintype.mem_piFinset] at hopen
            have h0 := Finset.mem_Ioo.mp (hopen 0)
            change z 0 - (2 * m : ℤ) < z 0 + (2 * m : ℤ) ∧ z 0 + (2 * m : ℤ) < z 0 + (2 * m : ℤ) at h0
            omega
        have hsum_w : ∑ w ∈ bandSet z m, uniformWeight (bandSet z m) w = 1 := by
          unfold uniformWeight
          rw [Finset.sum_congr rfl (fun w hw => ite_eq_left hw), Finset.sum_const, nsmul_eq_mul,
              mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hband_ne.card_pos.ne')]
        calc ∑ w ∈ bandSet z m, uniformWeight (bandSet z m) w *
                F.pairMeasure (fun v => if v = emb w then 1 else 0) Vm
            ≤ ∑ w ∈ bandSet z m, uniformWeight (bandSet z m) w * (C_row * criticalA m) :=
              Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left
                (cells.hrow_6m w (hB hw) (emb w) (hemb_eq w (h6_sub15 (hB hw))))
                (by unfold uniformWeight; rw [ite_eq_left hw]; positivity)
          _ = C_row * criticalA m := by rw [← Finset.sum_mul, hsum_w, one_mul]
      exact hJ_le_F.trans hF_en
    -- Passing part bound for each `t ∈ I0`
    have hcpass_pos : 0 < c_pass := by dsimp [c_pass]; positivity
    have hpass_en : ∀ t ∈ I0, recEnergy J (G_pass t) ^ 2 ≤
        (C_row / c_pass ^ 2) * ((2 ^ (J_off + 1) : ℕ) : ℝ) ^ (6 - 2 * pMinus) / criticalA m := by
      intro t ht
      have hc_lo_pos : 0 < c_pass * (((2 ^ k_top : ℕ) : ℝ) / (m : ℝ)) ^ (3 - pMinus) * criticalA m := by
        have := hA_pos m; positivity
      have hrec := recEnergy_sq_of_row_lower J (G_pass t) Vm hc_lo_pos
        (mul_nonneg hC_row.le (hA_pos m).le) (fun v hv => (hpass_bd t ht v hv).1) hVm_en
      have hratio_le : ((m : ℝ) / ((2 ^ k_top : ℕ) : ℝ)) ≤ ((2 ^ (J_off + 1) : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        exact_mod_cast hk_top_ge.le
      have hinv_pow : (((((2 ^ k_top : ℕ) : ℝ) / (m : ℝ)) ^ (3 - pMinus)) ^ 2)⁻¹ =
          ((m : ℝ) / ((2 ^ k_top : ℕ) : ℝ)) ^ (6 - 2 * pMinus) := by
        have hum_pos : 0 < ((2 ^ k_top : ℕ) : ℝ) / (m : ℝ) := by positivity
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hum_pos.le,
            ← Real.inv_rpow hum_pos.le, inv_div]
        congr 1; push_cast; ring
      have hpow_le : ((m : ℝ) / ((2 ^ k_top : ℕ) : ℝ)) ^ (6 - 2 * pMinus) ≤
          ((2 ^ (J_off + 1) : ℕ) : ℝ) ^ (6 - 2 * pMinus) := by
        have h6_pos : 0 ≤ 6 - 2 * pMinus := by linarith
        exact Real.rpow_le_rpow (by positivity) hratio_le h6_pos
      have hAm_ne : criticalA m ≠ 0 := (hA_pos m).ne'
      calc recEnergy J (G_pass t) ^ 2
          ≤ C_row * criticalA m /
              (c_pass * (((2 ^ k_top : ℕ) : ℝ) / (m : ℝ)) ^ (3 - pMinus) * criticalA m) ^ 2 := hrec
        _ = (C_row / c_pass ^ 2) * (((((2 ^ k_top : ℕ) : ℝ) / (m : ℝ)) ^ (3 - pMinus)) ^ 2)⁻¹ /
              criticalA m := by
            have hne : ((((2 ^ k_top : ℕ) : ℝ) / (m : ℝ)) ^ (3 - pMinus)) ^ 2 ≠ 0 := by positivity
            field_simp [hcpass_pos.ne', hAm_ne, hne]
        _ = (C_row / c_pass ^ 2) * ((m : ℝ) / ((2 ^ k_top : ℕ) : ℝ)) ^ (6 - 2 * pMinus) /
              criticalA m := by rw [hinv_pow]
        _ ≤ (C_row / c_pass ^ 2) * ((2 ^ (J_off + 1) : ℕ) : ℝ) ^ (6 - 2 * pMinus) /
              criticalA m :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (hA_pos m).le
    -- Combine `G_pass t` and `D_fail t` via `recEnergy_sq_subadd`
    have hsplit_t : ∀ t ∈ I0, recEnergy J (D_layer t) ^ 2 ≤
        recEnergy J (G_pass t) ^ 2 + recEnergy J (D_fail t) ^ 2 := by
      intro t ht
      have hsub : D_layer t ⊆ ({true, false} : Finset Bool).biUnion
          (fun b => if b then G_pass t else D_fail t) := by
        intro v hv
        rcases Finset.mem_union.mp ((hcov t ht).1 hv) with h1 | h2
        · exact Finset.mem_biUnion.mpr ⟨true, by simp, h1⟩
        · exact Finset.mem_biUnion.mpr ⟨false, by simp, h2⟩
      have hsubadd := recEnergy_sq_subadd J (D_layer t) ({true, false} : Finset Bool)
        (fun b => if b then G_pass t else D_fail t) hsub
      rw [Finset.sum_pair (by decide)] at hsubadd
      simpa using hsubadd
    have hfail_le1 : (((2 ^ k_top : ℕ) : ℝ) / (m : ℝ)) ^ ζ ≤ 1 := by
      have h1 : ((2 ^ k_top : ℕ) : ℝ) / (m : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr hm1)]
        have : 2 ^ k_top ≤ m := by
          have : 1 ≤ 2 ^ J_off := Nat.one_le_pow _ 2 (by omega)
          nlinarith
        exact_mod_cast this
      exact Real.rpow_le_one (by positivity) h1 hζ_pos.le
    have hm_over_I0 : (I0.card : ℝ)⁻¹ * (m : ℝ) ≤ 1 := by
      rw [inv_mul_le_iff₀ hI0_pos, mul_one, hI0_card]
      exact_mod_cast (by omega : m ≤ m + 1)
    have hCfail_nn : 0 ≤ C_fail := by
      have : 0 ≤ C_cell := (lt_of_lt_of_le (hA_pos 1) (le_max_left _ _)).le
      dsimp [C_fail]; positivity
    have hfail_avg : (I0.card : ℝ)⁻¹ * ∑ t ∈ I0, recEnergy J (D_fail t) ^ 2 ≤
        C_fail * K / criticalA m := by
      have hAm_nn : 0 ≤ criticalA m := (hA_pos m).le
      have hK_nn : 0 ≤ K := by linarith
      calc (I0.card : ℝ)⁻¹ * ∑ t ∈ I0, recEnergy J (D_fail t) ^ 2
          ≤ (I0.card : ℝ)⁻¹ * (C_fail * (m : ℝ) * (K / criticalA m) *
              (((2 ^ k_top : ℕ) : ℝ) / (m : ℝ)) ^ ζ) :=
            mul_le_mul_of_nonneg_left hfail_sum (by positivity)
        _ ≤ (I0.card : ℝ)⁻¹ * (C_fail * (m : ℝ) * (K / criticalA m) * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfail_le1 (by positivity)) (by positivity)
        _ = ((I0.card : ℝ)⁻¹ * (m : ℝ)) * (C_fail * K / criticalA m) := by ring
        _ ≤ 1 * (C_fail * K / criticalA m) :=
            mul_le_mul_of_nonneg_right hm_over_I0 (by positivity)
        _ = C_fail * K / criticalA m := one_mul _
    have hpass_avg : (I0.card : ℝ)⁻¹ * ∑ t ∈ I0, recEnergy J (G_pass t) ^ 2 ≤
        (C_row / c_pass ^ 2) * ((2 ^ (J_off + 1) : ℕ) : ℝ) ^ (6 - 2 * pMinus) * K / criticalA m := by
      have hAm_nn : 0 ≤ criticalA m := (hA_pos m).le
      calc (I0.card : ℝ)⁻¹ * ∑ t ∈ I0, recEnergy J (G_pass t) ^ 2
          ≤ (I0.card : ℝ)⁻¹ * ∑ _t ∈ I0,
              ((C_row / c_pass ^ 2) * ((2 ^ (J_off + 1) : ℕ) : ℝ) ^ (6 - 2 * pMinus) / criticalA m) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpass_en) (by positivity)
        _ = ((C_row / c_pass ^ 2) * ((2 ^ (J_off + 1) : ℕ) : ℝ) ^ (6 - 2 * pMinus) / criticalA m) * 1 := by
            rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hI0_pos.ne', mul_one]
        _ ≤ ((C_row / c_pass ^ 2) * ((2 ^ (J_off + 1) : ℕ) : ℝ) ^ (6 - 2 * pMinus) / criticalA m) * K :=
            mul_le_mul_of_nonneg_left hK_ge1 (by positivity)
        _ = _ := by ring
    calc (I0.card : ℝ)⁻¹ * ∑ t ∈ I0, recEnergy J (D_layer t) ^ 2
        ≤ (I0.card : ℝ)⁻¹ * ∑ t ∈ I0, (recEnergy J (G_pass t) ^ 2 + recEnergy J (D_fail t) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsplit_t) (by positivity)
      _ = (I0.card : ℝ)⁻¹ * ∑ t ∈ I0, recEnergy J (G_pass t) ^ 2 +
          (I0.card : ℝ)⁻¹ * ∑ t ∈ I0, recEnergy J (D_fail t) ^ 2 := by
          rw [Finset.sum_add_distrib, mul_add]
      _ ≤ (C_row / c_pass ^ 2) * ((2 ^ (J_off + 1) : ℕ) : ℝ) ^ (6 - 2 * pMinus) * K / criticalA m +
          C_fail * K / criticalA m := add_le_add hpass_avg hfail_avg
      _ = ((C_row / c_pass ^ 2) * ((2 ^ (J_off + 1) : ℕ) : ℝ) ^ (6 - 2 * pMinus) + C_fail) *
            K / criticalA m := by ring
      _ ≤ C_rec * K / criticalA m :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)) (hA_pos m).le

set_option maxHeartbeats 1200000 in
/-- Geometric interval recursion for positive prediction. Each step uses the
active part of a farther shell to estimate predictions on the current shell. -/
private theorem protected_posPred_I0_bound {V : Type} [Fintype V] [DecidableEq V]
    (hPosPred : HuangPositivePrediction) (hVisit : HuangVisitMoments)
    {pMinus pPlus c_A C_A c_F C_F C_sh C_row C_loc : ℝ} {j_off j₀ : ℕ}
    (hpM1 : 1 < pMinus) (hpP1 : pMinus < pPlus) (hpP2 : pPlus < 3 / 2)
    (hc_A : 0 < c_A) (hC_A : 0 < C_A) (hc_F : 0 < c_F) (hC_F : 0 < C_F)
    (hC_row : 0 < C_row) (hC_loc : 0 < C_loc) (hjoff2 : 2 ≤ j_off)
    (hA_pos : ∀ r, 0 < criticalA r)
    (hA_ratio : ∀ r r' : ℕ, 1 ≤ r → r ≤ r' →
      c_A * ((r' : ℝ) / (r : ℝ)) ^ pMinus ≤ criticalA r / criticalA r' ∧
      criticalA r / criticalA r' ≤ C_A * ((r' : ℝ) / (r : ℝ)) ^ pPlus)
    (F J : FiniteGraph V) (ι : Site → Option V) (β : ℝ) (z : Site) (m : ℕ)
    (v_def i : V) (hm1 : 1 ≤ m) (hHom : IsHomogeneousInCube F ι β z (15 * m))
    (hJF : J.IsSubgraph F) (T : Finset V)
    (hloc_i : ∀ (q : Site) (d : ℕ), 1 ≤ d → d ≤ m →
      boxMean β (closedCube q d) (boundaryField β (closedCube q d) (fun _ => 1)) q ≤
        C_loc * √(criticalA d))
    (cells : BandCellEstimates F J ι z m j_off j₀ pMinus c_F C_F C_sh C_row)
    (I_seq I_far : ℕ → Finset ℕ)
    (hI0_eq : I_seq 0 = Finset.Icc (3 * m + m / 2) (4 * m + m / 2))
    (hI_in : ∀ j, ∀ t ∈ I_seq j, 3 * m ≤ t ∧ t ≤ 5 * m)
    (hI_active : ∀ j, 16 * 2 ^ (j + 1) ≤ m →
      (m : ℝ) / (2 : ℝ) ^ (j + 2) ≤ ((I_seq j).card : ℝ) ∧
      I_far (j + 1) ⊆ I_seq (j + 1) ∧
      (I_far (j + 1)).Nonempty ∧
      ((I_seq (j + 1)).card : ℝ) ≤ 16 * ((I_far (j + 1)).card : ℝ) ∧
      (∀ t ∈ I_seq j, ∀ s ∈ I_far (j + 1),
        let gap : ℕ := if t ≥ s then t - s else s - t
        m / 2 ^ (j + 3) + 1 ≤ gap ∧ gap ≤ 2 * m) ∧
      (∀ t ∈ I_seq j, ∀ s ∈ I_far (j + 1),
        ∀ q ∈ protectedBandSites (fun w => (ι w).getD v_def) z m T t,
        (J.deleteVertices ((protectedBandSites (fun w => (ι w).getD v_def) z m T s).image
          (fun w => (ι w).getD v_def))).pair i ((ι q).getD v_def) = 0)) :
    let ν₀ : ℝ := (pMinus - 1) / 4
    let ζ : ℝ := (pMinus - 1) / 2
    let J_off : ℕ := max j_off (j₀ + 1)
    let emb : Site → V := fun q => (ι q).getD v_def
    let S_layer := protectedBandSites emb z m T
    let D_layer (t : ℕ) : Finset V := (S_layer t).image emb
    let Vm := embeddedUniform ι (bandSet z m)
    let K := protectedBandLoss F J ι z m T ν₀
    let c_pass : ℝ := (c_F / (2 * (13 : ℝ) ^ 3)) * c_A
    let C_cell : ℝ := max (criticalA 1) (32 * C_F / c_F ^ 2 * c_A⁻¹)
    let C_fail : ℝ := C_cell * c_A⁻¹ * ((2 : ℝ) ^ ζ / ((2 : ℝ) ^ ζ - 1))
    let C_buf : ℝ := 64 * C_loc ^ 2 * C_A * (2 : ℝ) ^ (4 * pPlus)
    let C_F1 : ℝ := 4 * C_buf * C_fail
    let E_0 : ℝ := pPlus + (1 + pPlus) * (12 - 4 * pMinus) / ζ
    let lam_exp : ℝ := max (E_0 + 1) (max 9 (9 * (1 + pPlus) / ζ))
    let lam : ℝ := (2 : ℝ) ^ (-lam_exp)
    let C_pass_p : ℝ := 2 * C_row / c_pass ^ 2
    let C_u_base : ℝ := max ((2 : ℝ) ^ (J_off + 2)) (2 * (2 * C_F1 / lam) ^ (1 / ζ))
    let C_step : ℝ := (C_pass_p ^ 2 * C_buf / (2 * lam)) * C_u_base ^ (12 - 4 * pMinus)
    let C_stop : ℝ := (13 : ℝ) ^ 9 * (criticalA 1 / c_A) *
      max ((32 : ℝ) ^ 9) (max (((2 : ℝ) ^ (J_off + 1)) ^ 9) ((2 * C_F1 / lam) ^ (9 / ζ)))
    let P_pred : ℝ := max 1 (max ((12 - 4 * pMinus) / ζ) (9 / ζ))
    let C_pred : ℝ := C_stop + 2 * C_step
    ((I_seq 0).card : ℝ)⁻¹ * ∑ t ∈ I_seq 0, posPred J (D_layer t) i ^ 2 ≤
      C_pred * K ^ P_pred * J.pairMeasure (fun w => if w = i then 1 else 0) Vm ^ 2 / criticalA m := by
  classical
  intro ν₀ ζ J_off emb S_layer D_layer Vm K c_pass C_cell C_fail C_buf C_F1
    E_0 lam_exp lam C_pass_p C_u_base C_step C_stop P_pred C_pred
  have hζ_pos : 0 < ζ := by dsimp [ζ]; linarith
  have h2ζ_gt1 : 1 < (2 : ℝ) ^ ζ := Real.one_lt_rpow one_lt_two hζ_pos
  have hcpass_pos : 0 < c_pass := by dsimp [c_pass]; positivity
  have hCcell_pos : 0 < C_cell := lt_of_lt_of_le (hA_pos 1) (le_max_left _ _)
  have hCfail_pos : 0 < C_fail := by dsimp [C_fail]; positivity
  have hCbuf_pos : 0 < C_buf := by dsimp [C_buf]; positivity
  have hCF1_pos : 0 < C_F1 := by dsimp [C_F1]; positivity
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos zero_lt_two _
  have hCubase_pos : 0 < C_u_base := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hCstep_pos : 0 < C_step := by dsimp [C_step]; positivity
  have hCstop_pos : 0 < C_stop := by
    have hA1 := hA_pos 1
    dsimp [C_stop]; positivity
  have h12_pos : 0 < 12 - 4 * pMinus := by linarith
  have hK_ge1 : 1 ≤ K := one_le_protectedBandLoss hJF hA_pos ι z m T ν₀
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge1
  have h6_sub15 : closedCube z (6 * m) ⊆ closedCube z (15 * m) :=
    AppA1Local261GProof.closedCube_mono z (by omega)
  have hemb_eq : ∀ q ∈ closedCube z (15 * m), ι q = some (emb q) := fun q hq => by
    have hsome := hHom.emb_some q hq
    dsimp [emb]; cases h : ι q with
    | none => simp [h] at hsome
    | some v => rfl
  let h_i : ℝ := J.pairMeasure (fun w => if w = i then 1 else 0) Vm
  have hhi_nn : 0 ≤ h_i := by
    dsimp [h_i, FiniteGraph.pairMeasure]
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (by split_ifs <;> norm_num)
        (Finset.sum_nonneg fun _ _ => by unfold uniformWeight; split_ifs <;> positivity))
        (fg_pair_nonneg J a b)
  let P (j : ℕ) : ℝ :=
    if (I_seq j).Nonempty then ((I_seq j).card : ℝ)⁻¹ * ∑ t ∈ I_seq j, posPred J (D_layer t) i ^ 2
    else 0
  have hP_nn : ∀ j, 0 ≤ P j := fun j => by
    dsimp [P]; split_ifs
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · exact le_rfl
  have hI0_ne : (I_seq 0).Nonempty := by
    rw [hI0_eq]; exact ⟨3 * m + m / 2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hP0_eq : P 0 = ((I_seq 0).card : ℝ)⁻¹ * ∑ t ∈ I_seq 0, posPred J (D_layer t) i ^ 2 := by
    dsimp [P]; rw [ite_eq_left hI0_ne]
  -- Define target real scale `r_tgt j` and active condition
  let r_tgt (j : ℕ) : ℝ :=
    (m : ℝ) * min ((2 : ℝ) ^ (-(J_off + 1 : ℤ)))
      ((lam / (2 * C_F1 * K * (2 : ℝ) ^ ((1 + pPlus) * (j : ℝ)))) ^ (1 / ζ))
  let active (j : ℕ) : Prop := 16 * 2 ^ (j + 1) ≤ m ∧ 1 ≤ r_tgt j
  -- Find first non-active `J` (exists since `16 * 2^(m + 1) > m`)
  have hex_stop : ∃ j : ℕ, ¬ active j := by
    refine ⟨m, fun h => ?_⟩
    have hpow : m < 2 ^ (m + 1) := Nat.lt_pow_self (by omega : 1 < 2) |>.trans
      (Nat.pow_lt_pow_right (by omega) (by omega : m < m + 1))
    omega
  let J_stop : ℕ := Nat.find hex_stop
  have hJ_not_act : ¬ active J_stop := Nat.find_spec hex_stop
  have hJ_lt_act : ∀ j < J_stop, active j := fun j hj => by
    have := Nat.find_min hex_stop hj; push Not at this; exact this
  -- 1. For every `j < J_stop`, prove
  --    `P j ≤ lam * P (j + 1) + (C_step * K^{P_pred} * h_i^2 / A_m) * (2^{E_0})^j`
  have hstep : ∀ j < J_stop,
      P j ≤ lam * P (j + 1) +
        (C_step * K ^ P_pred * h_i ^ 2 / criticalA m) * ((2 : ℝ) ^ E_0) ^ j := by
    intro j hj
    obtain ⟨hm_ge_j, hr_ge1⟩ := hJ_lt_act j hj
    obtain ⟨hIj_card, hfar_sub, hfar_ne, hfar_ratio, hgap_bd, hsep_j⟩ := hI_active j hm_ge_j
    have hIj_ne : (I_seq j).Nonempty := by
      have hpos : (0 : ℝ) < ((I_seq j).card : ℝ) := lt_of_lt_of_le (by positivity) hIj_card
      exact Finset.card_pos.mp (by exact_mod_cast hpos)
    have hIj1_ne : (I_seq (j + 1)).Nonempty := hfar_ne.mono hfar_sub
    have hPj_eq : P j = ((I_seq j).card : ℝ)⁻¹ * ∑ t ∈ I_seq j, posPred J (D_layer t) i ^ 2 := by
      dsimp [P]; rw [ite_eq_left hIj_ne]
    have hPj1_eq : P (j + 1) =
        ((I_seq (j + 1)).card : ℝ)⁻¹ * ∑ s ∈ I_seq (j + 1), posPred J (D_layer s) i ^ 2 := by
      dsimp [P]; rw [ite_eq_left hIj1_ne]
    -- For all `t ∈ I_seq j` and `v ∈ D_layer t`,
    -- `J.pair i v ≤ q_max := √(C_buf * 2^{pPlus * j} * A_m * P (j + 1))`
    let q_max : ℝ := √(C_buf * (2 : ℝ) ^ (pPlus * (j : ℝ)) * criticalA m * P (j + 1))
    have hq_nn : 0 ≤ q_max := Real.sqrt_nonneg _
    have hq_sq : q_max ^ 2 = C_buf * (2 : ℝ) ^ (pPlus * (j : ℝ)) * criticalA m * P (j + 1) :=
      Real.sq_sqrt (mul_nonneg (mul_nonneg (mul_nonneg hCbuf_pos.le (by positivity)) (hA_pos m).le) (hP_nn _))
    have hbuf : ∀ t ∈ I_seq j, ∀ v ∈ D_layer t, J.pair i v ≤ q_max := by
      intro t ht v hv
      obtain ⟨q, hq_layer, rfl⟩ := Finset.mem_image.mp hv
      have hq_in6 : q ∈ closedCube z (6 * m) := (Finset.mem_filter.mp hq_layer).1
      have hqt : supDist q z = t := (Finset.mem_filter.mp hq_layer).2.1
      have hpt_s : ∀ s ∈ I_far (j + 1),
          J.pair i (emb q) ^ 2 ≤
            4 * C_loc ^ 2 * C_A * (2 : ℝ) ^ (4 * pPlus) * (2 : ℝ) ^ (pPlus * (j : ℝ)) *
              criticalA m * posPred J (D_layer s) i ^ 2 := by
        intro s hs
        have hdel0 : (J.deleteVertices (D_layer s)).pair i (emb q) = 0 :=
          hsep_j t ht s hs q hq_layer
        have hpp := hPosPred J (D_layer s) i (emb q)
        rw [hdel0, sub_zero] at hpp
        -- Local box `closedCube q d` with `d = min m (gap - 1)` is disjoint from `S_layer s`
        let gap : ℕ := if t ≥ s then t - s else s - t
        have hgap := hgap_bd t ht s hs
        let d : ℕ := min m (gap - 1)
        have hd1 : 1 ≤ d := by
          have h4m : 4 * 2 ^ (j + 3) ≤ m := by rw [pow_succ, pow_succ] at *; omega
          have hdiv1 : 1 ≤ m / 2 ^ (j + 3) :=
            Nat.div_pos (by omega) (Nat.one_le_pow _ 2 (by omega))
          have hg1 : m / 2 ^ (j + 3) + 1 ≤ gap := hgap.1
          dsimp [d]; omega
        have hd_le_m : d ≤ m := min_le_left _ _
        have hQd_sub : closedCube q d ⊆ closedCube z (15 * m - 1) := by
          intro w hw
          have h1 := (mem_closedCube_iff_supDist q w d).mp hw
          have h2 := (mem_closedCube_iff_supDist z q (6 * m)).mp hq_in6
          have htri := supDist_triangle_bc w q z
          exact (mem_closedCube_iff_supDist z w (15 * m - 1)).mpr (by omega)
        have hQd_disj : ∀ w ∈ closedCube q d, ∀ vw : V, ι w = some vw → vw ∉ D_layer s := by
          intro w hw vw hιw hmem
          obtain ⟨w', hw'_l, hww'⟩ := Finset.mem_image.mp hmem
          have hw'_in6 : w' ∈ closedCube z (6 * m) := (Finset.mem_filter.mp hw'_l).1
          have hw'_s : supDist w' z = s := (Finset.mem_filter.mp hw'_l).2.1
          have hw_15 : w ∈ closedCube z (15 * m) :=
            AppA1Local261GProof.closedCube_mono z (by omega) (hQd_sub hw)
          have hιw' : ι w' = some vw := (hemb_eq w' (h6_sub15 hw'_in6)).trans (congrArg some hww')
          have heq : w = w' := hHom.emb_inj w hw_15 w' (h6_sub15 hw'_in6) (hιw.trans hιw'.symm)
          subst heq
          have h1 := (mem_closedCube_iff_supDist q w d).mp hw
          have htri1 := supDist_triangle_bc w q z
          have htri2 := supDist_triangle_bc q w z
          rw [supDist_symm_bc q w] at htri2
          have hd_le_gap : d ≤ gap - 1 := min_le_right _ _
          have hgap_pos : 1 ≤ gap := by have := hgap.1; omega
          have hle_gap1 : supDist w q ≤ gap - 1 := h1.trans hd_le_gap
          have hle_gap2 : supDist q w ≤ gap - 1 := by rw [supDist_symm_bc]; exact hle_gap1
          have htri2' : supDist q z ≤ supDist q w + supDist w z := supDist_triangle_bc q w z
          dsimp [gap] at hle_gap1 hle_gap2 hgap_pos
          split_ifs at hle_gap1 hle_gap2 hgap_pos <;> omega
        have hq_not_Ds : emb q ∉ D_layer s :=
          hQd_disj q ((mem_closedCube_iff_supDist q q d).mpr (by simp [supDist, supNorm]))
            (emb q) (hemb_eq q (h6_sub15 hq_in6))
        have hpred_v : posPred J (D_layer s) (emb q) ≤
            J.condMeanOnConst (D_layer s) true (fun σ => spin (σ (emb q))) :=
          posPred_le_condMeanOnConst J (D_layer s) (emb q) hq_not_Ds
        have hcm_le : J.condMeanOnConst (D_layer s) true (fun σ => spin (σ (emb q))) ≤
            C_loc * √(criticalA d) :=
          (fg_condMeanOnConst_le_boxMean_plus F J ι β z (15 * m) (by omega) hHom hJF
            (closedCube q d) hQd_sub q
            ((mem_closedCube_iff_supDist q q d).mpr (by simp [supDist, supNorm]))
            (emb q) (hemb_eq q (h6_sub15 hq_in6)) (D_layer s) hQd_disj).trans
            (hloc_i q d hd1 hd_le_m)
        -- Bound `criticalA d ≤ C_A * 2^{4 pPlus} * 2^{pPlus * j} * criticalA m`
        have hd_ge : (m : ℝ) / (2 : ℝ) ^ (j + 4) ≤ (d : ℝ) := by
          have hm_div : m / 2 ^ (j + 3) ≤ d := by
            have hg1 := hgap.1
            have hle_m : m / 2 ^ (j + 3) ≤ m := Nat.div_le_self _ _
            dsimp [d]; omega
          have h2q : m ≤ 2 * (2 ^ (j + 3) * (m / 2 ^ (j + 3))) := by
            have hq1 : 1 ≤ m / 2 ^ (j + 3) := by
              have : 4 * 2 ^ (j + 3) ≤ m := by rw [pow_succ, pow_succ] at *; omega
              exact Nat.div_pos (by omega) (Nat.one_le_pow _ 2 (by omega))
            have hrem := Nat.div_add_mod m (2 ^ (j + 3))
            have hmlt := Nat.mod_lt m (Nat.pow_pos (show 0 < 2 by omega) (n := j + 3))
            nlinarith
          have hcast : (m : ℝ) ≤ (2 : ℝ) ^ (j + 4) * (d : ℝ) := by
            have : m ≤ 2 ^ (j + 4) * d := by
              calc m ≤ 2 * (2 ^ (j + 3) * (m / 2 ^ (j + 3))) := h2q
                _ = 2 ^ (j + 4) * (m / 2 ^ (j + 3)) := by rw [pow_succ]; ring
                _ ≤ 2 ^ (j + 4) * d := Nat.mul_le_mul_left _ hm_div
            exact_mod_cast this
          exact (div_le_iff₀' (by positivity)).mpr hcast
        have hAd_le : criticalA d ≤
            C_A * (2 : ℝ) ^ (4 * pPlus) * (2 : ℝ) ^ (pPlus * (j : ℝ)) * criticalA m := by
          have hrat := (div_le_iff₀ (hA_pos m)).mp (hA_ratio d m hd1 hd_le_m).2
          have hmd : (m : ℝ) / (d : ℝ) ≤ (2 : ℝ) ^ (j + 4) := by
            rw [div_le_iff₀ (Nat.cast_pos.mpr hd1)]
            have := (div_le_iff₀' (by positivity : (0 : ℝ) < (2 : ℝ) ^ (j + 4))).mp hd_ge
            linarith
          have hpow : ((m : ℝ) / (d : ℝ)) ^ pPlus ≤
              (2 : ℝ) ^ (4 * pPlus) * (2 : ℝ) ^ (pPlus * (j : ℝ)) := by
            calc ((m : ℝ) / (d : ℝ)) ^ pPlus
                ≤ ((2 : ℝ) ^ (j + 4)) ^ pPlus := Real.rpow_le_rpow (by positivity) hmd (by linarith)
              _ = (2 : ℝ) ^ (((j + 4 : ℕ) : ℝ) * pPlus) := by
                  rw [← Real.rpow_natCast (2 : ℝ) (j + 4), ← Real.rpow_mul zero_le_two]
              _ = (2 : ℝ) ^ (4 * pPlus) * (2 : ℝ) ^ (pPlus * (j : ℝ)) := by
                  rw [← Real.rpow_add zero_lt_two]; congr 1; push_cast; ring
          have hmul_ca := mul_le_mul_of_nonneg_left hpow hC_A.le
          rw [← mul_assoc] at hmul_ca
          exact hrat.trans (mul_le_mul_of_nonneg_right hmul_ca (hA_pos m).le)
        have hpair_le : J.pair i (emb q) ≤ 2 * (C_loc * √(criticalA d)) * posPred J (D_layer s) i := by
          have h1 := hpred_v.trans hcm_le
          have h2 : 2 * posPred J (D_layer s) i * posPred J (D_layer s) (emb q) ≤
              2 * posPred J (D_layer s) i * (C_loc * √(criticalA d)) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two (posPred_nonneg _ _ _))
          linarith
        have hsq := pow_le_pow_left₀ (fg_pair_nonneg J i (emb q)) hpair_le 2
        calc J.pair i (emb q) ^ 2
            ≤ (2 * (C_loc * √(criticalA d)) * posPred J (D_layer s) i) ^ 2 := hsq
          _ = 4 * C_loc ^ 2 * criticalA d * posPred J (D_layer s) i ^ 2 := by
              rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (hA_pos d).le]; ring
          _ ≤ 4 * C_loc ^ 2 * (C_A * (2 : ℝ) ^ (4 * pPlus) * (2 : ℝ) ^ (pPlus * (j : ℝ)) *
                criticalA m) * posPred J (D_layer s) i ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hAd_le (by positivity)) (sq_nonneg _)
          _ = _ := by ring
      -- Average over `s ∈ I_far (j + 1)`
      have hfar_pos : (0 : ℝ) < ((I_far (j + 1)).card : ℝ) :=
        Nat.cast_pos.mpr hfar_ne.card_pos
      have hIj1_pos : (0 : ℝ) < ((I_seq (j + 1)).card : ℝ) :=
        Nat.cast_pos.mpr hIj1_ne.card_pos
      have hsum_far : ∑ s ∈ I_far (j + 1), posPred J (D_layer s) i ^ 2 ≤
          16 * ((I_far (j + 1)).card : ℝ) * P (j + 1) := by
        rw [hPj1_eq]
        have hsub_s : ∑ s ∈ I_far (j + 1), posPred J (D_layer s) i ^ 2 ≤
            ∑ s ∈ I_seq (j + 1), posPred J (D_layer s) i ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hfar_sub fun _ _ _ => sq_nonneg _
        have h1 : 16 * ((I_far (j + 1)).card : ℝ) *
            (((I_seq (j + 1)).card : ℝ)⁻¹ * ∑ s ∈ I_seq (j + 1), posPred J (D_layer s) i ^ 2) =
            (16 * ((I_far (j + 1)).card : ℝ) / ((I_seq (j + 1)).card : ℝ)) *
              ∑ s ∈ I_seq (j + 1), posPred J (D_layer s) i ^ 2 := by ring
        rw [h1]
        have hge1 : 1 ≤ 16 * ((I_far (j + 1)).card : ℝ) / ((I_seq (j + 1)).card : ℝ) :=
          (one_le_div hIj1_pos).mpr hfar_ratio
        exact hsub_s.trans (le_mul_of_one_le_left
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) hge1)
      have hsq_le : J.pair i (emb q) ^ 2 ≤ q_max ^ 2 := by
        rw [hq_sq]
        have hsum_pt : ((I_far (j + 1)).card : ℝ) * J.pair i (emb q) ^ 2 ≤
            (4 * C_loc ^ 2 * C_A * (2 : ℝ) ^ (4 * pPlus) * (2 : ℝ) ^ (pPlus * (j : ℝ)) *
              criticalA m) * ∑ s ∈ I_far (j + 1), posPred J (D_layer s) i ^ 2 := by
          calc ((I_far (j + 1)).card : ℝ) * J.pair i (emb q) ^ 2
              = ∑ _s ∈ I_far (j + 1), J.pair i (emb q) ^ 2 := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ s ∈ I_far (j + 1),
                  4 * C_loc ^ 2 * C_A * (2 : ℝ) ^ (4 * pPlus) * (2 : ℝ) ^ (pPlus * (j : ℝ)) *
                    criticalA m * posPred J (D_layer s) i ^ 2 := Finset.sum_le_sum hpt_s
            _ = _ := (Finset.mul_sum _ _ _).symm
        have h2 := hsum_pt.trans (mul_le_mul_of_nonneg_left hsum_far
          (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (hA_pos m).le))
        have h3 : ((I_far (j + 1)).card : ℝ) * J.pair i (emb q) ^ 2 ≤
            ((I_far (j + 1)).card : ℝ) *
              (C_buf * (2 : ℝ) ^ (pPlus * (j : ℝ)) * criticalA m * P (j + 1)) := by
          refine h2.trans (le_of_eq ?_); dsimp [C_buf]; ring
        exact le_of_mul_le_mul_left h3 hfar_pos
      exact Real.le_sqrt_of_sq_le (hq_sq ▸ hsq_le)
    -- Pick dyadic scale `k_j := Nat.log 2 ⌊r_tgt j⌋₊`
    let n_r : ℕ := ⌊r_tgt j⌋₊
    have hnr1 : 1 ≤ n_r := Nat.le_floor (by simpa using hr_ge1)
    let k_j : ℕ := Nat.log 2 n_r
    have huk_le_r : ((2 ^ k_j : ℕ) : ℝ) ≤ r_tgt j := by
      have h1 : 2 ^ k_j ≤ n_r := Nat.pow_log_le_self 2 (by omega)
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by linarith))
    have hr_lt_2uk : r_tgt j < 2 * ((2 ^ k_j : ℕ) : ℝ) := by
      have h1 : n_r < 2 ^ (k_j + 1) := Nat.lt_pow_succ_log_self (by omega) n_r
      have h2 : r_tgt j < (n_r : ℝ) + 1 := Nat.lt_floor_add_one (r_tgt j)
      have h3 : (n_r : ℝ) + 1 ≤ ((2 ^ (k_j + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      calc r_tgt j < (n_r : ℝ) + 1 := h2
        _ ≤ ((2 ^ (k_j + 1) : ℕ) : ℝ) := h3
        _ = 2 * ((2 ^ k_j : ℕ) : ℝ) := by push_cast; rw [pow_succ]; ring
    have hkj_ok : 2 ^ J_off * 2 ^ k_j ≤ m := by
      have hle_min : ((2 ^ k_j : ℕ) : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ (-(J_off + 1 : ℤ)) :=
        huk_le_r.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg m))
      have hmul : ((2 ^ (J_off + 1) : ℕ) : ℝ) * ((2 ^ k_j : ℕ) : ℝ) ≤ (m : ℝ) := by
        have hz : (2 : ℝ) ^ (-(J_off + 1 : ℤ)) = (((2 ^ (J_off + 1) : ℕ) : ℝ))⁻¹ := by
          rw [show (-(J_off + 1 : ℤ)) = -(((J_off + 1 : ℕ) : ℤ)) by push_cast; ring,
              zpow_neg, zpow_natCast]; push_cast; rfl
        rw [hz] at hle_min
        have hpos_p : (0 : ℝ) < ((2 ^ (J_off + 1) : ℕ) : ℝ) := by positivity
        have h1 := mul_le_mul_of_nonneg_left hle_min hpos_p.le
        have h2 : ((2 ^ (J_off + 1) : ℕ) : ℝ) * ((m : ℝ) * (((2 ^ (J_off + 1) : ℕ) : ℝ))⁻¹) = (m : ℝ) := by
          field_simp [hpos_p.ne']
        exact h1.trans_eq h2
      have hnat : 2 ^ (J_off + 1) * 2 ^ k_j ≤ m := by exact_mod_cast hmul
      exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ J_off))).trans hnat
    obtain ⟨G_pass, D_fail, hcov, hpass_bd, hfail_sum⟩ :=
      protected_layer_pass_fail hpM1 hc_A hc_F hC_F hjoff2 hA_pos hA_ratio
        F J ι β z m k_j v_def hm1 hHom hJF T hkj_ok cells
        (I_seq j) (hI_in j)
    -- Split `posPred J (D_layer t) i ^ 2 ≤ posPred J (G_pass t) i ^ 2 + posPred J (D_fail t) i ^ 2`
    have hsplit_p : ∀ t ∈ I_seq j, posPred J (D_layer t) i ^ 2 ≤
        posPred J (G_pass t) i ^ 2 + posPred J (D_fail t) i ^ 2 := by
      intro t ht
      have hsub : D_layer t ⊆ ({true, false} : Finset Bool).biUnion
          (fun b => if b then G_pass t else D_fail t) := by
        intro v hv
        rcases Finset.mem_union.mp ((hcov t ht).1 hv) with h1 | h2
        · exact Finset.mem_biUnion.mpr ⟨true, by simp, h1⟩
        · exact Finset.mem_biUnion.mpr ⟨false, by simp, h2⟩
      have hsubadd := posPred_sq_subadd J (D_layer t) i ({true, false} : Finset Bool)
        (fun b => if b then G_pass t else D_fail t) hsub
      rw [Finset.sum_pair (by decide)] at hsubadd
      simpa using hsubadd
    -- Bound the failing term by `(lam / 2) * P (j + 1)`
    have hfail_part : ((I_seq j).card : ℝ)⁻¹ * ∑ t ∈ I_seq j, posPred J (D_fail t) i ^ 2 ≤
        (lam / 2) * P (j + 1) := by
      have hpt_f : ∀ t ∈ I_seq j, posPred J (D_fail t) i ^ 2 ≤ q_max ^ 2 * recEnergy J (D_fail t) ^ 2 := by
        intro t ht
        have h1 := posPred_le_max_pair_mul_recEnergy J (D_fail t) i hq_nn
          (fun v hv => hbuf t ht v ((hcov t ht).2.2 hv))
        have h2 := pow_le_pow_left₀ (posPred_nonneg _ _ _) h1 2
        rwa [mul_pow] at h2
      have hIj_inv : ((I_seq j).card : ℝ)⁻¹ * (m : ℝ) ≤ (2 : ℝ) ^ (j + 2) := by
        have hpos : (0 : ℝ) < ((I_seq j).card : ℝ) := lt_of_lt_of_le (by positivity) hIj_card
        rw [inv_mul_le_iff₀ hpos]
        have h1 := mul_le_mul_of_nonneg_left hIj_card (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (j + 2))
        have hne : (2 : ℝ) ^ (j + 2) ≠ 0 := by positivity
        rw [mul_div_cancel₀ _ hne] at h1
        linarith
      have huk_fail : (((2 ^ k_j : ℕ) : ℝ) / (m : ℝ)) ^ ζ ≤
          lam / (2 * C_F1 * K * (2 : ℝ) ^ ((1 + pPlus) * (j : ℝ))) := by
        have h1 : ((2 ^ k_j : ℕ) : ℝ) / (m : ℝ) ≤
            (lam / (2 * C_F1 * K * (2 : ℝ) ^ ((1 + pPlus) * (j : ℝ)))) ^ (1 / ζ) := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr hm1)]
          have := huk_le_r.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg m))
          linarith
        have h2 := Real.rpow_le_rpow (by positivity) h1 hζ_pos.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hζ_pos.ne', Real.rpow_one] at h2
        exact h2
      have h2pow : (2 : ℝ) ^ (j + 2) * (2 : ℝ) ^ (pPlus * (j : ℝ)) =
          4 * (2 : ℝ) ^ ((1 + pPlus) * (j : ℝ)) := by
        calc (2 : ℝ) ^ (j + 2) * (2 : ℝ) ^ (pPlus * (j : ℝ))
            = (2 : ℝ) ^ j * (2 : ℝ) ^ 2 * (2 : ℝ) ^ (pPlus * (j : ℝ)) := by rw [pow_add]
          _ = 4 * ((2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (pPlus * (j : ℝ))) := by
              rw [show (2 : ℝ) ^ 2 = 4 by norm_num, Real.rpow_natCast]; ring
          _ = 4 * (2 : ℝ) ^ ((1 + pPlus) * (j : ℝ)) := by
              rw [← Real.rpow_add zero_lt_two]; congr 2; ring
      have hAm_ne : criticalA m ≠ 0 := (hA_pos m).ne'
      have hden_ne : 2 * C_F1 * K * (2 : ℝ) ^ ((1 + pPlus) * (j : ℝ)) ≠ 0 := by positivity
      calc ((I_seq j).card : ℝ)⁻¹ * ∑ t ∈ I_seq j, posPred J (D_fail t) i ^ 2
          ≤ ((I_seq j).card : ℝ)⁻¹ * ∑ t ∈ I_seq j, (q_max ^ 2 * recEnergy J (D_fail t) ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt_f) (by positivity)
        _ = q_max ^ 2 * (((I_seq j).card : ℝ)⁻¹ * ∑ t ∈ I_seq j, recEnergy J (D_fail t) ^ 2) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ q_max ^ 2 * (((I_seq j).card : ℝ)⁻¹ *
              (C_fail * (m : ℝ) * (K / criticalA m) * (((2 ^ k_j : ℕ) : ℝ) / (m : ℝ)) ^ ζ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfail_sum (by positivity)) (sq_nonneg _)
        _ = C_buf * C_fail * (((I_seq j).card : ℝ)⁻¹ * (m : ℝ)) * (2 : ℝ) ^ (pPlus * (j : ℝ)) *
              K * (((2 ^ k_j : ℕ) : ℝ) / (m : ℝ)) ^ ζ * P (j + 1) := by
            rw [hq_sq]; field_simp [hAm_ne]
        _ ≤ C_buf * C_fail * (2 : ℝ) ^ (j + 2) * (2 : ℝ) ^ (pPlus * (j : ℝ)) *
              K * (((2 ^ k_j : ℕ) : ℝ) / (m : ℝ)) ^ ζ * P (j + 1) := by
            have h1 := mul_le_mul_of_nonneg_left hIj_inv (mul_nonneg hCbuf_pos.le hCfail_pos.le)
            have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (2 : ℝ) ^ (pPlus * (j : ℝ)) *
              K * (((2 ^ k_j : ℕ) : ℝ) / (m : ℝ)) ^ ζ * P (j + 1))
            linarith
        _ = (C_F1 * K * (2 : ℝ) ^ ((1 + pPlus) * (j : ℝ))) *
              (((2 ^ k_j : ℕ) : ℝ) / (m : ℝ)) ^ ζ * P (j + 1) := by
            have hrew : C_buf * C_fail * (2 : ℝ) ^ (j + 2) * (2 : ℝ) ^ (pPlus * (j : ℝ)) =
                C_F1 * (2 : ℝ) ^ ((1 + pPlus) * (j : ℝ)) := by
              calc C_buf * C_fail * (2 : ℝ) ^ (j + 2) * (2 : ℝ) ^ (pPlus * (j : ℝ))
                  = (C_buf * C_fail) * ((2 : ℝ) ^ (j + 2) * (2 : ℝ) ^ (pPlus * (j : ℝ))) := by ring
                _ = (C_buf * C_fail) * (4 * (2 : ℝ) ^ ((1 + pPlus) * (j : ℝ))) := by rw [h2pow]
                _ = C_F1 * (2 : ℝ) ^ ((1 + pPlus) * (j : ℝ)) := by dsimp [C_F1]; ring
            rw [hrew]; ring
        _ ≤ (C_F1 * K * (2 : ℝ) ^ ((1 + pPlus) * (j : ℝ))) *
              (lam / (2 * C_F1 * K * (2 : ℝ) ^ ((1 + pPlus) * (j : ℝ)))) * P (j + 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left huk_fail (by positivity)) (hP_nn _)
        _ = (lam / 2) * P (j + 1) := by field_simp [hden_ne]
    -- Passing term via `posPred_sq_of_passing_group` + AM-GM
    have hVm_nn : ∀ w, 0 ≤ Vm w := fun w =>
      Finset.sum_nonneg fun y _ => by unfold uniformWeight; split_ifs <;> positivity
    have hpass_part : ((I_seq j).card : ℝ)⁻¹ * ∑ t ∈ I_seq j, posPred J (G_pass t) i ^ 2 ≤
        (lam / 2) * P (j + 1) +
        (C_step * K ^ P_pred * h_i ^ 2 / criticalA m) * ((2 : ℝ) ^ E_0) ^ j := by
      have hpt_p : ∀ t ∈ I_seq j, posPred J (G_pass t) i ^ 2 ≤
          C_pass_p * ((m : ℝ) / ((2 ^ k_j : ℕ) : ℝ)) ^ (6 - 2 * pMinus) *
            (q_max * h_i / criticalA m) := by
        intro t ht
        have hc_lo_pos : 0 < c_pass * (((2 ^ k_j : ℕ) : ℝ) / (m : ℝ)) ^ (3 - pMinus) * criticalA m := by
          have := hA_pos m; positivity
        have hpp := posPred_sq_of_passing_group hVisit J (G_pass t) i Vm hVm_nn hc_lo_pos
          (mul_nonneg hC_row.le (hA_pos m).le) hq_nn
          (fun v hv => (hpass_bd t ht v hv).1) (fun v hv => (hpass_bd t ht v hv).2)
          (fun v hv => hbuf t ht v ((hcov t ht).2.1 hv))
        refine hpp.trans (le_of_eq ?_)
        have hum_pos : 0 < ((2 ^ k_j : ℕ) : ℝ) / (m : ℝ) := by positivity
        have hinv_pow : (((((2 ^ k_j : ℕ) : ℝ) / (m : ℝ)) ^ (3 - pMinus)) ^ 2)⁻¹ =
            ((m : ℝ) / ((2 ^ k_j : ℕ) : ℝ)) ^ (6 - 2 * pMinus) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hum_pos.le,
              ← Real.inv_rpow hum_pos.le, inv_div]
          congr 1; push_cast; ring
        have hAm_ne : criticalA m ≠ 0 := (hA_pos m).ne'
        have hne : ((((2 ^ k_j : ℕ) : ℝ) / (m : ℝ)) ^ (3 - pMinus)) ^ 2 ≠ 0 := by positivity
        dsimp [C_pass_p, h_i]
        rw [← hinv_pow]
        field_simp [hcpass_pos.ne', hAm_ne, hne]
      have hIj_pos : (0 : ℝ) < ((I_seq j).card : ℝ) := lt_of_lt_of_le (by positivity) hIj_card
      have havg_p : ((I_seq j).card : ℝ)⁻¹ * ∑ t ∈ I_seq j, posPred J (G_pass t) i ^ 2 ≤
          C_pass_p * ((m : ℝ) / ((2 ^ k_j : ℕ) : ℝ)) ^ (6 - 2 * pMinus) *
            (q_max * h_i / criticalA m) := by
        calc ((I_seq j).card : ℝ)⁻¹ * ∑ t ∈ I_seq j, posPred J (G_pass t) i ^ 2
            ≤ ((I_seq j).card : ℝ)⁻¹ * ∑ _t ∈ I_seq j,
                (C_pass_p * ((m : ℝ) / ((2 ^ k_j : ℕ) : ℝ)) ^ (6 - 2 * pMinus) *
                  (q_max * h_i / criticalA m)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt_p) (by positivity)
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hIj_pos.ne']
      -- Apply `a * b ≤ (lam / 2) * a^2 + (1 / (2 * lam)) * b^2` with `a = √(P (j + 1))`
      let a_gm : ℝ := √(P (j + 1))
      let b_gm : ℝ := C_pass_p * ((m : ℝ) / ((2 ^ k_j : ℕ) : ℝ)) ^ (6 - 2 * pMinus) *
          √(C_buf * (2 : ℝ) ^ (pPlus * (j : ℝ))) * (h_i / √(criticalA m))
      have hab_eq : C_pass_p * ((m : ℝ) / ((2 ^ k_j : ℕ) : ℝ)) ^ (6 - 2 * pMinus) *
          (q_max * h_i / criticalA m) = a_gm * b_gm := by
        dsimp [a_gm, b_gm, q_max]
        have hAm_nn : 0 ≤ criticalA m := (hA_pos m).le
        rw [Real.sqrt_mul (mul_nonneg (mul_nonneg hCbuf_pos.le (by positivity)) hAm_nn),
            Real.sqrt_mul (mul_nonneg hCbuf_pos.le (by positivity))]
        have hsA : 0 < √(criticalA m) := Real.sqrt_pos.mpr (hA_pos m)
        have hsqA : √(criticalA m) * √(criticalA m) = criticalA m := Real.mul_self_sqrt hAm_nn
        calc C_pass_p * ((m : ℝ) / ((2 ^ k_j : ℕ) : ℝ)) ^ (6 - 2 * pMinus) *
              (√(C_buf * (2 : ℝ) ^ (pPlus * (j : ℝ))) * √(criticalA m) * √(P (j + 1)) * h_i / criticalA m)
            = √(P (j + 1)) * (C_pass_p * ((m : ℝ) / ((2 ^ k_j : ℕ) : ℝ)) ^ (6 - 2 * pMinus) *
                √(C_buf * (2 : ℝ) ^ (pPlus * (j : ℝ))) * (h_i * (√(criticalA m) / criticalA m))) := by ring
          _ = √(P (j + 1)) * (C_pass_p * ((m : ℝ) / ((2 ^ k_j : ℕ) : ℝ)) ^ (6 - 2 * pMinus) *
                √(C_buf * (2 : ℝ) ^ (pPlus * (j : ℝ))) * (h_i / √(criticalA m))) := by
              congr 1; congr 1
              have hdiv_eq : √(criticalA m) / criticalA m = (√(criticalA m))⁻¹ := by
                calc √(criticalA m) / criticalA m
                    = √(criticalA m) / (√(criticalA m) * √(criticalA m)) := by rw [hsqA]
                  _ = (√(criticalA m))⁻¹ := by field_simp [hsA.ne']
              rw [hdiv_eq, div_eq_mul_inv]
      have hamgm : a_gm * b_gm ≤ (lam / 2) * a_gm ^ 2 + (1 / (2 * lam)) * b_gm ^ 2 := by
        have hsq0 : 0 ≤ (√(lam / 2) * a_gm - √(1 / (2 * lam)) * b_gm) ^ 2 := sq_nonneg _
        have hmul : √(lam / 2) * √(1 / (2 * lam)) = 1 / 2 := by
          rw [← Real.sqrt_mul (by positivity)]
          have : (lam / 2) * (1 / (2 * lam)) = (1 / 2) ^ 2 := by field_simp [hlam_pos.ne']
          rw [this, Real.sqrt_sq (by norm_num)]
        have h1 : (√(lam / 2) * a_gm) ^ 2 = (lam / 2) * a_gm ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
        have h2 : (√(1 / (2 * lam)) * b_gm) ^ 2 = (1 / (2 * lam)) * b_gm ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hexp : (√(lam / 2) * a_gm - √(1 / (2 * lam)) * b_gm) ^ 2 =
            (lam / 2) * a_gm ^ 2 + (1 / (2 * lam)) * b_gm ^ 2 - a_gm * b_gm := by
          calc _ = (√(lam / 2) * a_gm) ^ 2 + (√(1 / (2 * lam)) * b_gm) ^ 2 -
                  2 * (√(lam / 2) * √(1 / (2 * lam))) * (a_gm * b_gm) := by ring
            _ = _ := by rw [h1, h2, hmul]; ring
        linarith
      -- Bound `m / 2^{k_j} ≤ C_u_base * K^{1/ζ} * 2^{((1 + pPlus)/ζ) * j}`
      have hmu_le : (m : ℝ) / ((2 ^ k_j : ℕ) : ℝ) ≤
          C_u_base * K ^ (1 / ζ) * (2 : ℝ) ^ (((1 + pPlus) / ζ) * (j : ℝ)) := by
        have h2mr : (m : ℝ) / ((2 ^ k_j : ℕ) : ℝ) ≤ 2 * ((m : ℝ) / r_tgt j) := by
          have hr_pos : 0 < r_tgt j := by linarith
          rw [div_le_iff₀ (by positivity)]
          calc (m : ℝ) = (m : ℝ) / r_tgt j * r_tgt j := by field_simp [hr_pos.ne']
            _ ≤ (m : ℝ) / r_tgt j * (2 * ((2 ^ k_j : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hr_lt_2uk.le (by positivity)
            _ = 2 * ((m : ℝ) / r_tgt j) * ((2 ^ k_j : ℕ) : ℝ) := by ring
        have hmr_le : 2 * ((m : ℝ) / r_tgt j) ≤
            C_u_base * K ^ (1 / ζ) * (2 : ℝ) ^ (((1 + pPlus) / ζ) * (j : ℝ)) := by
          dsimp [r_tgt]
          have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm1).ne'
          rw [div_mul_eq_div_div, div_self hm_ne]
          rcases min_cases ((2 : ℝ) ^ (-(J_off + 1 : ℤ)))
            ((lam / (2 * C_F1 * K * (2 : ℝ) ^ ((1 + pPlus) * (j : ℝ)))) ^ (1 / ζ)) with
            ⟨heq, _⟩ | ⟨heq, _⟩
          · rw [heq]
            have hz : 2 * (1 / (2 : ℝ) ^ (-(J_off + 1 : ℤ))) = (2 : ℝ) ^ (J_off + 2) := by
              rw [show (-(J_off + 1 : ℤ)) = -(((J_off + 1 : ℕ) : ℤ)) by push_cast; ring,
                  zpow_neg, zpow_natCast, div_inv_eq_mul, one_mul, pow_succ]; ring
            rw [hz]
            have hK1 : 1 ≤ K ^ (1 / ζ) := Real.one_le_rpow hK_ge1 (by positivity)
            have h1p_nn : 0 ≤ ((1 + pPlus) / ζ) * (j : ℝ) := by
              have : 0 ≤ 1 + pPlus := by linarith
              positivity
            have h2j1 : 1 ≤ (2 : ℝ) ^ (((1 + pPlus) / ζ) * (j : ℝ)) :=
              Real.one_le_rpow one_le_two h1p_nn
            have hle_cu : (2 : ℝ) ^ (J_off + 2) ≤ C_u_base := le_max_left _ _
            calc (2 : ℝ) ^ (J_off + 2)
                ≤ C_u_base * 1 * 1 := by linarith
              _ ≤ C_u_base * K ^ (1 / ζ) * (2 : ℝ) ^ (((1 + pPlus) / ζ) * (j : ℝ)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hK1 hCubase_pos.le) h2j1 zero_le_one
                    (mul_nonneg hCubase_pos.le (Real.rpow_nonneg hK_pos.le _))
          · rw [heq]
            have hinv : 1 / ((lam / (2 * C_F1 * K * (2 : ℝ) ^ ((1 + pPlus) * (j : ℝ)))) ^ (1 / ζ)) =
                (2 * C_F1 / lam) ^ (1 / ζ) * K ^ (1 / ζ) * (2 : ℝ) ^ (((1 + pPlus) / ζ) * (j : ℝ)) := by
              rw [one_div, ← Real.inv_rpow (by positivity), inv_div,
                  show 2 * C_F1 * K * (2 : ℝ) ^ ((1 + pPlus) * (j : ℝ)) / lam =
                    (2 * C_F1 / lam) * K * (2 : ℝ) ^ ((1 + pPlus) * (j : ℝ)) by ring,
                  Real.mul_rpow (by positivity) (by positivity),
                  Real.mul_rpow (by positivity) (by positivity),
                  ← Real.rpow_mul zero_le_two]
              congr 2; ring
            rw [hinv, ← mul_assoc, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)
        exact h2mr.trans hmr_le
      -- Square `b_gm` and simplify exponents
      have hb_sq : (1 / (2 * lam)) * b_gm ^ 2 ≤
          (C_step * K ^ P_pred * h_i ^ 2 / criticalA m) * ((2 : ℝ) ^ E_0) ^ j := by
        have hmu_pow : (((m : ℝ) / ((2 ^ k_j : ℕ) : ℝ)) ^ (6 - 2 * pMinus)) ^ 2 ≤
            C_u_base ^ (12 - 4 * pMinus) * K ^ ((12 - 4 * pMinus) / ζ) *
              (2 : ℝ) ^ (((1 + pPlus) * (12 - 4 * pMinus) / ζ) * (j : ℝ)) := by
          have h1 : (((m : ℝ) / ((2 ^ k_j : ℕ) : ℝ)) ^ (6 - 2 * pMinus)) ^ 2 =
              ((m : ℝ) / ((2 ^ k_j : ℕ) : ℝ)) ^ (12 - 4 * pMinus) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
          rw [h1]
          calc ((m : ℝ) / ((2 ^ k_j : ℕ) : ℝ)) ^ (12 - 4 * pMinus)
              ≤ (C_u_base * K ^ (1 / ζ) * (2 : ℝ) ^ (((1 + pPlus) / ζ) * (j : ℝ))) ^ (12 - 4 * pMinus) :=
                Real.rpow_le_rpow (by positivity) hmu_le h12_pos.le
            _ = C_u_base ^ (12 - 4 * pMinus) * (K ^ (1 / ζ)) ^ (12 - 4 * pMinus) *
                  ((2 : ℝ) ^ (((1 + pPlus) / ζ) * (j : ℝ))) ^ (12 - 4 * pMinus) := by
                rw [Real.mul_rpow (by positivity) (by positivity),
                    Real.mul_rpow (by positivity) (by positivity)]
            _ = _ := by
                rw [← Real.rpow_mul hK_pos.le, ← Real.rpow_mul zero_le_two,
                    show 1 / ζ * (12 - 4 * pMinus) = (12 - 4 * pMinus) / ζ by ring,
                    show (1 + pPlus) / ζ * (j : ℝ) * (12 - 4 * pMinus) =
                      (1 + pPlus) * (12 - 4 * pMinus) / ζ * (j : ℝ) by ring]
        have hK_pow : K ^ ((12 - 4 * pMinus) / ζ) ≤ K ^ P_pred :=
          Real.rpow_le_rpow_of_exponent_le hK_ge1 ((le_max_left _ _).trans (le_max_right _ _))
        have h2_E0 : (2 : ℝ) ^ (pPlus * (j : ℝ)) *
            (2 : ℝ) ^ (((1 + pPlus) * (12 - 4 * pMinus) / ζ) * (j : ℝ)) =
            ((2 : ℝ) ^ E_0) ^ j := by
          rw [← Real.rpow_add zero_lt_two, ← Real.rpow_natCast _ j, ← Real.rpow_mul zero_le_two]
          congr 1; dsimp [E_0]; ring
        have hbsq_eq : (1 / (2 * lam)) * b_gm ^ 2 =
            (C_pass_p ^ 2 * C_buf / (2 * lam)) *
              (((m : ℝ) / ((2 ^ k_j : ℕ) : ℝ)) ^ (6 - 2 * pMinus)) ^ 2 *
              (2 : ℝ) ^ (pPlus * (j : ℝ)) * (h_i ^ 2 / criticalA m) := by
          dsimp [b_gm]
          have hdiv_sq : (h_i / √(criticalA m)) ^ 2 = h_i ^ 2 / criticalA m := by
            rw [div_pow, Real.sq_sqrt (hA_pos m).le]
          rw [mul_pow, mul_pow, mul_pow, hdiv_sq,
              Real.sq_sqrt (by positivity : 0 ≤ C_buf * (2 : ℝ) ^ (pPlus * (j : ℝ)))]
          ring
        rw [hbsq_eq]
        have hAm_nn : 0 ≤ criticalA m := (hA_pos m).le
        calc (C_pass_p ^ 2 * C_buf / (2 * lam)) *
                (((m : ℝ) / ((2 ^ k_j : ℕ) : ℝ)) ^ (6 - 2 * pMinus)) ^ 2 *
                (2 : ℝ) ^ (pPlus * (j : ℝ)) * (h_i ^ 2 / criticalA m)
            ≤ (C_pass_p ^ 2 * C_buf / (2 * lam)) *
                (C_u_base ^ (12 - 4 * pMinus) * K ^ P_pred *
                  (2 : ℝ) ^ (((1 + pPlus) * (12 - 4 * pMinus) / ζ) * (j : ℝ))) *
                (2 : ℝ) ^ (pPlus * (j : ℝ)) * (h_i ^ 2 / criticalA m) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (hmu_pow.trans (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hK_pow (by positivity)) (by positivity)))
                  (by positivity)) (by positivity)) (by positivity)
          _ = (C_step * K ^ P_pred * h_i ^ 2 / criticalA m) *
                ((2 : ℝ) ^ (pPlus * (j : ℝ)) *
                  (2 : ℝ) ^ (((1 + pPlus) * (12 - 4 * pMinus) / ζ) * (j : ℝ))) := by
              dsimp [C_step]; ring
          _ = (C_step * K ^ P_pred * h_i ^ 2 / criticalA m) * ((2 : ℝ) ^ E_0) ^ j := by rw [h2_E0]
      have ha_sq : a_gm ^ 2 = P (j + 1) := Real.sq_sqrt (hP_nn (j + 1))
      calc ((I_seq j).card : ℝ)⁻¹ * ∑ t ∈ I_seq j, posPred J (G_pass t) i ^ 2
          ≤ a_gm * b_gm := hab_eq ▸ havg_p
        _ ≤ (lam / 2) * P (j + 1) + (1 / (2 * lam)) * b_gm ^ 2 := ha_sq ▸ hamgm
        _ ≤ (lam / 2) * P (j + 1) +
              (C_step * K ^ P_pred * h_i ^ 2 / criticalA m) * ((2 : ℝ) ^ E_0) ^ j :=
            add_le_add le_rfl hb_sq
    -- Combine failing + passing parts
    rw [hPj_eq]
    calc ((I_seq j).card : ℝ)⁻¹ * ∑ t ∈ I_seq j, posPred J (D_layer t) i ^ 2
        ≤ ((I_seq j).card : ℝ)⁻¹ * ∑ t ∈ I_seq j, (posPred J (G_pass t) i ^ 2 + posPred J (D_fail t) i ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsplit_p) (by positivity)
      _ = ((I_seq j).card : ℝ)⁻¹ * ∑ t ∈ I_seq j, posPred J (G_pass t) i ^ 2 +
          ((I_seq j).card : ℝ)⁻¹ * ∑ t ∈ I_seq j, posPred J (D_fail t) i ^ 2 := by
          rw [Finset.sum_add_distrib, mul_add]
      _ ≤ ((lam / 2) * P (j + 1) +
            (C_step * K ^ P_pred * h_i ^ 2 / criticalA m) * ((2 : ℝ) ^ E_0) ^ j) +
          (lam / 2) * P (j + 1) := add_le_add hpass_part hfail_part
      _ = lam * P (j + 1) +
            (C_step * K ^ P_pred * h_i ^ 2 / criticalA m) * ((2 : ℝ) ^ E_0) ^ j := by ring
  -- 2. At the stopping index, prove `lam ^ J_stop * P J_stop ≤ C_stop * K^{P_pred} * h_i^2 / A_m`
  have hbase : lam ^ J_stop * P J_stop ≤ C_stop * K ^ P_pred * h_i ^ 2 / criticalA m := by
    -- Trivial bound `P J_stop ≤ (13 * m)^9 * h_i^2`
    have hP_triv : P J_stop ≤ (13 : ℝ) ^ 9 * (m : ℝ) ^ 9 * h_i ^ 2 := by
      dsimp [P]; split_ifs with hne
      · have hband_card_le : (bandSet z m).card ≤ (13 * m) ^ 3 := by
          have h1 : (bandSet z m).card ≤ (closedCube z (6 * m)).card :=
            Finset.card_le_card Finset.sdiff_subset
          rw [card_closedCube_eq] at h1
          exact h1.trans (Nat.pow_le_pow_left (by omega) 3)
        have hpt_t : ∀ t ∈ I_seq J_stop, posPred J (D_layer t) i ^ 2 ≤
            (13 : ℝ) ^ 9 * (m : ℝ) ^ 9 * h_i ^ 2 := by
          intro t ht
          have hpair_hi : ∀ v ∈ D_layer t, J.pair i v ≤ ((13 * m : ℕ) : ℝ) ^ 3 * h_i := by
            intro v hv
            obtain ⟨q, hq_l, rfl⟩ := Finset.mem_image.mp hv
            have hqt : supDist q z = t := (Finset.mem_filter.mp hq_l).2.1
            have ht_bd := hI_in J_stop t ht
            have hq_band : q ∈ bandSet z m := by
              unfold bandSet; rw [Finset.mem_sdiff, mem_closedCube_iff_supDist]
              refine ⟨by omega, fun hopen => ?_⟩
              unfold openCube at hopen; rw [Fintype.mem_piFinset] at hopen
              have hlt : supDist q z < 2 * m := by
                unfold supDist supNorm
                have hbot : (⊥ : ℕ) < 2 * m := by change (0 : ℕ) < 2 * m; omega
                rw [Finset.sup_lt_iff hbot]
                intro idx _; have := Finset.mem_Ioo.mp (hopen idx)
                have hsub : (q - z) idx = q idx - z idx := rfl
                rw [hsub]; omega
              omega
            have hVm_ge : (((13 * m : ℕ) : ℝ) ^ 3)⁻¹ ≤ Vm (emb q) := by
              dsimp [Vm]; unfold embeddedUniform embeddedWeight
              have hsing := Finset.single_le_sum
                (f := fun y => if ι y = some (emb q) then uniformWeight (bandSet z m) y else 0)
                (fun y _ => by unfold uniformWeight; split_ifs <;> positivity) hq_band
              rw [hemb_eq q (h6_sub15 (Finset.mem_filter.mp hq_l).1), ite_eq_left rfl] at hsing
              unfold uniformWeight at hsing; rw [ite_eq_left hq_band] at hsing
              have hpos_b : (0 : ℝ) < ((bandSet z m).card : ℝ) :=
                Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨q, hq_band⟩)
              exact (inv_anti₀ hpos_b (by exact_mod_cast hband_card_le)).trans hsing
            have hhi_ge : Vm (emb q) * J.pair i (emb q) ≤ h_i := by
              dsimp [h_i, FiniteGraph.pairMeasure]
              rw [Finset.sum_eq_single i (fun a _ ha => by simp [ha])
                (fun h => absurd (Finset.mem_univ i) h)]
              simp only [↓reduceIte, one_mul]
              exact Finset.single_le_sum (f := fun b => Vm b * J.pair i b)
                (fun b _ => mul_nonneg (Finset.sum_nonneg fun _ _ => by unfold uniformWeight; split_ifs <;> positivity)
                  (fg_pair_nonneg J i b)) (Finset.mem_univ (emb q))
            have hmul := (mul_le_mul_of_nonneg_right hVm_ge (fg_pair_nonneg J i (emb q))).trans hhi_ge
            have hpos3 : (0 : ℝ) < ((13 * m : ℕ) : ℝ) ^ 3 := by positivity
            have h2 := mul_le_mul_of_nonneg_left hmul hpos3.le
            rw [← mul_assoc, mul_inv_cancel₀ hpos3.ne', one_mul] at h2
            exact h2
          have hbi : D_layer t ⊆ (D_layer t).biUnion (fun v => ({v} : Finset V)) := fun v hv =>
            Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_singleton_self v⟩
          have hsubadd := posPred_sq_subadd J (D_layer t) i (D_layer t) (fun v => {v}) hbi
          have hD_card : (D_layer t).card ≤ (13 * m) ^ 3 := by
            calc (D_layer t).card ≤ (S_layer t).card := Finset.card_image_le
              _ ≤ (closedCube z (6 * m)).card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = (2 * (6 * m) + 1) ^ 3 := card_closedCube_eq z (6 * m)
              _ ≤ (13 * m) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          calc posPred J (D_layer t) i ^ 2
              ≤ ∑ v ∈ D_layer t, posPred J {v} i ^ 2 := hsubadd
            _ ≤ ∑ v ∈ D_layer t, (((13 * m : ℕ) : ℝ) ^ 3 * h_i) ^ 2 :=
                Finset.sum_le_sum fun v hv =>
                  pow_le_pow_left₀ (posPred_nonneg _ _ _)
                    ((posPred_singleton_le J v i).trans (hpair_hi v hv)) 2
            _ = ((D_layer t).card : ℝ) * (((13 * m : ℕ) : ℝ) ^ 3 * h_i) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (((13 * m : ℕ) : ℝ) ^ 3) * (((13 * m : ℕ) : ℝ) ^ 3 * h_i) ^ 2 :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hD_card) (sq_nonneg _)
            _ = (13 : ℝ) ^ 9 * (m : ℝ) ^ 9 * h_i ^ 2 := by push_cast; ring
        have hpos : (0 : ℝ) < ((I_seq J_stop).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
        calc ((I_seq J_stop).card : ℝ)⁻¹ * ∑ t ∈ I_seq J_stop, posPred J (D_layer t) i ^ 2
            ≤ ((I_seq J_stop).card : ℝ)⁻¹ * ∑ _t ∈ I_seq J_stop, ((13 : ℝ) ^ 9 * (m : ℝ) ^ 9 * h_i ^ 2) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt_t) (by positivity)
          _ = (13 : ℝ) ^ 9 * (m : ℝ) ^ 9 * h_i ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hpos.ne']
      · positivity
    -- Bound `lam ^ J_stop * (m : ℝ) ^ 9` from `¬ active J_stop`
    have hlam_m9 : lam ^ J_stop * (m : ℝ) ^ 9 ≤
        max ((32 : ℝ) ^ 9) (max (((2 : ℝ) ^ (J_off + 1)) ^ 9) ((2 * C_F1 / lam) ^ (9 / ζ))) *
          K ^ P_pred := by
      have hlam_le1 : lam ^ J_stop ≤ 1 := by
        have h1 : lam ≤ 1 := by
          dsimp [lam]
          exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two
            (neg_nonpos.mpr (le_trans (by norm_num) (le_trans (le_max_left 9 _) (le_max_right _ _))))
        exact pow_le_one₀ hlam_pos.le h1
      have hK_pow_ge1 : 1 ≤ K ^ P_pred := Real.one_le_rpow hK_ge1 (le_trans zero_le_one (le_max_left _ _))
      dsimp [active] at hJ_not_act
      rw [not_and_or] at hJ_not_act
      rcases hJ_not_act with hm_lt | hr_lt
      · push Not at hm_lt
        have hm_le : (m : ℝ) ≤ 32 * (2 : ℝ) ^ J_stop := by
          have : m ≤ 32 * 2 ^ J_stop := by rw [pow_succ] at hm_lt; omega
          exact_mod_cast this
        have hlam29 : lam * (2 : ℝ) ^ 9 ≤ 1 := by
          dsimp [lam]
          have h9eq : (2 : ℝ) ^ (9 : ℕ) = (2 : ℝ) ^ (9 : ℝ) := by norm_cast
          rw [h9eq, ← Real.rpow_add zero_lt_two]
          exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two
            (by
              have hle : (9 : ℝ) ≤ lam_exp := (le_max_left (9 : ℝ) _).trans (le_max_right (E_0 + 1) _)
              linarith)
        have hpow_le1 : (lam * (2 : ℝ) ^ 9) ^ J_stop ≤ 1 := pow_le_one₀ (by positivity) hlam29
        calc lam ^ J_stop * (m : ℝ) ^ 9
            ≤ lam ^ J_stop * (32 * (2 : ℝ) ^ J_stop) ^ 9 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 9) (by positivity)
          _ = (32 : ℝ) ^ 9 * (lam * (2 : ℝ) ^ 9) ^ J_stop := by rw [mul_pow, mul_pow, ← pow_mul, mul_comm J_stop 9, pow_mul]; ring
          _ ≤ (32 : ℝ) ^ 9 * 1 := mul_le_mul_of_nonneg_left hpow_le1 (by positivity)
          _ ≤ max ((32 : ℝ) ^ 9) _ * K ^ P_pred :=
              mul_le_mul (le_max_left _ _) hK_pow_ge1 zero_le_one (by positivity)
      · push Not at hr_lt
        dsimp [r_tgt] at hr_lt
        rcases min_cases ((2 : ℝ) ^ (-(J_off + 1 : ℤ)))
          ((lam / (2 * C_F1 * K * (2 : ℝ) ^ ((1 + pPlus) * (J_stop : ℝ)))) ^ (1 / ζ)) with
          ⟨heq, _⟩ | ⟨heq, _⟩
        · rw [heq] at hr_lt
          have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ (J_off + 1) := by
            rw [show (-(J_off + 1 : ℤ)) = -(((J_off + 1 : ℕ) : ℤ)) by push_cast; ring,
                zpow_neg, zpow_natCast] at hr_lt
            have h1 := mul_le_mul_of_nonneg_right hr_lt.le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (J_off + 1))
            have hne : (2 : ℝ) ^ (J_off + 1) ≠ 0 := by positivity
            simpa [mul_assoc, inv_mul_cancel₀ hne] using h1
          calc lam ^ J_stop * (m : ℝ) ^ 9
              ≤ 1 * ((2 : ℝ) ^ (J_off + 1)) ^ 9 :=
                mul_le_mul hlam_le1 (pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 9) (by positivity) zero_le_one
            _ ≤ max ((32 : ℝ) ^ 9) _ * K ^ P_pred := by
                rw [one_mul]
                exact (le_mul_of_one_le_right (by positivity) hK_pow_ge1).trans
                  (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
        · rw [heq] at hr_lt
          have hm_le : (m : ℝ) ≤
              (2 * C_F1 / lam) ^ (1 / ζ) * K ^ (1 / ζ) * (2 : ℝ) ^ (((1 + pPlus) / ζ) * (J_stop : ℝ)) := by
            have hpos_r : 0 < (lam / (2 * C_F1 * K * (2 : ℝ) ^ ((1 + pPlus) * (J_stop : ℝ)))) ^ (1 / ζ) := by
              positivity
            have h1 := (lt_div_iff₀ hpos_r).mpr hr_lt
            refine h1.le.trans (le_of_eq ?_)
            rw [one_div, ← Real.inv_rpow (by positivity), inv_div,
                show 2 * C_F1 * K * (2 : ℝ) ^ ((1 + pPlus) * (J_stop : ℝ)) / lam =
                  (2 * C_F1 / lam) * K * (2 : ℝ) ^ ((1 + pPlus) * (J_stop : ℝ)) by ring,
                Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_mul zero_le_two,
                show (1 + pPlus) * (J_stop : ℝ) * (1 / ζ) = (1 + pPlus) / ζ * (J_stop : ℝ) by ring]
          have hm9_le : (m : ℝ) ^ 9 ≤
              (2 * C_F1 / lam) ^ (9 / ζ) * K ^ (9 / ζ) *
                ((2 : ℝ) ^ (9 * (1 + pPlus) / ζ)) ^ J_stop := by
            have h1 := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 9
            refine h1.trans (le_of_eq ?_)
            have hp1 : ((2 * C_F1 / lam) ^ (1 / ζ)) ^ (9 : ℕ) = (2 * C_F1 / lam) ^ (9 / ζ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
                  show 1 / ζ * ((9 : ℕ) : ℝ) = 9 / ζ by push_cast; ring]
            have hp2 : (K ^ (1 / ζ)) ^ (9 : ℕ) = K ^ (9 / ζ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le,
                  show 1 / ζ * ((9 : ℕ) : ℝ) = 9 / ζ by push_cast; ring]
            have hp3 : ((2 : ℝ) ^ (((1 + pPlus) / ζ) * (J_stop : ℝ))) ^ (9 : ℕ) =
                ((2 : ℝ) ^ (9 * (1 + pPlus) / ζ)) ^ J_stop := by
              rw [← Real.rpow_natCast _ 9, ← Real.rpow_mul zero_le_two,
                  ← Real.rpow_natCast _ J_stop, ← Real.rpow_mul zero_le_two]
              congr 1; push_cast; ring
            rw [mul_pow, mul_pow, hp1, hp2, hp3]
          have hlam2 : lam * (2 : ℝ) ^ (9 * (1 + pPlus) / ζ) ≤ 1 := by
            dsimp [lam]; rw [← Real.rpow_add zero_lt_two]
            exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two
              (by
                have hle : 9 * (1 + pPlus) / ζ ≤ lam_exp :=
                  (le_max_right (9 : ℝ) _).trans (le_max_right (E_0 + 1) _)
                linarith)
          have hK_pow : K ^ (9 / ζ) ≤ K ^ P_pred :=
            Real.rpow_le_rpow_of_exponent_le hK_ge1 ((le_max_right _ _).trans (le_max_right _ _))
          calc lam ^ J_stop * (m : ℝ) ^ 9
              ≤ lam ^ J_stop * ((2 * C_F1 / lam) ^ (9 / ζ) * K ^ (9 / ζ) *
                  ((2 : ℝ) ^ (9 * (1 + pPlus) / ζ)) ^ J_stop) :=
                mul_le_mul_of_nonneg_left hm9_le (by positivity)
            _ = (2 * C_F1 / lam) ^ (9 / ζ) * K ^ (9 / ζ) *
                  (lam * (2 : ℝ) ^ (9 * (1 + pPlus) / ζ)) ^ J_stop := by rw [mul_pow]; ring
            _ ≤ (2 * C_F1 / lam) ^ (9 / ζ) * K ^ P_pred * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hK_pow (by positivity))
                  (pow_le_one₀ (by positivity) hlam2) (by positivity) (by positivity)
            _ ≤ max ((32 : ℝ) ^ 9) _ * K ^ P_pred := by
                rw [mul_one]
                exact mul_le_mul_of_nonneg_right
                  ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)
    -- `1 ≤ (criticalA 1 / c_A) / criticalA m`
    have h1_le : (1 : ℝ) ≤ (criticalA 1 / c_A) / criticalA m := by
      rw [one_le_div (hA_pos m)]
      have hrat := (hA_ratio 1 m le_rfl hm1).1
      have hge1 : (1 : ℝ) ≤ (m : ℝ) / ((1 : ℕ) : ℝ) := by simp; exact_mod_cast hm1
      have hca : c_A * criticalA m ≤ criticalA 1 :=
        (le_div_iff₀ (hA_pos m)).mp
          ((le_mul_of_one_le_right hc_A.le (Real.one_le_rpow hge1 (by linarith))).trans hrat)
      have hca' : criticalA m * c_A ≤ criticalA 1 := by linarith
      exact (le_div_iff₀ hc_A).mpr hca'
    calc lam ^ J_stop * P J_stop
        ≤ lam ^ J_stop * ((13 : ℝ) ^ 9 * (m : ℝ) ^ 9 * h_i ^ 2) :=
          mul_le_mul_of_nonneg_left hP_triv (by positivity)
      _ = (13 : ℝ) ^ 9 * (lam ^ J_stop * (m : ℝ) ^ 9) * h_i ^ 2 * 1 := by ring
      _ ≤ (13 : ℝ) ^ 9 * (max ((32 : ℝ) ^ 9) (max (((2 : ℝ) ^ (J_off + 1)) ^ 9)
            ((2 * C_F1 / lam) ^ (9 / ζ))) * K ^ P_pred) * h_i ^ 2 *
          ((criticalA 1 / c_A) / criticalA m) :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlam_m9 (by positivity)) (sq_nonneg _))
            h1_le zero_le_one (by positivity)
      _ = C_stop * K ^ P_pred * h_i ^ 2 / criticalA m := by dsimp [C_stop]; ring
  -- 3. Unfold via `geom_recursion`
  have hlamR : lam * (2 : ℝ) ^ E_0 ≤ 1 / 2 := by
    dsimp [lam]; rw [← Real.rpow_add zero_lt_two]
    have hexp_le : -lam_exp + E_0 ≤ (-1 : ℝ) := by
      have := le_max_left (E_0 + 1) (max (9 : ℝ) (9 * (1 + pPlus) / ζ)); linarith
    calc (2 : ℝ) ^ (-lam_exp + E_0)
        ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
      _ = 1 / 2 := by norm_num
  have hrec := geom_recursion hlam_pos.le (by positivity)
    (div_nonneg (mul_nonneg (mul_nonneg hCstep_pos.le (by positivity)) (sq_nonneg _)) (hA_pos m).le)
    hlamR J_stop hstep
  rw [← hP0_eq]
  calc P 0
      ≤ lam ^ J_stop * P J_stop + 2 * (C_step * K ^ P_pred * h_i ^ 2 / criticalA m) := hrec
    _ ≤ C_stop * K ^ P_pred * h_i ^ 2 / criticalA m +
          2 * (C_step * K ^ P_pred * h_i ^ 2 / criticalA m) := add_le_add hbase le_rfl
    _ = C_pred * K ^ P_pred * h_i ^ 2 / criticalA m := by dsimp [C_pred]; ring

/-- Vertex layer for the cut and the two averaged prediction estimates. The
default is immaterial on the homogeneous cube, where the embedding is defined. -/
def protectedBandLayer {V : Type} [DecidableEq V] (ι : Site → Option V)
    (z : Site) (m : ℕ) (T : Finset V) (v_def : V) (s : ℕ) : Finset V :=
  let emb : Site → V := fun q => (ι q).getD v_def
  (protectedBandSites emb z m T s).image emb

/-- Isolated vertices can be omitted from a separating shell. -/
theorem protected_layer_separates {V : Type} [Fintype V] [DecidableEq V]
    {F J : FiniteGraph V} {ι : Site → Option V} {β : ℝ} {z : Site} {m : ℕ}
    (hm : 1 ≤ m) (hHom : IsHomogeneousInCube F ι β z (15 * m)) (hJF : J.IsSubgraph F)
    {T : Finset V} (hT : ∀ a ∈ T, ∀ b, J.J a b = 0) (v_def : V) (s : ℕ) (hs : s ≤ 6 * m) :
    let emb : Site → V := fun q => (ι q).getD v_def
    let C := (closedCube z s).image emb
    ∀ a ∈ C, a ∉ protectedBandLayer ι z m T v_def s → ∀ b, b ∉ C → J.J a b = 0 := by
  intro emb C a ha hD b hb
  by_cases hat : a ∈ T
  · exact hT a hat b
  refine layer_separates_inner_outer F J ι β z m s v_def hm hs hHom hJF a ha ?_ b hb
  intro ha'
  obtain ⟨q, hq, he⟩ := Finset.mem_image.mp ha'
  obtain ⟨hq6, hd⟩ := Finset.mem_filter.mp hq
  have he' : emb q = a := he
  have hqT : emb q ∉ T := by rw [he']; exact hat
  exact hD (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq6, hd, hqT⟩, he⟩)

/-- Cutting the active part of the shell still separates the interior from the
exterior. An omitted shell vertex is isolated already in J. -/
private lemma protected_layer_pair_zero {V : Type} [Fintype V] [DecidableEq V]
    {F J : FiniteGraph V} {ι : Site → Option V} {β : ℝ} {z : Site} {m : ℕ}
    (hm : 1 ≤ m) (hHom : IsHomogeneousInCube F ι β z (15 * m)) (hJF : J.IsSubgraph F)
    {T : Finset V} (hT : ∀ a ∈ T, ∀ b, J.J a b = 0) (v_def : V) (s : ℕ) (hs : s ≤ 6 * m)
    (x : Site) (i j : V) (hx : supDist x z < s) (hi : ι x = some i)
    (hj : ∀ y ∈ closedCube z s, ι y ≠ some j) :
    let emb : Site → V := fun q => (ι q).getD v_def
    (J.deleteVertices ((protectedBandSites emb z m T s).image emb)).pair i j = 0 := by
  intro emb
  let C := (closedCube z s).image emb
  let D := (protectedBandSites emb z m T s).image emb
  have hemb : ∀ q ∈ closedCube z (15 * m), ι q = some (emb q) := by
    intro q hq
    have hsome := hHom.emb_some q hq
    dsimp [emb]
    cases he : ι q with
    | some _ => rfl
    | none => simp [he] at hsome
  have hxC := (mem_closedCube_iff_supDist z x s).mpr hx.le
  have hiC : i ∈ C := Finset.mem_image.mpr ⟨x, hxC, by dsimp [emb]; rw [hi]; rfl⟩
  have hjC : j ∉ C := by
    intro hj'
    obtain ⟨q, hq, he⟩ := Finset.mem_image.mp hj'
    exact hj q hq ((hemb q (AppA1Local261GProof.closedCube_mono z (by omega) hq)).trans
      (congrArg some he))
  have hiD : i ∉ D := by
    intro hi'
    obtain ⟨q, hq, he⟩ := Finset.mem_image.mp hi'
    obtain ⟨hq6, hd, _⟩ := Finset.mem_filter.mp hq
    have hq15 := AppA1Local261GProof.closedCube_mono z (by omega : 6 * m ≤ 15 * m) hq6
    have hx15 := AppA1Local261GProof.closedCube_mono z (by omega : s ≤ 15 * m) hxC
    have heq := hHom.emb_inj q hq15 x hx15
      ((hemb q hq15).trans ((congrArg some he).trans hi.symm))
    exact hx.ne (heq ▸ hd)
  have hDC : D ⊆ C := Finset.image_subset_image fun q hq =>
    (mem_closedCube_iff_supDist z q s).mpr (Finset.mem_filter.mp hq).2.1.le
  exact fg_pairDeleted_eq_zero_of_sep J C D i j hiC hjC hiD (fun h => hjC (hDC h))
    (protected_layer_separates hm hHom hJF hT v_def s hs)

/-- The loss and the failure test use the same exponent as the A.3 passing row
estimate, with pMinus = (1 + 2Δ)/2. -/
noncomputable def protectedBandExponent (Δ : ℝ) : ℝ := ((1 + 2 * Δ) / 2 - 1) / 4

theorem protectedBandExponent_pos {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) :
    0 < protectedBandExponent Δ := by
  unfold protectedBandExponent
  linarith [h.critical.delta_gt]

set_option maxHeartbeats 1500000 in
/-- Protected reciprocal energy and positive prediction estimates on the same
middle layers. Their conjunction has the form used by the B.4 confinement step.
The initial mark can be on either side of the band. -/
theorem protected_band_predictions_15m {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hPosPred : HuangPositivePrediction) (hVisit : HuangVisitMoments) :
    ∃ cstar P C_band : ℝ, 0 < cstar ∧ 1 ≤ P ∧ 1 ≤ C_band ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        let N := firstExcessScale β δ
        ∀ {V : Type} [Fintype V] [DecidableEq V] (F J : FiniteGraph V) (ι : Site → Option V)
          (z : Site) (m : ℕ) (T : Finset V),
          1 ≤ m → ((15 * m : ℕ) : ℝ) ≤ cstar * (N : ℝ) →
          IsHomogeneousInCube F ι β z (15 * m) → J.IsSubgraph F →
          (∀ a ∈ T, ∀ b, J.J a b = 0) →
          let K := protectedBandLoss F J ι z m T (protectedBandExponent Δ)
          let Vm := embeddedUniform ι (bandSet z m)
          let I := Finset.Icc (3 * m + m / 2) (4 * m + m / 2)
          ∀ (v_def i : V),
            ((∃ x ∈ closedCube z m, ι x = some i) ∨
              (∀ y ∈ closedCube z (8 * m - 1), ι y ≠ some i)) →
            let D := protectedBandLayer ι z m T v_def
            let R := C_band * K ^ P
            (I.card : ℝ)⁻¹ * ∑ t ∈ I, recEnergy J (D t) ^ 2 ≤ R / criticalA m ∧
            (I.card : ℝ)⁻¹ * ∑ t ∈ I, posPred J (D t) i ^ 2 ≤
              R * J.pairMeasure (fun v => if v = i then 1 else 0) Vm ^ 2 / criticalA m := by
  let pMinus : ℝ := (1 + 2 * Δ) / 2
  let pPlus : ℝ := (2 * Δ + 3 / 2) / 2
  have hpM1 : 1 < pMinus := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpM_lt : pMinus < 2 * Δ := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpP1 : 2 * Δ < pPlus := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  have hpP2 : pPlus < 3 / 2 := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  have hpMP : pMinus < pPlus := hpM_lt.trans hpP1
  obtain ⟨c_A, C_A, hc_A, hC_A, _, hA_ratio⟩ :=
    h.critical.critical_pair_bounds pMinus pPlus hpM1 hpM_lt hpP1 hpP2
  have hA_pos : ∀ r, 0 < criticalA r := h.critical.criticalA_pos
  obtain ⟨cstar_h, c_F, C_F, C_sh, C_row, j_off, hcstar_h, hc_F, hC_F, hC_sh, hC_row, hjoff2, hhom_ev⟩ :=
    hom15_cell_bounds h hpM1 hpMP hpP2 hc_A hC_A hA_ratio
  obtain ⟨cstar_l, _, C_loc, hcstar_l, _, hC_loc, hloc_ev⟩ := h.upstream.local_est.exists_cstar
  obtain ⟨j₀, _, hpass_row_all⟩ :=
    passing_cube_lower_row hVisit hpM1 hpMP hpP2 hc_A hC_A hc_F hC_F hC_sh hA_pos hA_ratio
  -- Constants from the active layer estimate, uniform in the graph and tube.
  let ν₀ : ℝ := (pMinus - 1) / 4
  let ζ : ℝ := (pMinus - 1) / 2
  let J_off : ℕ := max j_off (j₀ + 1)
  let c_pass : ℝ := (c_F / (2 * (13 : ℝ) ^ 3)) * c_A
  let C_cell : ℝ := max (criticalA 1) (32 * C_F / c_F ^ 2 * c_A⁻¹)
  let C_fail : ℝ := C_cell * c_A⁻¹ * ((2 : ℝ) ^ ζ / ((2 : ℝ) ^ ζ - 1))
  let C_buf : ℝ := 64 * C_loc ^ 2 * C_A * (2 : ℝ) ^ (4 * pPlus)
  let C_F1 : ℝ := 4 * C_buf * C_fail
  let E_0 : ℝ := pPlus + (1 + pPlus) * (12 - 4 * pMinus) / ζ
  let lam_exp : ℝ := max (E_0 + 1) (max 9 (9 * (1 + pPlus) / ζ))
  let lam : ℝ := (2 : ℝ) ^ (-lam_exp)
  let C_pass_p : ℝ := 2 * C_row / c_pass ^ 2
  let C_u_base : ℝ := max ((2 : ℝ) ^ (J_off + 2)) (2 * (2 * C_F1 / lam) ^ (1 / ζ))
  let C_step : ℝ := (C_pass_p ^ 2 * C_buf / (2 * lam)) * C_u_base ^ (12 - 4 * pMinus)
  let C_stop : ℝ := (13 : ℝ) ^ 9 * (criticalA 1 / c_A) *
    max ((32 : ℝ) ^ 9) (max (((2 : ℝ) ^ (J_off + 1)) ^ 9) ((2 * C_F1 / lam) ^ (9 / ζ)))
  let P_pred : ℝ := max 1 (max ((12 - 4 * pMinus) / ζ) (9 / ζ))
  let C_pred : ℝ := C_stop + 2 * C_step
  let C_rec : ℝ := max ((13 * ((2 ^ J_off : ℕ) : ℝ)) ^ 3 * (criticalA 1 / c_A))
    ((C_row / c_pass ^ 2) * ((2 ^ (J_off + 1) : ℕ) : ℝ) ^ (6 - 2 * pMinus) + C_fail)
  let C_band := max 1 (max C_rec C_pred)
  let cstar := min cstar_h cstar_l
  refine ⟨cstar, P_pred, C_band, lt_min hcstar_h hcstar_l, le_max_left _ _,
    le_max_left _ _, ?_⟩
  filter_upwards [hhom_ev, hloc_ev] with β hhomβ hlocβ
  obtain ⟨_, hhom_b⟩ := hhomβ
  dsimp only
  intro V _ _ F J ι z m T hm1 h15m_N hHom hJF hT
  have h15m_h : ((15 * m : ℕ) : ℝ) ≤ cstar_h * (firstExcessScale β δ : ℝ) :=
    h15m_N.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  have h15m_l : ((15 * m : ℕ) : ℝ) ≤ cstar_l * (firstExcessScale β δ : ℝ) :=
    h15m_N.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
  obtain ⟨hpw_6m, hrow_6m, hcell_6m⟩ := hhom_b F ι z m hm1 h15m_h hHom
  have cells : BandCellEstimates F J ι z m j_off j₀ pMinus c_F C_F C_sh C_row :=
    ⟨fun p k_hi vp hιp => hpass_row_all F J ι z p m k_hi vp hJF hm1 hιp,
      hpw_6m, hrow_6m, hcell_6m⟩
  have hloc_m : ∀ (q : Site) (d : ℕ), 1 ≤ d → d ≤ m →
      boxMean β (closedCube q d) (boundaryField β (closedCube q d) (fun _ => 1)) q ≤
        C_loc * √(criticalA d) := fun q d hd1 hdm =>
    (hlocβ.1 q d hd1 ((by exact_mod_cast (by omega : d ≤ 15 * m) : (d : ℝ) ≤ ((15 * m : ℕ) : ℝ)).trans h15m_l)).2
  let K : ℝ := protectedBandLoss F J ι z m T ν₀
  let Vm := embeddedUniform ι (bandSet z m)
  have hK_ge1 : 1 ≤ K := one_le_protectedBandLoss hJF hA_pos ι z m T ν₀
  let I0 : Finset ℕ := Finset.Icc (3 * m + m / 2) (4 * m + m / 2)
  have hI0_card : I0.card = m + 1 := by dsimp [I0]; rw [Nat.card_Icc]; omega
  have hemb6 : ∀ (v : V) (q : Site), q ∈ closedCube z (6 * m) → ι q = some ((ι q).getD v) := by
    intro v q hq
    have hsome := hHom.emb_some q (AppA1Local261GProof.closedCube_mono z (by omega) hq)
    cases he : ι q with
    | none => simp [he] at hsome
    | some _ => rfl
  -- Outer geometric family
  let I_out (k : ℕ) : Finset ℕ :=
    if k = 0 then I0 else Finset.Icc (5 * m - m / 2 ^ k + 1) (5 * m - m / 2 ^ (k + 1))
  let I_out_far (k : ℕ) : Finset ℕ :=
    Finset.Icc (5 * m - m / 2 ^ (k + 1) - m / 2 ^ (k + 3) + 1) (5 * m - m / 2 ^ (k + 1))
  have houter_pred : ∀ (v_def j_out : V),
      (∀ y ∈ closedCube z (8 * m - 1), ι y ≠ some j_out) →
      let emb : Site → V := fun q => (ι q).getD v_def
      let S_layer := protectedBandSites emb z m T
      let D_layer (t : ℕ) : Finset V := (S_layer t).image emb
      (I0.card : ℝ)⁻¹ * ∑ t ∈ I0, posPred J (D_layer t) j_out ^ 2 ≤
        C_pred * K ^ P_pred * J.pairMeasure (fun v => if v = j_out then 1 else 0) Vm ^ 2 / criticalA m := by
    intro v_def j_out hj_out emb S_layer D_layer
    have hI0_eq : I_out 0 = I0 := ite_eq_left rfl
    rw [← hI0_eq]
    refine protected_posPred_I0_bound hPosPred hVisit hpM1 hpMP hpP2 hc_A hC_A hc_F hC_F
      hC_row hC_loc hjoff2 hA_pos hA_ratio F J ι β z m v_def j_out hm1 hHom hJF T hloc_m
      cells I_out I_out_far hI0_eq ?_ ?_
    · intro k t ht
      dsimp [I_out] at ht
      split_ifs at ht with hk0
      · have := Finset.mem_Icc.mp ht; omega
      · obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
        have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        have h2k : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk1
        have hle : m / 2 ^ k ≤ m / 2 := Nat.div_le_div_left h2k (by omega)
        refine ⟨?_, ht2.trans (Nat.sub_le _ _)⟩
        have hsub_ge : 5 * m - m / 2 ≤ 5 * m - m / 2 ^ k := Nat.sub_le_sub_left hle (5 * m)
        have h3m : 3 * m ≤ 5 * m - m / 2 := by omega
        exact h3m.trans (hsub_ge.trans ((Nat.le_succ _).trans ht1))
    · intro k hk_m
      set N_k : ℕ := m / 2 ^ (k + 1)
      have hNk16 : 16 ≤ N_k := Nat.le_div_iff_mul_le (Nat.pow_pos (by omega)) |>.mpr hk_m
      have hdiv2 : m / 2 ^ (k + 2) = N_k / 2 := by
        dsimp [N_k]; rw [pow_succ, Nat.div_div_eq_div_mul]
      have hdiv4 : m / 2 ^ (k + 4) = N_k / 8 := by
        dsimp [N_k]; rw [show k + 4 = (k + 1) + 3 by omega, pow_add, show (2 : ℕ) ^ 3 = 8 by norm_num,
          Nat.div_div_eq_div_mul]
      have hdiv3 : m / 2 ^ (k + 3) = N_k / 4 := by
        dsimp [N_k]; rw [show k + 3 = (k + 1) + 2 by omega, pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num,
          Nat.div_div_eq_div_mul]
      have hIk_card : (m : ℝ) / (2 : ℝ) ^ (k + 2) ≤ ((I_out k).card : ℝ) := by
        dsimp [I_out]; split_ifs with hk0
        · rw [hI0_card]
          have : (m : ℝ) / (2 : ℝ) ^ (k + 2) ≤ (m : ℝ) := div_le_self (Nat.cast_nonneg m)
            (by exact_mod_cast (Nat.one_le_pow (k + 2) 2 (by omega)))
          linarith [show (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : m ≤ m + 1)]
        · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
          have hdiv_prev : m / 2 ^ k = 2 * N_k + (m / 2 ^ k) % 2 := by
            have : (m / 2 ^ k) / 2 = N_k := by dsimp [N_k]; rw [pow_succ, Nat.div_div_eq_div_mul]
            rw [← this]; exact (Nat.div_add_mod _ 2).symm
          have hle_m : m / 2 ^ k ≤ m := Nat.div_le_self _ _
          have hcard_eq : (Finset.Icc (5 * m - m / 2 ^ k + 1) (5 * m - N_k)).card =
              m / 2 ^ k - N_k := by rw [Nat.card_Icc]; omega
          have hge_Nk : N_k ≤ m / 2 ^ k - N_k := by omega
          have hcast : (m : ℝ) ≤ (2 : ℝ) ^ (k + 2) * (N_k : ℝ) := by
            have hrem := Nat.div_add_mod m (2 ^ (k + 1))
            have hmlt := Nat.mod_lt m (Nat.pow_pos (show 0 < 2 by omega) (n := k + 1))
            have h2eq : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ]; ring
            have hle : m ≤ 2 ^ (k + 2) * N_k := by rw [h2eq]; dsimp [N_k] at hNk16 ⊢; nlinarith
            exact_mod_cast hle
          rw [hcard_eq]
          exact (div_le_iff₀' (by positivity)).mpr (hcast.trans (mul_le_mul_of_nonneg_left
            (by exact_mod_cast hge_Nk) (by positivity)))
      have hfar_sub : I_out_far (k + 1) ⊆ I_out (k + 1) := by
        intro s hs
        dsimp [I_out_far, I_out] at hs ⊢
        rw [Finset.mem_Icc] at hs ⊢
        rw [show k + 1 + 1 = k + 2 by omega, show k + 1 + 3 = k + 4 by omega, hdiv2, hdiv4] at hs
        rw [show k + 1 + 1 = k + 2 by omega, show m / 2 ^ (k + 1) = N_k from rfl, hdiv2]
        omega
      have hfar_ne : (I_out_far (k + 1)).Nonempty := by
        refine ⟨5 * m - N_k / 2, ?_⟩
        dsimp [I_out_far]
        rw [Finset.mem_Icc, show k + 1 + 1 = k + 2 by omega, show k + 1 + 3 = k + 4 by omega, hdiv2, hdiv4]
        have hNk_le_m : N_k ≤ m := Nat.div_le_self _ _
        omega
      have hfar_ratio : ((I_out (k + 1)).card : ℝ) ≤ 16 * ((I_out_far (k + 1)).card : ℝ) := by
        dsimp [I_out, I_out_far]
        rw [Nat.card_Icc, Nat.card_Icc, show k + 1 + 1 = k + 2 by omega,
            show k + 1 + 3 = k + 4 by omega, show m / 2 ^ (k + 1) = N_k from rfl, hdiv2, hdiv4]
        have hnat : 5 * m - N_k / 2 + 1 - (5 * m - N_k + 1) ≤
            16 * (5 * m - N_k / 2 + 1 - (5 * m - N_k / 2 - N_k / 8 + 1)) := by omega
        exact_mod_cast hnat
      have hgap : ∀ t ∈ I_out k, ∀ s ∈ I_out_far (k + 1),
          let gap : ℕ := if t ≥ s then t - s else s - t
          m / 2 ^ (k + 3) + 1 ≤ gap ∧ gap ≤ 2 * m := by
        intro t ht s hs
        dsimp [I_out, I_out_far] at ht hs
        rw [Finset.mem_Icc, show k + 1 + 1 = k + 2 by omega, show k + 1 + 3 = k + 4 by omega, hdiv2, hdiv4] at hs
        have ht_hi : t ≤ 5 * m - N_k := by
          split_ifs at ht with hk0
          · subst hk0; have := Finset.mem_Icc.mp ht; dsimp [N_k] at *; omega
          · have := Finset.mem_Icc.mp ht; exact this.2
        have ht_lo : 3 * m ≤ t := by
          split_ifs at ht with hk0
          · have := Finset.mem_Icc.mp ht; omega
          · have := Finset.mem_Icc.mp ht
            have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
            have h2k : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk1
            have hle : m / 2 ^ k ≤ m / 2 := Nat.div_le_div_left h2k (by omega)
            omega
        dsimp only
        rw [hdiv3]; split_ifs <;> omega
      have hsep_out : ∀ t ∈ I_out k, ∀ s ∈ I_out_far (k + 1),
          ∀ q ∈ S_layer t, (J.deleteVertices (D_layer s)).pair j_out (emb q) = 0 := by
        intro t ht s hs q hq
        rw [fg_pair_symm]
        have hqt : supDist q z = t := (Finset.mem_filter.mp hq).2.1
        have ht_lt_s : t < s := by
          have hg := (hgap t ht s hs).1
          dsimp [I_out, I_out_far] at ht hs
          rw [Finset.mem_Icc, show k + 1 + 1 = k + 2 by omega, show k + 1 + 3 = k + 4 by omega, hdiv2, hdiv4] at hs
          have ht_hi : t ≤ 5 * m - N_k := by
            split_ifs at ht with hk0
            · subst hk0; have := Finset.mem_Icc.mp ht; dsimp [N_k] at *; omega
            · exact (Finset.mem_Icc.mp ht).2
          omega
        have hs_le_5m : s ≤ 5 * m := by
          dsimp [I_out_far] at hs; exact (Finset.mem_Icc.mp hs).2.trans (Nat.sub_le _ _)
        exact protected_layer_pair_zero hm1 hHom hJF hT v_def s (by omega) q (emb q) j_out
          (by omega) (hemb6 v_def q (Finset.mem_filter.mp hq).1)
          (fun y hy => hj_out y (AppA1Local261GProof.closedCube_mono z (by omega) hy))
      exact ⟨hIk_card, hfar_sub, hfar_ne, hfar_ratio, hgap, hsep_out⟩
  -- Inner geometric family for any `vx` with `x ∈ closedCube z m`
  let I_in (k : ℕ) : Finset ℕ :=
    if k = 0 then I0 else Finset.Icc (3 * m + m / 2 ^ (k + 1)) (3 * m + m / 2 ^ k - 1)
  let I_in_far (k : ℕ) : Finset ℕ :=
    Finset.Icc (3 * m + m / 2 ^ (k + 1)) (3 * m + m / 2 ^ (k + 1) + m / 2 ^ (k + 3) - 1)
  have hinner_pred : ∀ (v_def : V) (x : Site) (vx : V), x ∈ closedCube z m → ι x = some vx →
      let emb : Site → V := fun q => (ι q).getD v_def
      let S_layer := protectedBandSites emb z m T
      let D_layer (t : ℕ) : Finset V := (S_layer t).image emb
      (I0.card : ℝ)⁻¹ * ∑ t ∈ I0, posPred J (D_layer t) vx ^ 2 ≤
        C_pred * K ^ P_pred * J.pairMeasure (fun v => if v = vx then 1 else 0) Vm ^ 2 / criticalA m := by
    intro v_def x vx hx hιx emb S_layer D_layer
    have hI0_eq : I_in 0 = I0 := ite_eq_left rfl
    rw [← hI0_eq]
    refine protected_posPred_I0_bound hPosPred hVisit hpM1 hpMP hpP2 hc_A hC_A hc_F hC_F
      hC_row hC_loc hjoff2 hA_pos hA_ratio F J ι β z m v_def vx hm1 hHom hJF T hloc_m
      cells I_in I_in_far hI0_eq ?_ ?_
    · intro k t ht
      dsimp [I_in] at ht; split_ifs at ht with hk0
      · have := Finset.mem_Icc.mp ht; omega
      · obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
        have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        have h2k : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk1
        have hle : m / 2 ^ k ≤ m / 2 := Nat.div_le_div_left h2k (by omega)
        refine ⟨(Nat.le_add_right (3 * m) _).trans ht1, ?_⟩
        exact ht2.trans ((Nat.sub_le _ 1).trans (by omega))
    · intro k hk_m
      set N_k : ℕ := m / 2 ^ (k + 1)
      have hNk16 : 16 ≤ N_k := Nat.le_div_iff_mul_le (Nat.pow_pos (by omega)) |>.mpr hk_m
      have hdiv2 : m / 2 ^ (k + 2) = N_k / 2 := by
        dsimp [N_k]; rw [pow_succ, Nat.div_div_eq_div_mul]
      have hdiv3 : m / 2 ^ (k + 3) = N_k / 4 := by
        dsimp [N_k]; rw [show k + 3 = (k + 1) + 2 by omega, pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num,
          Nat.div_div_eq_div_mul]
      have hdiv4 : m / 2 ^ (k + 4) = N_k / 8 := by
        dsimp [N_k]; rw [show k + 4 = (k + 1) + 3 by omega, pow_add, show (2 : ℕ) ^ 3 = 8 by norm_num,
          Nat.div_div_eq_div_mul]
      have hIk_card : (m : ℝ) / (2 : ℝ) ^ (k + 2) ≤ ((I_in k).card : ℝ) := by
        dsimp [I_in]; split_ifs with hk0
        · rw [hI0_card]
          have : (m : ℝ) / (2 : ℝ) ^ (k + 2) ≤ (m : ℝ) := div_le_self (Nat.cast_nonneg m)
            (by exact_mod_cast (Nat.one_le_pow (k + 2) 2 (by omega)))
          linarith [show (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : m ≤ m + 1)]
        · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
          have hdiv_prev : m / 2 ^ k = 2 * N_k + (m / 2 ^ k) % 2 := by
            have : (m / 2 ^ k) / 2 = N_k := by dsimp [N_k]; rw [pow_succ, Nat.div_div_eq_div_mul]
            rw [← this]; exact (Nat.div_add_mod _ 2).symm
          have hcard_eq : (Finset.Icc (3 * m + N_k) (3 * m + m / 2 ^ k - 1)).card =
              m / 2 ^ k - N_k := by rw [Nat.card_Icc]; omega
          have hge_Nk : N_k ≤ m / 2 ^ k - N_k := by omega
          have hcast : (m : ℝ) ≤ (2 : ℝ) ^ (k + 2) * (N_k : ℝ) := by
            have hrem := Nat.div_add_mod m (2 ^ (k + 1))
            have hmlt := Nat.mod_lt m (Nat.pow_pos (show 0 < 2 by omega) (n := k + 1))
            have h2eq : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ]; ring
            have hle : m ≤ 2 ^ (k + 2) * N_k := by rw [h2eq]; dsimp [N_k] at hNk16 ⊢; nlinarith
            exact_mod_cast hle
          rw [hcard_eq]
          exact (div_le_iff₀' (by positivity)).mpr (hcast.trans (mul_le_mul_of_nonneg_left
            (by exact_mod_cast hge_Nk) (by positivity)))
      have hfar_sub : I_in_far (k + 1) ⊆ I_in (k + 1) := by
        intro s hs
        dsimp [I_in_far, I_in] at hs ⊢
        rw [Finset.mem_Icc] at hs ⊢
        rw [show k + 1 + 1 = k + 2 by omega, show k + 1 + 3 = k + 4 by omega, hdiv2, hdiv4] at hs
        rw [show k + 1 + 1 = k + 2 by omega, show m / 2 ^ (k + 1) = N_k from rfl, hdiv2]
        omega
      have hfar_ne : (I_in_far (k + 1)).Nonempty := by
        refine ⟨3 * m + N_k / 2, ?_⟩
        dsimp [I_in_far]
        rw [Finset.mem_Icc, show k + 1 + 1 = k + 2 by omega, show k + 1 + 3 = k + 4 by omega, hdiv2, hdiv4]
        omega
      have hfar_ratio : ((I_in (k + 1)).card : ℝ) ≤ 16 * ((I_in_far (k + 1)).card : ℝ) := by
        dsimp [I_in, I_in_far]
        rw [Nat.card_Icc, Nat.card_Icc, show k + 1 + 1 = k + 2 by omega,
            show k + 1 + 3 = k + 4 by omega, show m / 2 ^ (k + 1) = N_k from rfl, hdiv2, hdiv4]
        have hnat : 3 * m + N_k - 1 + 1 - (3 * m + N_k / 2) ≤
            16 * (3 * m + N_k / 2 + N_k / 8 - 1 + 1 - (3 * m + N_k / 2)) := by omega
        exact_mod_cast hnat
      have hgap : ∀ t ∈ I_in k, ∀ s ∈ I_in_far (k + 1),
          let gap : ℕ := if t ≥ s then t - s else s - t
          m / 2 ^ (k + 3) + 1 ≤ gap ∧ gap ≤ 2 * m := by
        intro t ht s hs
        dsimp [I_in, I_in_far] at ht hs
        rw [Finset.mem_Icc, show k + 1 + 1 = k + 2 by omega, show k + 1 + 3 = k + 4 by omega, hdiv2, hdiv4] at hs
        have ht_lo : 3 * m + N_k ≤ t := by
          split_ifs at ht with hk0
          · subst hk0; have := Finset.mem_Icc.mp ht; dsimp [N_k] at *; omega
          · exact (Finset.mem_Icc.mp ht).1
        have ht_hi : t ≤ 5 * m := by
          split_ifs at ht with hk0
          · have := Finset.mem_Icc.mp ht; omega
          · have := Finset.mem_Icc.mp ht
            have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
            have h2k : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk1
            have hle : m / 2 ^ k ≤ m / 2 := Nat.div_le_div_left h2k (by omega)
            omega
        dsimp only
        rw [hdiv3]; split_ifs <;> omega
      have hsep_in : ∀ t ∈ I_in k, ∀ s ∈ I_in_far (k + 1),
          ∀ q ∈ S_layer t, (J.deleteVertices (D_layer s)).pair vx (emb q) = 0 := by
        intro t ht s hs q hq
        have hqt : supDist q z = t := (Finset.mem_filter.mp hq).2.1
        have hs_lt_t : s < t := by
          dsimp [I_in, I_in_far] at ht hs
          rw [Finset.mem_Icc, show k + 1 + 1 = k + 2 by omega, show k + 1 + 3 = k + 4 by omega, hdiv2, hdiv4] at hs
          have ht_lo : 3 * m + N_k ≤ t := by
            split_ifs at ht with hk0
            · subst hk0; have := Finset.mem_Icc.mp ht; dsimp [N_k] at *; omega
            · exact (Finset.mem_Icc.mp ht).1
          omega
        have hs_ge_3m : 3 * m ≤ s := by
          dsimp [I_in_far] at hs
          exact (Nat.le_add_right (3 * m) _).trans (Finset.mem_Icc.mp hs).1
        have hs_le_5m : s ≤ 5 * m := by
          dsimp [I_in_far] at hs
          rw [Finset.mem_Icc, show k + 1 + 1 = k + 2 by omega, show k + 1 + 3 = k + 4 by omega, hdiv2, hdiv4] at hs
          have : N_k ≤ m := Nat.div_le_self _ _; omega
        have hxm := (mem_closedCube_iff_supDist z x m).mp hx
        refine protected_layer_pair_zero hm1 hHom hJF hT v_def s (by omega) x vx (emb q)
          (by omega) hιx ?_
        intro w hw hwq
        have hw15 := AppA1Local261GProof.closedCube_mono z (by omega : s ≤ 15 * m) hw
        have hq6 := (Finset.mem_filter.mp hq).1
        have hq15 := AppA1Local261GProof.closedCube_mono z (by omega : 6 * m ≤ 15 * m) hq6
        have heq := hHom.emb_inj w hw15 q hq15 (hwq.trans (hemb6 v_def q hq6).symm)
        have hw' := (mem_closedCube_iff_supDist z w s).mp hw
        rw [heq, hqt] at hw'
        omega
      exact ⟨hIk_card, hfar_sub, hfar_ne, hfar_ratio, hgap, hsep_in⟩
  intro v_def i hi
  let D := protectedBandLayer ι z m T v_def
  have hK_nn : 0 ≤ K := zero_le_one.trans hK_ge1
  have hC_band : 1 ≤ C_band := le_max_left _ _
  have hC_rec : C_rec ≤ C_band := (le_max_left _ _).trans (le_max_right _ _)
  have hC_pred : C_pred ≤ C_band := (le_max_right _ _).trans (le_max_right _ _)
  constructor
  · have hr := protected_recEnergy_I0_avg_le hpM1 (hpMP.trans hpP2) hc_A hc_F hC_F hC_row
      hjoff2 hA_pos hA_ratio F J ι β z m v_def hm1 hHom hJF T cells
    have hpow : K ≤ K ^ P_pred := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hK_ge1
        (show 1 ≤ P_pred from le_max_left _ _)
    exact hr.trans (div_le_div_of_nonneg_right
      (mul_le_mul hC_rec hpow hK_nn (zero_le_one.trans hC_band)) (hA_pos m).le)
  · have hp : (I0.card : ℝ)⁻¹ * ∑ t ∈ I0, posPred J (D t) i ^ 2 ≤
        C_pred * K ^ P_pred * J.pairMeasure (fun v => if v = i then 1 else 0) Vm ^ 2 /
          criticalA m := by
      rcases hi with ⟨x, hx, hix⟩ | hout
      · exact hinner_pred v_def x i hx hix
      · exact houter_pred v_def i hout
    exact hp.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC_pred (Real.rpow_nonneg hK_nn _)) (sq_nonneg _)) (hA_pos m).le)

/-- The protected A.3 band cut. Only the reference graph must be homogeneous.
The ambient vertex type is unchanged, with the couplings incident to T zero in J.
Both endpoint rows are taken against the full embedded band measure. -/
theorem protected_band_cut_15m {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hPosPred : HuangPositivePrediction) (hVisit : HuangVisitMoments) :
    ∃ cstar P C_band : ℝ, 0 < cstar ∧ 1 ≤ P ∧ 1 ≤ C_band ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        let N := firstExcessScale β δ
        ∀ {V : Type} [Fintype V] [DecidableEq V] (F J : FiniteGraph V) (ι : Site → Option V)
          (z : Site) (m : ℕ) (T : Finset V),
          1 ≤ m → ((15 * m : ℕ) : ℝ) ≤ cstar * (N : ℝ) →
          IsHomogeneousInCube F ι β z (15 * m) → J.IsSubgraph F →
          (∀ a ∈ T, ∀ b, J.J a b = 0) →
          let K := protectedBandLoss F J ι z m T (protectedBandExponent Δ)
          let Vm := embeddedUniform ι (bandSet z m)
          ∀ (x : Site) (vx j : V), x ∈ closedCube z m → ι x = some vx →
            (∀ y ∈ closedCube z (8 * m - 1), ι y ≠ some j) →
            J.pair vx j ≤ C_band * K ^ P *
              J.pairMeasure (fun v => if v = vx then 1 else 0) Vm *
              J.pairMeasure (fun v => if v = j then 1 else 0) Vm / criticalA m := by
  obtain ⟨cstar, P_pred, C_pred, hcstar, hP, hC, hpred⟩ :=
    protected_band_predictions_15m h hPosPred hVisit
  refine ⟨cstar, P_pred, 2 * C_pred, hcstar, hP, by linarith, ?_⟩
  filter_upwards [hpred] with β hpredβ
  intro N V _ _ F J ι z m T hm1 h15m_N hHom hJF hT K Vm
  have hA_pos := h.critical.criticalA_pos
  have hK_ge1 : 1 ≤ K := one_le_protectedBandLoss hJF hA_pos ι z m T (protectedBandExponent Δ)
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge1
  have hCpred_pos : 0 < C_pred := zero_lt_one.trans_le hC
  let I0 := Finset.Icc (3 * m + m / 2) (4 * m + m / 2)
  have hI0_card : I0.card = m + 1 := by dsimp [I0]; rw [Nat.card_Icc]; omega
  have hI0_pos : (0 : ℝ) < (I0.card : ℝ) := by rw [hI0_card]; positivity
  have hpred' := hpredβ F J ι z m T hm1 h15m_N hHom hJF hT
  -- Average the two prediction bounds over the common middle layers.
  intro x vx j hx hιx hj_out
  let emb : Site → V := fun q => (ι q).getD vx
  let S_layer := protectedBandSites emb z m T
  let D_layer (t : ℕ) : Finset V := (S_layer t).image emb
  have hpt_t : ∀ t ∈ I0, J.pair vx j ≤ 2 * posPred J (D_layer t) vx * posPred J (D_layer t) j := by
    intro t ht
    have ht_bd := Finset.mem_Icc.mp ht
    have hxm := (mem_closedCube_iff_supDist z x m).mp hx
    have hdel0 : (J.deleteVertices (D_layer t)).pair vx j = 0 :=
      protected_layer_pair_zero hm1 hHom hJF hT vx t (by omega) x vx j (by omega) hιx
        (fun y hy => hj_out y (AppA1Local261GProof.closedCube_mono z (by omega) hy))
    have hpp := hPosPred J (D_layer t) vx j
    linarith
  -- Cauchy–Schwarz for the average of the products.
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq I0
    (fun t => posPred J (D_layer t) vx) (fun t => posPred J (D_layer t) j)
  have hsum_le : (I0.card : ℝ) * J.pair vx j ≤
      2 * ∑ t ∈ I0, posPred J (D_layer t) vx * posPred J (D_layer t) j := by
    calc (I0.card : ℝ) * J.pair vx j
        = ∑ _t ∈ I0, J.pair vx j := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ I0, (2 * posPred J (D_layer t) vx * posPred J (D_layer t) j) := Finset.sum_le_sum hpt_t
      _ = 2 * ∑ t ∈ I0, posPred J (D_layer t) vx * posPred J (D_layer t) j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  have havg_cs : J.pair vx j ^ 2 ≤
      4 * ((I0.card : ℝ)⁻¹ * ∑ t ∈ I0, posPred J (D_layer t) vx ^ 2) *
          ((I0.card : ℝ)⁻¹ * ∑ t ∈ I0, posPred J (D_layer t) j ^ 2) := by
    have h1 : J.pair vx j ≤ 2 * ((I0.card : ℝ)⁻¹ * ∑ t ∈ I0, posPred J (D_layer t) vx * posPred J (D_layer t) j) := by
      have := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hI0_pos.le)
      rw [inv_mul_cancel_left₀ hI0_pos.ne'] at this; linarith
    have hsq := pow_le_pow_left₀ (fg_pair_nonneg J vx j) h1 2
    calc J.pair vx j ^ 2
        ≤ (2 * ((I0.card : ℝ)⁻¹ * ∑ t ∈ I0, posPred J (D_layer t) vx * posPred J (D_layer t) j)) ^ 2 := hsq
      _ = 4 * ((I0.card : ℝ)⁻¹) ^ 2 * (∑ t ∈ I0, posPred J (D_layer t) vx * posPred J (D_layer t) j) ^ 2 := by ring
      _ ≤ 4 * ((I0.card : ℝ)⁻¹) ^ 2 *
            ((∑ t ∈ I0, posPred J (D_layer t) vx ^ 2) * (∑ t ∈ I0, posPred J (D_layer t) j ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = _ := by ring
  have hP_vx := (hpred' vx vx (Or.inl ⟨x, hx, hιx⟩)).2
  have hP_j := (hpred' vx j (Or.inr hj_out)).2
  have hVm_nn : ∀ w, 0 ≤ Vm w := embeddedUniform_nonneg ι (bandSet z m)
  have h_vx_nn : 0 ≤ J.pairMeasure (fun v => if v = vx then 1 else 0) Vm := by
    unfold FiniteGraph.pairMeasure
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ if a = vx then 1 else 0 by split_ifs <;> norm_num) (hVm_nn b))
        (fg_pair_nonneg J a b)
  have h_j_nn : 0 ≤ J.pairMeasure (fun v => if v = j then 1 else 0) Vm := by
    unfold FiniteGraph.pairMeasure
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ if a = j then 1 else 0 by split_ifs <;> norm_num) (hVm_nn b))
        (fg_pair_nonneg J a b)
  have hAm_nn : 0 ≤ criticalA m := (hA_pos m).le
  have hsq_final : J.pair vx j ^ 2 ≤
      (2 * C_pred * K ^ P_pred *
        J.pairMeasure (fun v => if v = vx then 1 else 0) Vm *
        J.pairMeasure (fun v => if v = j then 1 else 0) Vm / criticalA m) ^ 2 := by
    calc J.pair vx j ^ 2
        ≤ 4 * (C_pred * K ^ P_pred * J.pairMeasure (fun v => if v = vx then 1 else 0) Vm ^ 2 / criticalA m) *
              (C_pred * K ^ P_pred * J.pairMeasure (fun v => if v = j then 1 else 0) Vm ^ 2 / criticalA m) :=
          havg_cs.trans (mul_le_mul (mul_le_mul_of_nonneg_left hP_vx (by norm_num)) hP_j
            (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity))
      _ = _ := by ring
  have hlin := Real.le_sqrt_of_sq_le hsq_final
  rw [Real.sqrt_sq (by positivity)] at hlin
  exact hlin

end IsingOrderedGap.AppAB4
