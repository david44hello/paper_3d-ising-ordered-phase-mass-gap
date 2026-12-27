-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_Comparison
public import IsingOrderedGap.Proofs.LowTempInfrared

@[expose] public section

open Filter Topology Finset

namespace IsingOrderedGap.AppAFull

/-- Hot Lemma 3.1(3) as transported in Step 1 of the proof of Part Eight Proposition 4.1.
The matching radius is ρ = r/16. The supremum estimate uses the exterior of
radius 2ρ = r/8, with the error still evaluated at ρ. -/
def HeatedPrediction (δ : ℝ) : Prop :=
  ∃ cstar ω C_ope c_b C_b L : ℝ,
    8 ≤ L ∧ 0 < cstar ∧ 0 < ω ∧ 0 < C_ope ∧ 0 < c_b ∧ 0 < C_b ∧
    ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      let N := firstExcessScale β δ
      ∀ (z : Site) (dir : Fin 3) (s r : ℕ),
        let ρ := (r : ℝ) / 16
        ⌊L⌋₊ ≤ s → L * (s : ℝ) ≤ ρ → (r : ℝ) ≤ cstar * (N : ℝ) →
        ∃ (S_π₁ S_π₂ : Finset Site) (π₁ π₂ : Site → ℝ) (b c_star : ℝ),
          Disjoint S_π₁ S_π₂ ∧
          S_π₁ ⊆ closedCube z s ∧ S_π₂ ⊆ closedCube z s ∧
          (∀ x ∈ S_π₁, ‖scaled 1 (x - z)‖ ≤ (s : ℝ)) ∧
          (∀ x ∈ S_π₂, ‖scaled 1 (x - z)‖ ≤ (s : ℝ)) ∧
          (∀ x, 0 ≤ π₁ x ∧ 0 ≤ π₂ x) ∧
          (∀ x, x ∉ S_π₁ → π₁ x = 0) ∧ (∀ x, x ∉ S_π₂ → π₂ x = 0) ∧
          (∑ x ∈ S_π₁, π₁ x = 1) ∧ (∑ x ∈ S_π₂, π₂ x = 1) ∧
          (∀ x, π₁ x ≤ C_ope / (s : ℝ) ^ 3 ∧ π₂ x ≤ C_ope / (s : ℝ) ^ 3) ∧
          c_b * (criticalA s / heatedBondNorm (coupling β) (z, dir) (s : ℝ)) ≤ b ∧
          b ≤ C_b * (criticalA s / heatedBondNorm (coupling β) (z, dir) (s : ℝ)) ∧
          (let U := AppA1Local261GProof.ballSites z r ((r : ℝ) / 8)
           let Y : (Site → Bool) → ℝ := fun τ =>
             weightedSpin S_π₁ π₁ τ * weightedSpin S_π₂ π₂ τ
           ∀ τ : Site → Bool,
             |boxExpect β U (boundaryField β U (fun y => spin (τ y)))
               (fun σ => Y σ - b * edgeSpin (z, dir) σ) - c_star| ≤
               C_ope * b * heatedBondNorm (coupling β) (z, dir) ρ * ((s : ℝ) / ρ) ^ ω)

private lemma prediction_coupling_heated {β : ℝ} (hβ : criticalCoupling ≤ β) :
    IsHeated β (coupling β) := by
  refine ⟨fun x y => ?_, fun x y hxy => ?_, fun x y hxy => ?_⟩
  · have ha : Adjacent x y ↔ Adjacent y x := by
      unfold Adjacent
      rw [show (∑ i : Fin 3, |x i - y i|) = ∑ i : Fin 3, |y i - x i| from
        Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _]
    exact if_congr ha rfl rfl
  · simp [coupling, hxy]
  · simp [coupling, hxy, hβ]

private lemma prediction_coefficient_bounds {A d D K c C b : ℝ}
    (hA : 0 < A) (hd : 0 < d) (hK : 0 < K) (hc : 0 < c) (hC : 0 < C)
    (hD : d / K ≤ D ∧ D ≤ K * d) (hlo : c * (A / D) ≤ b) (hhi : b ≤ C * (A / D)) :
    c / K * (A / d) ≤ b ∧ b ≤ C * K * (A / d) := by
  constructor
  · calc
      c / K * (A / d) = c * (A / (K * d)) := by ring
      _ ≤ c * (A / D) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hA.le ((div_pos hd hK).trans_le hD.1) hD.2) hc.le
      _ ≤ b := hlo
  · calc
      b ≤ C * (A / D) := hhi
      _ ≤ C * (A / (d / K)) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hA.le (div_pos hd hK) hD.1) hC.le
      _ = C * K * (A / d) := by rw [div_div_eq_mul_div]; ring

private lemma prediction_error_bound {s r D d K C b ω M : ℝ}
    (hs : 0 ≤ s) (hr : 0 < r) (hd : 0 < d) (hC : 0 < C) (hb : 0 ≤ b)
    (hD : D ≤ K * d) (hM : C * K * (16 : ℝ) ^ ω ≤ M) :
    C * b * D * (s / (r / 16)) ^ ω ≤ M * b * d * (s / r) ^ ω := by
  have hscale : s / (r / 16) = 16 * (s / r) := by rw [div_div_eq_mul_div]; ring
  rw [hscale, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) (div_nonneg hs hr.le)]
  calc
    _ ≤ C * b * (K * d) * ((16 : ℝ) ^ ω * (s / r) ^ ω) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD (mul_nonneg hC.le hb))
        (by positivity)
    _ = C * K * (16 : ℝ) ^ ω * b * d * (s / r) ^ ω := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM hb) hd.le) (by positivity)

/-- Convert both heated norms using Part Eight Proposition 4.1 at N. The critical
ratio bound then compares the matching radius r/16 with r in Lemma A.7. -/
theorem heated_ope_of_prediction {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hraw : HeatedPrediction δ) : HotHeatedLatticeOPE δ := by
  obtain ⟨c₀, ω, C, c_b, C_b, L, hL, hc₀, hω, hC, hc_b, hC_b, hpred⟩ := hraw
  obtain ⟨_, W, _, hW, hpart₁⟩ := h.p261G_prop41.part_i
  obtain ⟨c₃, K, hc₃, hK, hpart₂⟩ := h.p261G_prop41.part_ii W hW
  obtain ⟨a, _, ha, _, hratio⟩ := h.critical.bondNorm_ratio 1 zero_lt_one
  let q := a * (16 : ℝ) ^ (-E - 1)
  have hq : 0 < q := mul_pos ha (Real.rpow_pos_of_pos (by norm_num) _)
  let M := max C (C * (K / q) * (16 : ℝ) ^ ω)
  have hCM : C ≤ M := le_max_left _ _
  refine ⟨min c₀ c₃, ω, M, c_b / K, C_b * K, 16 * L, by linarith only [hL],
    lt_min hc₀ hc₃, hω, hC.trans_le hCM, div_pos hc_b hK, mul_pos hC_b hK, ?_⟩
  have hN := h.upstream.firstExcess_atTop.eventually (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hpred, hpart₁, hpart₂, hN, self_mem_nhdsWithin] with
    β hp hWβ hDβ hNβ hβ
  intro N z dir s r hs hsr hr
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mp hNβ
  have hheated := prediction_coupling_heated (show criticalCoupling < β from hβ).le
  have hcomp := ((hDβ (coupling β) hheated).2 N hN₁ hWβ.2.1).1
  -- The stronger threshold puts both source scales in the comparison range.
  let ρ := (r : ℝ) / 16
  have hsL : ⌊L⌋₊ ≤ s := (Nat.floor_mono (show L ≤ 16 * L by linarith only [hL])).trans hs
  have hs₁ : (1 : ℝ) ≤ s := by
    exact_mod_cast ((Nat.one_le_floor_iff L).mpr (by linarith only [hL])).trans hsL
  have hLρ : L * (s : ℝ) ≤ ρ := by
    dsimp [ρ]
    linarith only [hsr]
  have hsρ : (s : ℝ) ≤ ρ :=
    (le_mul_of_one_le_left (Nat.cast_nonneg s) (by linarith only [hL] : 1 ≤ L)).trans hLρ
  have hρ₁ := hs₁.trans hsρ
  have hρr : ρ ≤ (r : ℝ) := by
    dsimp [ρ]
    linarith only [Nat.cast_nonneg (α := ℝ) r]
  have hρN : ρ ≤ c₃ * (N : ℝ) := hρr.trans (hr.trans
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg N)))
  have hr₀ : (r : ℝ) ≤ c₀ * (N : ℝ) := hr.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg N))
  obtain ⟨S₁, S₂, π₁, π₂, b, c, hdis, hS₁, hS₂, hball₁, hball₂, hπ, hsupp₁, hsupp₂,
    hsum₁, hsum₂, hdens, hlo, hhi, herr⟩ := hp z dir s r hsL hLρ hr₀
  have hds := h.critical.bondNorm_pos _ hs₁
  have hA := h.critical.criticalA_pos s
  have hb := prediction_coefficient_bounds hA hds hK hc_b hC_b
    (hcomp (z, dir) s hs₁ (hsρ.trans hρN)) hlo hhi
  refine ⟨S₁, S₂, π₁, π₂, b, c, hdis, hS₁, hS₂, hball₁, hball₂, hπ, hsupp₁, hsupp₂,
    hsum₁, hsum₂, ?_, hb.1, hb.2, ?_⟩
  · intro x
    have hdens' := div_le_div_of_nonneg_right hCM (by positivity : 0 ≤ (s : ℝ) ^ 3)
    exact ⟨(hdens x).1.trans hdens', (hdens x).2.trans hdens'⟩
  · have hbpos := (mul_pos (div_pos hc_b hK) (div_pos hA hds)).trans_le hb.1
    have hρpos := zero_lt_one.trans_le hρ₁
    have hdiv : (r : ℝ) / ρ = 16 := (div_eq_iff hρpos.ne').mpr (by dsimp [ρ]; ring)
    have hrat := (hratio ρ r hρ₁ hρr).1
    rw [hdiv] at hrat
    have hdρ : bondNorm ρ ≤ bondNorm r / q := by
      apply (le_div_iff₀ hq).mpr
      rw [mul_comm]
      exact (le_div_iff₀ (h.critical.bondNorm_pos ρ hρ₁)).mp hrat
    have hDρ : heatedBondNorm (coupling β) (z, dir) ρ ≤ K / q * bondNorm r := by
      calc
        _ ≤ K * bondNorm ρ := (hcomp (z, dir) ρ hρ₁ hρN).2
        _ ≤ K * (bondNorm r / q) := mul_le_mul_of_nonneg_left hdρ hK.le
        _ = _ := by ring
    intro U Y τ
    exact (herr τ).trans (prediction_error_bound (Nat.cast_nonneg s) (hρpos.trans_le hρr)
      (h.critical.bondNorm_pos _ (hρ₁.trans hρr)) hC hbpos.le hDρ (le_max_right _ _))

end IsingOrderedGap.AppAFull
