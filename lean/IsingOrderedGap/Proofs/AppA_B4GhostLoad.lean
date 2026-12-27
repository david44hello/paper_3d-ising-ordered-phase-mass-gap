-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_B4Family
public import IsingOrderedGap.Proofs.AppA_B4GhostMass
public import IsingOrderedGap.Proofs.AppA_B4Source
import all IsingOrderedGap.Proofs.AppA_JoiningTools

@[expose] public section

open scoped Classical
open Filter Topology

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppAFull

/-! Appendix A.1, B4. In the two-ghost family A.6 controls the available
mass of the first arm. Pin the near end of the second arm at scale m₀
and bound the pin at its exterior end by one. -/

private lemma ghost_sqrt_scale {A q H : ℝ} {m₀ r : ℕ}
    (hA : 0 < A) (hq : 0 ≤ q) (hq' : q < 3 / 2) (hr : 0 < criticalA r)
    (hratio : criticalA m₀ / criticalA r ≤ A * ((r : ℝ) / m₀) ^ q)
    (hH : 2 ≤ H) (hrm : (r : ℝ) / m₀ ≤ 2 * H) :
    √(criticalA m₀) ≤ (4 * √A) * H ^ 2 * √(criticalA r) := by
  have hp : ((r : ℝ) / m₀) ^ q ≤ (2 * H) ^ 4 := by
    refine (Real.rpow_le_rpow (by positivity) hrm hq).trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  refine ((div_le_iff₀ hr).mp (hratio.trans (mul_le_mul_of_nonneg_left hp hA.le))).trans_eq ?_
  simp only [mul_pow, Real.sq_sqrt hA.le, Real.sq_sqrt hr.le]
  ring

/-- The load in the two-ghost case at one temperature. The exterior
condition on the two marks is needed only when applying A.6. -/
def GhostLoadBound (β scale C : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]
    (F : FiniteGraph V) (rc : RandomCurrentModel F) (ι : Site → Option V)
    (z : Site) (C₂ r m₀ : ℕ) (H C₁ C_pairtail C_J1 : ℝ) (η : V → V → ℝ) (a b : V),
    60 ≤ C₂ → 20 ≤ r → ((C₂ * r : ℕ) : ℝ) ≤ scale →
    IsHomogeneousInCube F ι β z (C₂ * r) →
    1 ≤ m₀ → 200 * m₀ ≤ r → 2 ≤ H → (r : ℝ) / m₀ ≤ 2 * H →
    (∀ x y, 0 ≤ η x y) →
    (∀ x y, η x y ≠ 0 → Within ι z m₀ x ∧ Within ι z m₀ y) →
    0 ≤ C_pairtail → 0 ≤ C_J1 →
    F.pairMeasure (ghostMarginal η) (ghostMarginal η) ≤ C_J1 * H ^ C₁ * criticalA r →
    let p := AppAFull.signMatchProb F a b
    (∑ D : Finset V, if b ∉ D then
      compWeightMeasure rc (ghostMarginal η) (fun v => if v = a then 1 else 0) D else 0) ≤
        C_pairtail * p * (1 - p) * √(F.pairMeasure (ghostMarginal η) (ghostMarginal η)) →
    (∑ x, ∑ y, ∑ a', ∑ b', η x y * (if a' = a then 1 else 0) * (if b' = b then 1 else 0) *
      (available F x a' y b' * sources F (N₀ ι z m₀) (O₀ ι z r) y b')) ≤
      C * C_pairtail * √C_J1 * H ^ (C₁ / 2 + 2) * (p * (1 - p) * criticalA r)

/-- The constants are uniform in the temperature, marks, and exponents.
No normalization of the joint weight or strict bounds on p are needed. -/
theorem ghost_load_bound {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) :
    ∃ cstar C : ℝ, 0 < cstar ∧ 0 < C ∧
      ∀ᶠ β in 𝓝[>] criticalCoupling,
        GhostLoadBound β (cstar * (firstExcessScale β δ : ℝ)) C := by
  obtain ⟨p₀, hp₀, hpΔ⟩ :=
    exists_between (show (1 : ℝ) < 2 * Δ by linarith only [h.critical.delta_gt])
  obtain ⟨q, hΔq, hq⟩ :=
    exists_between (show 2 * Δ < 3 / 2 by linarith only [h.critical.delta_lt])
  obtain ⟨_, A, _, hA, _, hratio⟩ := h.critical.critical_pair_bounds p₀ q hp₀ hpΔ hΔq hq
  obtain ⟨cstar, B, hc, hB, hev⟩ := source_pin_bounds h
  let C := B * (4 * √A)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨cstar, C, hc, hC, ?_⟩
  filter_upwards [hev] with β hpin
  intro V _ _ _ F rc ι z C₂ r m₀ H C₁ C_pairtail C_J1 η a b hC₂ hr hscale hf
    hm hmr hH hrm hη hsupp htail hJ1 hpair p hA6
  have hAr := h.critical.criticalA_pos r
  have hHpos : 0 < H := by linarith
  have hsqrt := ghost_sqrt_scale hA (by linarith only [hp₀,hpΔ,hΔq]) hq hAr
    (hratio m₀ r hm (by omega)).2 hH hrm
  have hnear := (hpin F ι z C₂ r hC₂ hr hscale hf).1 m₀ hm hmr
  have hs (x y : V) (hxy : η x y ≠ 0) :
      sources F (N₀ ι z m₀) (O₀ ι z r) y b ≤ C * H ^ 2 * √(criticalA r) := by
    refine (mul_le_of_le_one_right (pin_nonneg F _ y)
      (pin_le_one F (Finset.univ \ O₀ ι z r) b)).trans ?_
    refine (hnear y (hsupp x y hxy).2).trans
      ((mul_le_mul_of_nonneg_left hsqrt (zero_le_one.trans hB)).trans_eq ?_)
    dsimp [C]
    ring
  refine (ghost_sources_le_of_A6 rc _ _ a b hη (by positivity) hs htail hJ1
    hHpos.le hpair hA6).trans_eq ?_
  rw [show IsingOrderedGap.signMatchProb F a b = p from rfl,
    Real.rpow_add hHpos, Real.rpow_two]
  conv_rhs => rw [← Real.sq_sqrt hAr.le]
  ring

/-! ### First marginal of the site weight in Theorem A.2 -/

variable {V : Type} [Fintype V] [DecidableEq V] {F : FiniteGraph V}

/-- The joint weight denoted by η_F in the two-ghost joining argument. -/
noncomputable abbrev ghostJoint (ι : Site → Option V) (Q : Finset Site)
    (η : Site → Site → ℝ) (u w : V) : ℝ :=
  ∑ x ∈ Q, ∑ y ∈ Q, if ι x = some u ∧ ι y = some w then η x y else 0

/-- Summing out the second label commutes with pushing the weight forward. -/
lemma ghostMarginal_ghostJoint (ι : Site → Option V) (Q : Finset Site)
    (η : Site → Site → ℝ) (vxOf : Site → V) (hι : ∀ q ∈ Q, ι q = some (vxOf q)) :
    ghostMarginal (ghostJoint ι Q η) = AppAFull.embeddedWeight ι Q (fun x => ∑ y ∈ Q, η x y) := by
  funext u
  unfold ghostMarginal ghostJoint AppAFull.embeddedWeight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  by_cases hx : ι x = some u
  · rw [ite_eq_left hx]
    exact Finset.sum_congr rfl fun y hy => by simp [hx, hι y hy]
  · simp [hx]

/-- The first conclusion of A.6 at the chosen marks, before the near
measure is specified. Only this part of the crossing estimate is used. -/
def GhostA6Mass (rc : RandomCurrentModel F) (ι : Site → Option V) (z : Site)
    (r : ℕ) (a b : V) (C_pairtail : ℝ) : Prop :=
  ∀ π : V → ℝ, (∀ v, 0 ≤ π v) → (∀ v, π v ≠ 0 → Within ι z (r / 20) v) →
    (∀ q ∈ closedCube z (2 * r), ι q ≠ some a ∧ ι q ≠ some b) →
    let p := AppAFull.signMatchProb F a b
    (∑ D : Finset V, if b ∉ D then
      compWeightMeasure rc π (fun v => if v = a then 1 else 0) D else 0) ≤
        C_pairtail * p * (1 - p) * √(F.pairMeasure π π)

/-- Use J1 for the first marginal's self-pair, then apply A.6 with
marks (a,b). The exterior hypothesis is in the order (b,a) of the
second-marginal estimate in the exclusion argument. -/
lemma ghost_first_marginal_inputs {Δ E : ℝ} (hcrit : CriticalTheoryInputs Δ E)
    (rc : RandomCurrentModel F) (ι : Site → Option V) (z : Site) (r : ℕ)
    (Q : Finset Site) (η : Site → Site → ℝ) (a b : V)
    {C_pairtail C_J1 H C₁ : ℝ} (vxOf : Site → V)
    (hι : ∀ q ∈ Q, ι q = some (vxOf q)) (hQ : Q ⊆ closedCube z (r / 20))
    (hη : ∀ x y, 0 ≤ η x y)
    (hη₁_Gc : let η₁ := fun x => ∑ y ∈ Q, η x y
              (∑ x ∈ Q, ∑ y ∈ Q, η₁ x * η₁ y * criticalPair x y) ≤ H ^ C₁ * criticalA r)
    (hJ1 : 0 ≤ C_J1)
    (hJ1_Gc : ∀ x ∈ closedCube z (20 * r), ∀ y ∈ closedCube z (20 * r),
      ∀ vx vy, ι x = some vx → ι y = some vy →
        F.pair vx vy ≤ C_J1 * criticalPair 0 (y - x))
    (hba_out : ∀ q ∈ closedCube z (2 * r), ι q ≠ some b ∧ ι q ≠ some a)
    (h6 : GhostA6Mass rc ι z r a b C_pairtail) :
    let π := ghostMarginal (ghostJoint ι Q η)
    let p := AppAFull.signMatchProb F a b
    F.pairMeasure π π ≤ C_J1 * H ^ C₁ * criticalA r ∧
    (∑ D : Finset V, if b ∉ D then
      compWeightMeasure rc π (fun v => if v = a then 1 else 0) D else 0) ≤
        C_pairtail * p * (1 - p) * √(F.pairMeasure π π) := by
  rw [ghostMarginal_ghostJoint ι Q η vxOf hι]
  let η₁ := fun x => ∑ y ∈ Q, η x y
  have hη₁ (x : Site) : 0 ≤ η₁ x := Finset.sum_nonneg fun y _ => hη x y
  have hQ20 := hQ.trans (AppA1Local261GProof.closedCube_mono z (by omega : r / 20 ≤ 20 * r))
  constructor
  · rw [(embeddedWeight_identities ι Q vxOf hι).2.2 F η₁ η₁, mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hη₁_Gc hJ1)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    have hxy := hJ1_Gc x (hQ20 hx) y (hQ20 hy) _ _ (hι x hx) (hι y hy)
    rw [← (criticalPair_eq_sub hcrit x y).2] at hxy
    exact (mul_le_mul_of_nonneg_left hxy (mul_nonneg (hη₁ x) (hη₁ y))).trans_eq (by ring)
  · refine h6 _ (AppAFull.embeddedWeight_nonneg ι Q η₁ (fun x _ => hη₁ x)) ?_
      (fun q hq => (hba_out q hq).symm)
    intro v hv
    by_contra hout
    apply hv
    exact Finset.sum_eq_zero fun x hx => ite_eq_right (fun he => hout ⟨x, hQ hx, he⟩)

/-- Specialization for the second joining call. The probability is in
the order of `hp_ba`, and the weight is definitionally the one in
`Family.visits_le`. Project the crossing bound at the opposite ordering
from the exclusion step, keeping the order on V local to the estimate.

    have hghost [LinearOrder V] :=
      hload.of_site_weight h.critical rc η a₀ b₀ hC₂_60 hr20 hC2r_load hHom
        hm hmr hϱ hH2 hrm hη_nn hη₁_Gc (zero_le_one.trans hC_pairtail)
        (zero_le_one.trans hC_J1) hJ1_Gc hba_out
        (fun π hn hs ho => (h6β F rc ι z C₂ r I_bands π a₀ b₀ hC₂_60 hr20
          hC2r_6 hHom hI_range_5 hI_sep hn hs ho).1)
    rw [hp_ba] at hghost
-/
theorem GhostLoadBound.of_site_weight {β scale C Δ E : ℝ}
    (hload : GhostLoadBound β scale C) (hcrit : CriticalTheoryInputs Δ E)
    (rc : RandomCurrentModel F) {ι : Site → Option V} {z : Site} {C₂ r m₀ ϱ : ℕ}
    {C_pairtail C_J1 H C₁ : ℝ} (η : Site → Site → ℝ) (a b : V)
    (hC₂ : 60 ≤ C₂) (hr : 20 ≤ r) (hscale : ((C₂ * r : ℕ) : ℝ) ≤ scale)
    (hf : IsHomogeneousInCube F ι β z (C₂ * r))
    (hm : 1 ≤ m₀) (hmr : 200 * m₀ ≤ r) (hϱ : ϱ ≤ m₀)
    (hH : 2 ≤ H) (hrm : (r : ℝ) / m₀ ≤ 2 * H)
    (hη : ∀ x y, 0 ≤ η x y)
    (hη₁_Gc : let Q := closedCube z ϱ
              let η₁ := fun x => ∑ y ∈ Q, η x y
              (∑ x ∈ Q, ∑ y ∈ Q, η₁ x * η₁ y * criticalPair x y) ≤ H ^ C₁ * criticalA r)
    (htail : 0 ≤ C_pairtail) (hJ1 : 0 ≤ C_J1)
    (hJ1_Gc : ∀ x ∈ closedCube z (20 * r), ∀ y ∈ closedCube z (20 * r),
      ∀ vx vy, ι x = some vx → ι y = some vy →
        F.pair vx vy ≤ C_J1 * criticalPair 0 (y - x))
    (hba_out : ∀ q ∈ closedCube z (2 * r), ι q ≠ some b ∧ ι q ≠ some a)
    (h6 : GhostA6Mass rc ι z r a b C_pairtail) :
    let η_F := ghostJoint ι (closedCube z ϱ) η
    let p := AppAFull.signMatchProb F b a
    ∀ [LinearOrder V],
      Family.load F (fun x y u v => η_F x y * (if u = a then 1 else 0) *
        (if v = b then 1 else 0)) (N₀ ι z m₀) (O₀ ι z r) ≤
        C * C_pairtail * √C_J1 * H ^ (C₁ / 2 + 2) * (p * (1 - p) * criticalA r) := by
  intro η_F p _
  let Q := closedCube z ϱ
  have h60 := Nat.mul_le_mul_right r hC₂
  have hι (q : Site) (hq : q ∈ Q) : ι q = some ((ι q).getD a) := by
    have he := hf.emb_some q (AppA1Local261GProof.closedCube_mono z (by omega) hq)
    cases hq' : ι q with
    | none => simp [hq'] at he
    | some v => rfl
  obtain ⟨hpair, hA6⟩ := ghost_first_marginal_inputs hcrit rc ι z r Q η a b
    (fun q => (ι q).getD a) hι (AppA1Local261GProof.closedCube_mono z (by omega))
    hη hη₁_Gc hJ1 hJ1_Gc hba_out h6
  have hp : AppAFull.signMatchProb F a b = p :=
    congrArg F.expect (funext fun σ => by cases σ a <;> cases σ b <;> rfl)
  rw [← hp]
  refine hload F rc ι z C₂ r m₀ H C₁ C_pairtail C_J1 η_F a b hC₂ hr hscale hf
    hm hmr hH hrm ?_ ?_ htail hJ1 hpair hA6
  · exact fun _ _ => Finset.sum_nonneg fun x _ =>
      Finset.sum_nonneg fun y _ => ite_nonneg (hη x y) le_rfl
  · intro u v huv
    by_contra hout
    apply huv
    have hsub := AppA1Local261GProof.closedCube_mono z hϱ
    exact Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy =>
      ite_eq_right fun he => hout ⟨⟨x, hsub hx, he.1⟩, ⟨y, hsub hy, he.2⟩⟩

end IsingOrderedGap.AppAB4
