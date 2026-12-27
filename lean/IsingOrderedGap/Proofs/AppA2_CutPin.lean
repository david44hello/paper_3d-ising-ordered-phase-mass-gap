-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.AppA2_CutSwitch
public import IsingOrderedGap.Proofs.AppA2_OneBand
import all IsingOrderedGap.Proofs.AppA_Full

/-! # Controlling the contribution from one pair of nearby grid sites -/

@[expose] public section

open scoped BigOperators

namespace IsingOrderedGap.AppA2OrderPropA14

private lemma pinned_spin_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) {S : Finset V} {g : V} (hg : g ∉ S) :
    0 ≤ J.condMeanOnConst S true (fun σ => spin (σ g)) := by
  have hb := AppAFull.abs_condMean_le_condMeanOnConst_true J S
    (fun v => if v = g then 1 else 0)
    (fun v => by split <;> norm_num)
    (fun v hv => if_neg (fun h : v = g => hg (h ▸ hv))) (fun _ => true)
  have hn := (abs_nonneg _).trans hb
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] using hn

set_option maxHeartbeats 600000 in
/-- Apply the pin estimate, the one-band exponential tail and switching before
passing to the infinite-volume three-spin covariance. -/
theorem cut_pin_pair_bound {V : Type} [Fintype V] [DecidableEq V]
    {F : FiniteGraph V} (rc : RandomCurrentModel F) (ι : Site → Option V)
    (g : V) (α γ : V → ℝ) (z : Site) (s : ℕ) (Pr : Finset V → ℝ)
    {m P C K ν₀ Ct Cd H : ℝ}
    (hA : 0 < criticalA s) (hm : 0 < m) (hP : 1 ≤ P) (hC : 1 ≤ C)
    (hCt : 1 ≤ Ct) (hCd : 0 < Cd) (hK : 1 ≤ K)
    (hH : 0 < H) (hlog : 1 ≤ Real.log H)
    (hα : ∀ x, 0 ≤ α x) (hγ : ∀ y, 0 ≤ γ y)
    (hαα : F.pairMeasure α α ≤ (Cd + 4) * criticalA s)
    (hγγ : F.pairMeasure γ γ ≤ (Cd + 4) * criticalA s)
    (hνsum : ∑ v, embeddedUniform ι (bandSet z s) v = 1)
    (hνg : embeddedUniform ι (bandSet z s) g = 0)
    (hpair : ∀ v, embeddedUniform ι (bandSet z s) v ≠ 0 → F.pair g v ≤ 2 * m)
    (hg : g ∉ embeddedFinset ι (closedCube z s))
    (hPr : ∀ D, 0 ≤ Pr D ∧ Pr D ≤ 1 ∧
      Pr D ≤ ((F.deleteVertices D).condMeanOnConst (embeddedFinset ι (closedCube z s))
        true (fun σ => spin (σ g))) ^ 2)
    (hpin : ∀ J : FiniteGraph V, J.IsSubgraph F →
      J.condMeanOnConst (embeddedFinset ι (closedCube z s)) true (fun σ => spin (σ g)) ≤
        C * (bandLoss F J ι z s ν₀) ^ P *
          J.pairMeasure (fun v => if v = g then 1 else 0) (embeddedUniform ι (bandSet z s)) /
            √(criticalA s))
    (htail :
      (∑ D : Finset V, if K * Real.log H < bandLoss F (F.deleteVertices D) ι z s ν₀
        then compWeightMeasure rc α γ D else 0) ≤
        Ct * H ^ (-(200 : ℝ)) * √(F.pairMeasure α α * F.pairMeasure γ γ)) :
    (∑ D : Finset V, compWeightMeasure rc α γ D * Pr D) ≤
      Ct * H ^ (-(200 : ℝ)) * ((Cd + 4) * criticalA s) +
      C ^ 2 * ((K * Real.log H) ^ P) ^ 2 * (2 * m) / criticalA s *
        (∑ x : V, ∑ y : V, ∑ v : V, α x * γ y * embeddedUniform ι (bandSet z s) v *
          F.cov (fun σ => spin (σ x) * spin (σ g)) (fun σ => spin (σ y) * spin (σ v))) := by
  have hdel (D : Finset V) : (F.deleteVertices D).IsSubgraph F :=
    AppAFull.deleteVertices_isSubgraph F D
  have hpm (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) : 0 ≤ F.pairMeasure w w :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (mul_nonneg (hw x) (hw y))
        (by rw [← rc.compWeight_sum_eq_pair x y]
            exact Finset.sum_nonneg fun D _ => rc.compWeight_nonneg x y D)
  have hsqrt : √(F.pairMeasure α α * F.pairMeasure γ γ) ≤ (Cd + 4) * criticalA s := by
    refine (Real.sqrt_le_sqrt (mul_le_mul hαα hγγ (hpm γ hγ) (by positivity))).trans_eq ?_
    exact Real.sqrt_mul_self (by positivity)
  refine (compWeightMeasure_pin_le_tail_add_cov rc g α γ (embeddedUniform ι (bandSet z s))
    (fun D => bandLoss F (F.deleteVertices D) ι z s ν₀) Pr hA hm hP hC hα hγ
    (AppAFull.embeddedUniform_nonneg ι (bandSet z s)) hνsum hνg hpair
    (fun D => zero_le_one.trans (AppAFull.bandLoss_ge_one F _ (hdel D) ι z s ν₀ hA))
    (fun D => (hPr D).2.1)
    (fun D => (hPr D).2.2.trans
      (pow_le_pow_left₀ (pinned_spin_nonneg _ hg) (hpin _ (hdel D)) 2))
    (K * Real.log H) (one_le_mul_of_one_le_of_one_le hK hlog)).trans ?_
  exact add_le_add (htail.trans (mul_le_mul_of_nonneg_left hsqrt
    (mul_nonneg (zero_le_one.trans hCt) (Real.rpow_nonneg hH.le _)))) le_rfl

end IsingOrderedGap.AppA2OrderPropA14
