-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_CapacityChain
public import IsingOrderedGap.Proofs.AppB_B10Stack
public import IsingOrderedGap.Proofs.AppA_A3Pass
import all IsingOrderedGap.Proofs.AppA_A3BandCut
import all IsingOrderedGap.Proofs.AppB_Full

/-!
# Appendix B.2 — Potential on a nonoffending band

LowTemp, lines 3447–3482. We count directly in cubes about the viewer,
starting at the largest power of two below or equal to the band radius.
The allowed multiple of the local volume unit grows linearly in depth.
-/

@[expose] public section

open scoped Classical
open Filter Topology

namespace IsingOrderedGap.AppBB10

open AppBFull AppAFull

namespace Stack

variable {M k K : ℕ} (s : Stack M k K)

/-- The count at each dyadic depth is tested at every viewer in the band. -/
def Nonoffending (A L : ℝ) (C : Finset Site) (j : Band k K) : Prop :=
  ∀ d : ℕ, d ≤ Nat.log 2 (s.radius j) → ∀ z ∈ s.band j,
    let b : ℕ := 2 ^ (Nat.log 2 (s.radius j) - d)
    ((C ∩ s.band j ∩ closedCube z (24 * b)).card : ℝ) ≤
      (A + L * d) * ((b : ℝ) ^ 3 * criticalA b)

end Stack

/-! ### Pair and power comparisons -/

/-- For the pair upper bound it suffices that the *lower* scale b be
at most the excess radius. The upper scale may exceed that radius. -/
private theorem potential_estimates {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) :
    ∃ G D p : ℝ, 0 < G ∧ 0 < D ∧ p < 3 / 2 ∧
      (∀ b v : ℕ, 1 ≤ b → b ≤ v →
        criticalA b ≤ D * ((v : ℝ) / b) ^ p * criticalA v) ∧
      ∀ᶠ β in 𝓝[>] criticalCoupling, ∀ {M k K : ℕ} (s : Stack M k K), s.β = β →
        ∀ (z w : cube M) (b : ℕ), 1 ≤ b → b ≤ firstExcessScale β δ →
          (b = 1 ∨ b ≤ supDist w.val z.val) → s.F.pair z w ≤ G * criticalA b := by
  obtain ⟨q, hq, hq'⟩ := exists_between (show 1 < 2 * Δ by linarith only [h.critical.delta_gt])
  obtain ⟨p, hp, hp'⟩ := exists_between (show 2 * Δ < 3 / 2 by linarith only [h.critical.delta_lt])
  obtain ⟨c, D, hc, hD, _, hratio⟩ := h.critical.critical_pair_bounds q p hq hq' hp hp'
  obtain ⟨_, P, _, hP, hpair⟩ := h.upstream.pair_near_critical
  have hA := h.critical.criticalA_pos
  refine ⟨max (1 / criticalA 1) (P / c), D, p,
    lt_of_lt_of_le (by positivity) (le_max_right _ _), hD, hp', ?_, ?_⟩
  · exact fun b v hb hbv => (div_le_iff₀ (hA v)).mp (hratio b v hb hbv).2
  filter_upwards [self_mem_nhdsWithin, h.upstream.free_state_exists, h.upstream.pair_eq_free,
    h.upstream.plus_trans_inv, hpair] with β hβ hlim hfree htrans hnear
  intro M k K s hs z w b hb hbN hdist
  have hβ₀ : 0 ≤ β := criticalCoupling_nonneg.trans (le_of_lt hβ)
  by_cases hw : w.val = z.val
  · have hwz : w = z := Subtype.ext hw
    subst w
    have hb1 : b = 1 := by
      rw [show supDist z.val z.val = 0 by simp [supDist, supNorm]] at hdist
      omega
    rw [fg_pair_self, hb1]
    exact (div_le_iff₀ (hA 1)).mp (le_max_left _ _)
  have hJ : ∀ a b : cube M, s.F.J a b = coupling β a.val b.val := by
    subst β
    exact boxSubFiniteGraph_J_eq_coupling hβ₀ M
  rw [abstract_pair_eq_boxExpect _ _ hJ]
  refine (freeBox_le_plusPair_le_plusBox hβ₀ hlim hfree _ z.property w.property).1.trans ?_
  rw [← (htrans z.val w.val (-z.val)).1, add_neg_cancel, ← sub_eq_add_neg]
  refine (hnear _ (sub_ne_zero.mpr hw)).2.trans ?_
  let r := min (supDist w.val z.val) (firstExcessScale β δ)
  have hbr : b ≤ r := by
    have hn := supDist_pos_of_ne_bc hw
    exact le_min (by omega) hbN
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hbase : 1 ≤ (r : ℝ) / b := (one_le_div hb').mpr (Nat.cast_le.mpr hbr)
  have hpow := Real.one_le_rpow hbase (zero_le_one.trans hq.le)
  have hcr : c * criticalA r ≤ criticalA b :=
    (le_div_iff₀ (hA r)).mp ((le_mul_of_one_le_right hc.le hpow).trans (hratio b r hb hbr).1)
  calc
    P * criticalA r = P / c * (c * criticalA r) := by field_simp
    _ ≤ max (1 / criticalA 1) (P / c) * criticalA b :=
      mul_le_mul (le_max_right _ _) hcr (mul_nonneg hc.le (hA r).le)
        ((div_nonneg hP.le hc.le).trans (le_max_right _ _))

/-- The dyadic rounding only helps the decay, since 2^d b ≤ v. -/
private lemma dyadic_scale {D p : ℝ} (hp : p < 3 / 2)
    (hA : ∀ r, 0 < criticalA r)
    (hscale : ∀ b v : ℕ, 1 ≤ b → b ≤ v →
      criticalA b ≤ D * ((v : ℝ) / b) ^ p * criticalA v)
    {v b d : ℕ} (hb : 1 ≤ b) (hdv : 2 ^ d * b ≤ v) :
    (b : ℝ) ^ 3 * criticalA b ^ 2 ≤
      D ^ 2 * ((2 : ℝ) ^ (2 * p - 3)) ^ d * ((v : ℝ) ^ 3 * criticalA v ^ 2) := by
  have hbv : b ≤ v := (Nat.le_mul_of_pos_left b (by positivity)).trans hdv
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hv' : 0 < (v : ℝ) := Nat.cast_pos.mpr (hb.trans hbv)
  let R := (v : ℝ) / b
  have hR : 0 < R := div_pos hv' hb'
  have hlow : (2 : ℝ) ^ d ≤ R := (le_div_iff₀ hb').mpr (by exact_mod_cast hdv)
  have hdec : R ^ (2 * p - 3) ≤ ((2 : ℝ) ^ (2 * p - 3)) ^ d := by
    rw [Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by linarith only [hp])
  have heq : R ^ (2 * p - 3) = (R ^ p) ^ 2 / R ^ 3 := by
    rw [Real.rpow_sub hR, Real.rpow_ofNat, mul_comm (2 : ℝ) p,
      Real.rpow_mul hR.le, Real.rpow_two]
  calc
    _ ≤ (b : ℝ) ^ 3 * (D * R ^ p * criticalA v) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hA b).le (hscale b v hb hbv) 2)
        (by positivity)
    _ = D ^ 2 * R ^ (2 * p - 3) * ((v : ℝ) ^ 3 * criticalA v ^ 2) := by
      rw [heq]
      dsimp [R]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdec (sq_nonneg D))
      (by positivity)

/-- Sum the linear count allowance against the geometric decay. -/
private lemma depth_sum {A L p : ℝ} (hA : 0 < A) (hL : 0 < L) (hp : p < 3 / 2) :
    ∃ S : ℝ, 0 < S ∧ ∀ n : ℕ,
      (∑ d ∈ Finset.range n, (A + L * d) * ((2 : ℝ) ^ (2 * p - 3)) ^ d) ≤ S := by
  let q := (2 : ℝ) ^ (2 * p - 3)
  have hq : 0 < q := by unfold q; positivity
  have hq' : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hp])
  have hlin : Summable (fun d : ℕ => (d : ℝ) * q ^ d) := by
    have hn : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hq]
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have hf : Summable (fun d : ℕ => (A + L * d) * q ^ d) := by
    simpa only [add_mul, mul_assoc] using
      ((summable_geometric_of_lt_one hq.le hq').mul_left A).add (hlin.mul_left L)
  refine ⟨∑' d : ℕ, (A + L * d) * q ^ d, ?_,
    fun n => hf.sum_le_tsum (Finset.range n) (fun _ _ => by positivity)⟩
  exact lt_of_lt_of_le (by simpa using hA)
    (hf.sum_le_tsum {0} (fun _ _ => by positivity))

/-! ### Dyadic shells -/

/-- The last shell contains all distances through 24, including zero. -/
private def InShell (b t : ℕ) : Prop :=
  t ≤ 24 * b ∧ (b = 1 ∨ 12 * b < t)

private lemma shell_cover (m t : ℕ) (ht : t ≤ 24 * 2 ^ m) :
    ∃ d ≤ m, InShell (2 ^ (m - d)) t := by
  induction m with
  | zero => exact ⟨0, le_rfl, ht, Or.inl rfl⟩
  | succ m ih =>
    by_cases h : t ≤ 24 * 2 ^ m
    · obtain ⟨d, hd, hd'⟩ := ih h
      exact ⟨d + 1, Nat.succ_le_succ hd, by simpa only [Nat.succ_sub_succ_eq_sub] using hd'⟩
    · refine ⟨0, Nat.zero_le _, ht, Or.inr ?_⟩
      rw [Nat.sub_zero, pow_succ]
      omega

/-- Sum the pointwise majorants over shells. Only the majorants need a
sign condition, since each point can use a single covering depth. -/
private lemma shell_sum {ι : Type*} (R : Finset ι) (t : ι → ℕ) (m : ℕ)
    (f : ι → ℝ) (g : ℕ → ℝ)
    (hcover : ∀ w ∈ R, t w ≤ 24 * 2 ^ m) (hg : ∀ b, 0 ≤ g b)
    (hf : ∀ w ∈ R, ∀ d ≤ m, InShell (2 ^ (m - d)) (t w) → f w ≤ g (2 ^ (m - d))) :
    ∑ w ∈ R, f w ≤ ∑ d ∈ Finset.range (m + 1),
      ((R.filter fun w => InShell (2 ^ (m - d)) (t w)).card : ℝ) * g (2 ^ (m - d)) := by
  calc
    _ ≤ ∑ w ∈ R, ∑ d ∈ Finset.range (m + 1),
          if InShell (2 ^ (m - d)) (t w) then g (2 ^ (m - d)) else 0 := by
      refine Finset.sum_le_sum fun w hw => ?_
      obtain ⟨d, hd, hsh⟩ := shell_cover m (t w) (hcover w hw)
      refine le_trans ?_ (Finset.single_le_sum (f := fun i =>
        if InShell (2 ^ (m - i)) (t w) then g (2 ^ (m - i)) else 0)
        (fun _ _ => ite_nonneg (hg _) le_rfl)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hd)))
      rw [ite_eq_left hsh]
      exact hf w hw d hd hsh
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

namespace Stack

variable {M k K : ℕ} (s : Stack M k K)

private lemma band_covered {j : Band k K} {z w : Site} (hz : z ∈ s.band j)
    (hw : w ∈ s.band j) :
    supDist w z ≤ 24 * 2 ^ Nat.log 2 (s.radius j) := by
  have hbound : ∀ u ∈ s.band j, supDist u (s.y j.1) ≤ 6 * s.radius j :=
    fun u hu => (AppBFull.mem_closedCube_iff_supDist _ _ _).mp (Finset.mem_sdiff.mp hu).1
  have ht := supDist_triangle w (s.y j.1) z
  rw [supDist_comm (s.y j.1) z] at ht
  have hlog := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (s.radius j)
  rw [pow_succ] at hlog
  have hw' := hbound w hw
  have hz' := hbound z hz
  omega

/-- Count a shell of vertices of the finite graph by forgetting their box
membership proofs and using the count in the whole cube about z. -/
private lemma shell_count {A L : ℝ} {C : Finset Site} {j : Band k K}
    (hn : s.Nonoffending A L C j) {z : cube M} (hz : z.val ∈ s.band j)
    {d : ℕ} (hd : d ≤ Nat.log 2 (s.radius j)) :
    let b : ℕ := 2 ^ (Nat.log 2 (s.radius j) - d)
    let R := Finset.univ.filter fun w : cube M => w.val ∈ C ∩ s.band j
    ((R.filter fun w => InShell b (supDist w.val z.val)).card : ℝ) ≤
      (A + L * d) * ((b : ℝ) ^ 3 * criticalA b) := by
  intro b R
  refine le_trans (Nat.cast_le.mpr ?_) (hn d hd z.val hz)
  refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro w hw
  obtain ⟨hwR, hsh⟩ := Finset.mem_filter.mp hw
  exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hwR).2,
    (AppBFull.mem_closedCube_iff_supDist _ _ _).mpr hsh.1⟩

private lemma dyadic_le {v d : ℕ} (hv : 1 ≤ v) (hd : d ≤ Nat.log 2 v) :
    2 ^ d * 2 ^ (Nat.log 2 v - d) ≤ v := by
  rw [← pow_add, Nat.add_sub_of_le hd]
  exact Nat.pow_log_le_self 2 (Nat.ne_of_gt hv)

/-- The potential estimate holds row by row, including viewers outside
the component. The bound is uniform up to the full first-excess scale. -/
theorem nonoffending_row {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (A L : ℝ) (hA : 0 < A) (hL : 0 < L) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ β in 𝓝[>] criticalCoupling,
      ∀ {M k K : ℕ} (s : Stack M k K), s.β = β →
        ∀ (j : Band k K) (C : Finset Site), 1 ≤ s.radius j →
          s.radius j ≤ firstExcessScale β δ → s.Nonoffending A L C j →
          ∀ z : cube M, z.val ∈ s.band j →
            (∑ w ∈ Finset.univ.filter (fun w : cube M => w.val ∈ C ∩ s.band j),
              s.F.pair z w) ≤ H * (criticalA (s.radius j) * s.U j) := by
  obtain ⟨G, D, p, hG, hD, hp, hscale, hpair⟩ := potential_estimates h
  obtain ⟨S, hS, hsum⟩ := depth_sum hA hL hp
  refine ⟨S * (G * D ^ 2), by positivity, ?_⟩
  filter_upwards [hpair] with β hβ
  intro M k K s hs j C hv hvN hn z hz
  let R := Finset.univ.filter fun w : cube M => w.val ∈ C ∩ s.band j
  let m := Nat.log 2 (s.radius j)
  let Bv := (s.radius j : ℝ) ^ 3 * criticalA (s.radius j) ^ 2
  have hcrit := h.critical.criticalA_pos
  have hcover : ∀ w ∈ R, supDist w.val z.val ≤ 24 * 2 ^ m := by
    intro w hw
    exact s.band_covered hz (Finset.mem_inter.mp (Finset.mem_filter.mp hw).2).2
  have hg : ∀ b, 0 ≤ G * criticalA b := fun b => mul_nonneg hG.le (hcrit b).le
  have hmajor (w : cube M) (d : ℕ) (hd : d ≤ m)
      (hsh : InShell (2 ^ (m - d)) (supDist w.val z.val)) :
      s.F.pair z w ≤ G * criticalA (2 ^ (m - d)) := by
    have hbv : 2 ^ (m - d) ≤ s.radius j :=
      (Nat.le_mul_of_pos_left _ (by positivity)).trans (dyadic_le hv hd)
    exact hβ s hs z w _ (show 0 < 2 ^ (m - d) by positivity) (hbv.trans hvN)
      (hsh.2.imp_right fun hdist => by omega)
  refine (shell_sum R (fun w => supDist w.val z.val) m (s.F.pair z)
    (fun b => G * criticalA b) hcover hg (fun w _ => hmajor w)).trans ?_
  calc
    _ ≤ ∑ d ∈ Finset.range (m + 1),
        ((A + L * d) * ((2 : ℝ) ^ (2 * p - 3)) ^ d) * (G * D ^ 2 * Bv) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hd' : d ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
      let b : ℕ := 2 ^ (m - d)
      have hb : 0 < b := by unfold b; positivity
      have hdec := dyadic_scale hp hcrit hscale hb (dyadic_le hv hd')
      refine (mul_le_mul_of_nonneg_right (s.shell_count hn hz hd') (hg b)).trans ?_
      calc
        _ = (A + L * d) * G * ((b : ℝ) ^ 3 * criticalA b ^ 2) := by
          change (A + L * d) * ((b : ℝ) ^ 3 * criticalA b) * (G * criticalA b) = _
          ring
        _ ≤ (A + L * d) * G * (D ^ 2 * ((2 : ℝ) ^ (2 * p - 3)) ^ d * Bv) :=
          mul_le_mul_of_nonneg_left hdec (by positivity)
        _ = _ := by ring
    _ ≤ S * (G * D ^ 2 * Bv) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hsum _) (by unfold Bv; positivity)
    _ = _ := by unfold Bv U; ring

/-- Expand both indicator weights and sum a uniform bound on the rows. -/
private lemma energy_of_rows (R : Finset Site) (hR : R ⊆ cube M) (B : ℝ)
    (hrow : ∀ z : cube M, z.val ∈ R →
      (∑ w ∈ Finset.univ.filter (fun w : cube M => w.val ∈ R), s.F.pair z w) ≤ B) :
    s.energy R ≤ (R.card : ℝ) * B := by
  let T := Finset.univ.filter fun w : cube M => w.val ∈ R
  have hcard : T.card = R.card := by
    refine Finset.card_bij (fun w _ => w.val) (fun _ hw => (Finset.mem_filter.mp hw).2)
      (fun _ _ _ _ he => Subtype.ext he) ?_
    exact fun w hw => ⟨⟨w, hR hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
  calc
    s.energy R = ∑ z ∈ T, ∑ w ∈ T, s.F.pair z w := by
      simp only [energy, FiniteGraph.pairMeasure, T, Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : z.val ∈ R <;> simp [hz, ite_mul]
    _ ≤ ∑ _z ∈ T, B := Finset.sum_le_sum fun z hz => hrow z (Finset.mem_filter.mp hz).2
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]

/-- Deterministic potential bound for a nonoffending band of the stack.
The constants are uniform in the box, the marks and the component. -/
theorem nonoffending_energy {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (A L : ℝ) (hA : 0 < A) (hL : 0 < L) :
    ∃ cstar H : ℝ, 0 < cstar ∧ 0 < H ∧ ∀ᶠ β in 𝓝[>] criticalCoupling,
      ∀ {M k K : ℕ} (s : Stack M k K), s.β = β →
        ∀ (j : Band k K) (C : Finset Site), 1 ≤ s.radius j →
          (s.radius j : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ) →
          s.band j ⊆ cube M → s.Nonoffending A L C j →
          s.energy (C ∩ s.band j) ≤ ((C ∩ s.band j).card : ℝ) * H *
            (criticalA (s.radius j) * s.U j) := by
  obtain ⟨H, hH, hrow⟩ := nonoffending_row h A L hA hL
  refine ⟨1, H, zero_lt_one, hH, ?_⟩
  filter_upwards [hrow] with β hβ
  intro M k K s hs j C hv hvN hbox hn
  rw [one_mul] at hvN
  rw [mul_assoc]
  apply s.energy_of_rows _ (Finset.inter_subset_right.trans hbox)
  exact fun z hz => hβ s hs j C hv (Nat.cast_le.mp hvN) hn z (Finset.mem_inter.mp hz).2

end Stack

end IsingOrderedGap.AppBB10
