-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Dist

@[expose] public section

open Filter
open scoped Classical

namespace IsingOrderedGap.AppAB4

/-! The four bands of a joining window and its two tube widths.
The offsets depend only on the confinement factor. Once the traffic
bound supplies a budget for this span, we fix the first width. The
second subdivision is free until the survival estimate is applied. -/

def windowScale (m₀ j : ℕ) : ℕ := (2 ^ 18) ^ j * m₀

lemma windowScale_add (m₀ i k : ℕ) :
    windowScale m₀ (i + k) = (2 ^ 18) ^ k * windowScale m₀ i := by
  rw [windowScale, windowScale, add_comm i k, pow_add, mul_assoc]

lemma windowScale_succ (m₀ i : ℕ) :
    windowScale m₀ (i + 1) = 2 ^ 18 * windowScale m₀ i := by
  rw [windowScale_add, pow_one]

lemma windowScale_mono (m₀ : ℕ) : Monotone (windowScale m₀) :=
  fun _ _ hij => Nat.mul_le_mul_right m₀ (Nat.pow_le_pow_right (by decide) hij)

private lemma windowScale_gap (m₀ : ℕ) {i j : ℕ} (hij : i < j) :
    16 * windowScale m₀ i ≤ windowScale m₀ j := by
  refine le_trans ?_ (windowScale_mono m₀ (show i + 1 ≤ j from hij))
  rw [windowScale_succ]
  exact Nat.mul_le_mul_right _ (by decide)

/-- The last band of the earlier window and the first band of the later
one are separated on each residue class modulo `d + 1`. -/
theorem window_separated (m₀ : ℕ) {i j d : ℕ} (hij : i < j)
    (hd : d + 1 ≤ Nat.dist i j) :
    16 * windowScale m₀ (i + 1 + d) ≤ windowScale m₀ (j + 1) := by
  rw [Nat.dist_eq_sub_of_le hij.le] at hd
  exact windowScale_gap m₀ (by omega)

structure WindowOffsets (L l d : ℕ) : Prop where
  ratio : 30 ≤ L
  one_le : 1 ≤ l
  span : 2 * l + 1 ≤ d
  side : 8 * L ≤ (2 ^ 18) ^ l
  middle : 16 * L * L ≤ (2 ^ 18) ^ (d - 2 * l)

/-- Choose the side gaps and the middle gap before choosing the traffic budget. -/
theorem exists_window_offsets {L : ℕ} (hL : 30 ≤ L) :
    ∃ l d : ℕ, WindowOffsets L l d := by
  let l := Nat.log (2 ^ 18) (8 * L) + 1
  let k := Nat.log (2 ^ 18) (16 * L * L) + 1
  refine ⟨l, 2 * l + k, hL, Nat.succ_pos _, Nat.add_le_add_left (Nat.succ_pos _) _, ?_, ?_⟩
  · exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2 ^ 18) (8 * L)).le
  · rw [Nat.add_sub_cancel_left]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2 ^ 18) (16 * L * L)).le

/-- Bounds for the four radii, with middle separating radius `L * n`. -/
structure WindowBounds (L m₀ A m n N R : ℕ) : Prop where
  base : 4 * m₀ ≤ m
  positive : 1 ≤ m
  inner : 16 * m ≤ n
  n_le_N : n ≤ N
  outer : 16 * N ≤ R
  inner_gap : L * m ≤ n
  outer_gap : 8 * N ≤ R / L
  mid_gap : 16 * (L * n) ≤ N / L
  mid_lt : L * n < 8 * (L * n)
  N_le_R : N ≤ R
  scale : R = A * m

variable {L l d m₀ A m n N R : ℕ}

lemma WindowBounds.base_le_m (h : WindowBounds L m₀ A m n N R) : m₀ ≤ m :=
  (Nat.le_mul_of_pos_left m₀ (by decide : 0 < 4)).trans h.base

lemma WindowBounds.L_le_m (h : WindowBounds L m₀ A m n N R) (h₀ : L ≤ m₀) : L ≤ m :=
  h₀.trans h.base_le_m

lemma WindowBounds.m_le_R (h : WindowBounds L m₀ A m n N R) : m ≤ R :=
  (Nat.le_mul_of_pos_left m (by decide : 0 < 16)).trans
    (h.inner.trans (h.n_le_N.trans h.N_le_R))

theorem WindowOffsets.bounds (h : WindowOffsets L l d) (hm₀ : 1 ≤ m₀) (i : ℕ) :
    WindowBounds L m₀ ((2 ^ 18) ^ d) (windowScale m₀ (i + 1))
      (windowScale m₀ (i + 1 + l)) (windowScale m₀ (i + 1 + d - l))
      (windowScale m₀ (i + 1 + d)) := by
  have hl := h.one_le
  have hd := h.span
  have hL := h.ratio
  have hLp : 0 < L := by omega
  have hbase : 16 * m₀ ≤ windowScale m₀ (i + 1) := by
    simpa only [windowScale, pow_zero, one_mul] using
      windowScale_gap m₀ (Nat.succ_pos i)
  have hmn := windowScale_gap m₀ (show i + 1 < i + 1 + l by omega)
  have hNR := windowScale_gap m₀ (show i + 1 + d - l < i + 1 + d by omega)
  have hside (j : ℕ) : 8 * L * windowScale m₀ j ≤ windowScale m₀ (j + l) := by
    rw [windowScale_add]
    exact Nat.mul_le_mul_right _ h.side
  refine ⟨by omega, by omega, hmn, windowScale_mono m₀ (by omega), hNR,
    ?_, ?_, ?_, ?_, by omega, windowScale_add _ _ _⟩
  · exact (Nat.mul_le_mul_right _ (by omega : L ≤ 8 * L)).trans (hside _)
  · apply (Nat.le_div_iff_mul_le hLp).mpr
    rw [mul_right_comm]
    simpa only [Nat.sub_add_cancel (by omega : l ≤ i + 1 + d)] using hside (i + 1 + d - l)
  · apply (Nat.le_div_iff_mul_le hLp).mpr
    calc
      _ = 16 * L * L * windowScale m₀ (i + 1 + l) := by ac_rfl
      _ ≤ (2 ^ 18) ^ (d - 2 * l) * windowScale m₀ (i + 1 + l) :=
        Nat.mul_le_mul_right _ h.middle
      _ = _ := by rw [← windowScale_add, show i + 1 + l + (d - 2 * l) = i + 1 + d - l by omega]
  · have : 0 < L * windowScale m₀ (i + 1 + l) := Nat.mul_pos hLp (by omega)
    omega

variable {q C p : ℝ} {t T : ℕ}

/-- The same divisor pays for every cover of the allowed size, at every
scale. The patch radius is twice the integer tube width. -/
structure WindowWidth (A t : ℕ) (q C p : ℝ) : Prop where
  five_le : 5 ≤ t
  price : ∀ {m k : ℕ}, t ≤ m → k ≤ 6 * (16 * (2 * t * A) + 1) + 2 →
    (k : ℝ) * (C * (((2 * (m / t) : ℕ) : ℝ) / m) ^ p) ≤ q

/-- The cover has at most `(192 * A + 8) * t` patches and the relative
patch radius is at most `2 / t`. The remaining power `t ^ (p - 1)` grows
without bound, so this choice can be made after fixing `A` and `q`. -/
theorem exists_window_width (A : ℕ) (hq : 0 < q) (hC : 0 < C) (hp : 1 < p) :
    ∃ t : ℕ, WindowWidth A t q C p := by
  let K : ℝ := 192 * A + 8
  have hlim : Tendsto (fun t : ℕ => (t : ℝ) ^ (p - 1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hp)).comp tendsto_natCast_atTop_atTop
  obtain ⟨t, ht, htq⟩ := ((eventually_ge_atTop (5 : ℕ)).and
    (hlim.eventually (eventually_ge_atTop (K * (C * 2 ^ p) / q)))).exists
  refine ⟨t, ht, ?_⟩
  intro m k hm hk
  have ht' : (5 : ℝ) ≤ t := by exact_mod_cast ht
  have htp : 0 < (t : ℝ) := by linarith only [ht']
  have hmp := htp.trans_le (Nat.cast_le.mpr hm)
  have hk' : (k : ℝ) ≤ K * t := by
    have h := (Nat.cast_le (α := ℝ)).mpr hk
    push_cast at h
    unfold K
    linarith only [h, ht']
  have hratio : ((2 * (m / t) : ℕ) : ℝ) / m ≤ 2 / (t : ℝ) := by
    rw [div_le_div_iff₀ hmp htp]
    have h : 2 * (m / t) * t ≤ 2 * m := by
      rw [mul_assoc, mul_comm (m / t)]
      exact Nat.mul_le_mul_left 2 (Nat.mul_div_le m t)
    exact_mod_cast h
  calc
    _ ≤ K * t * (C * (2 / (t : ℝ)) ^ p) :=
      mul_le_mul hk' (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hratio (zero_le_one.trans hp.le)) hC.le)
        (by positivity) ((Nat.cast_nonneg k).trans hk')
    _ = K * (C * 2 ^ p) / (t : ℝ) ^ (p - 1) := by
      rw [Real.div_rpow (by norm_num) htp.le, Real.rpow_sub htp, Real.rpow_one,
        div_div_eq_mul_div]
      ring
    _ ≤ q := by
      rw [div_le_iff₀ (by positivity), mul_comm q]
      exact (div_le_iff₀ hq).mp htq

/-- Rounding a positive quotient down costs at most a factor two.
Use this with divisors `t` and `t * T` to incur the loss only once. -/
private lemma window_cover {b : ℕ} (hR : R = A * m) (hb : 0 < b) (hm : b ≤ m) :
    R ≤ 2 * b * A * (m / b) ∧ 2 * b * A * (m / b) ≤ 2 * R := by
  have hdiv := Nat.div_pos hm hb
  have hle : b ≤ b * (m / b) := Nat.le_mul_of_pos_right b hdiv
  have hround : m ≤ 2 * (b * (m / b)) := by
    have := Nat.mod_add_div m b
    have := Nat.mod_lt m hb
    omega
  rw [hR, show 2 * b * A * (m / b) = A * (2 * (b * (m / b))) by ac_rfl,
    mul_left_comm 2 A m]
  exact ⟨Nat.mul_le_mul_left _ hround,
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_div_le m b))⟩

structure WindowTube (m R w M : ℕ) (q C p : ℝ) : Prop where
  positive : 1 ≤ w
  le_m : w ≤ m
  twice_lt : 2 * w < m
  cover : R ≤ M * w
  price : ∀ {k : ℕ}, k ≤ 6 * (16 * M + 1) + 2 →
    (k : ℝ) * (C * (((2 * w : ℕ) : ℝ) / m) ^ p) ≤ q

lemma WindowTube.cost {w M : ℕ} (h : WindowTube m R w M q C p) :
    ((6 * (16 * M + 1) + 2 : ℕ) : ℝ) * (C * ((2 * w : ℝ) / m) ^ p) ≤ q := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h.price le_rfl

/-- Apply the choice of width to any window in the progression. -/
theorem WindowBounds.width (h : WindowBounds L m₀ A m n N R)
    (ht : WindowWidth A t q C p) (h₀ : t ≤ m₀) :
    WindowTube m R (m / t) (2 * t * A) q C p := by
  have ht5 := ht.five_le
  have htp : 0 < t := by omega
  have hm : t ≤ m := h₀.trans h.base_le_m
  have hw := Nat.div_pos hm htp
  have h5 := (Nat.mul_le_mul_right (m / t) ht5).trans (Nat.mul_div_le m t)
  exact ⟨hw, Nat.div_le_self _ _, by omega, (window_cover h.scale htp hm).1, ht.price hm⟩

/-- The survival threshold may depend on every choice through `t`. -/
theorem exists_window_subdivision (u : ℝ) :
    ∃ T : ℕ, 2 ≤ T ∧ u ≤ (T : ℝ) / 2 := by
  obtain ⟨T, hT⟩ := exists_nat_gt (max 2 (2 * u))
  obtain ⟨h₂, hu⟩ := max_lt_iff.mp hT
  exact ⟨T, by exact_mod_cast h₂.le, by linarith only [hu]⟩

structure WindowSubdivision (R w T s M : ℕ) : Prop where
  positive : 1 ≤ s
  twice_le : 2 * s ≤ w
  cover : R ≤ M * s
  cover_le : M * s ≤ 2 * R
  survival : (T : ℝ) / 2 ≤ (R : ℝ) / ((2 * s : ℕ) : ℝ)

lemma WindowSubdivision.survival_real {w s M : ℕ} (h : WindowSubdivision R w T s M) :
    (T : ℝ) / 2 ≤ (R : ℝ) / (2 * s) := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h.survival

/-- Subdivide only after fixing the first width. Nested natural division
is division by the product, so both comparisons use the same factor two. -/
theorem WindowBounds.subdivide (h : WindowBounds L m₀ A m n N R)
    (ht : 5 ≤ t) (hT : 2 ≤ T) (h₀ : t * T ≤ m₀) :
    WindowSubdivision R (m / t) T (m / t / T) (2 * t * T * A) := by
  have hm : t * T ≤ m := h₀.trans h.base_le_m
  have hb : 0 < t * T := by positivity
  have hs : 1 ≤ m / t / T := by
    rw [Nat.div_div_eq_div_mul]
    exact Nat.div_pos hm hb
  have hcov := window_cover h.scale hb hm
  rw [← Nat.div_div_eq_div_mul, ← mul_assoc 2 t T] at hcov
  have hTs := Nat.mul_div_le (m / t) T
  refine ⟨hs, (Nat.mul_le_mul_right _ hT).trans hTs, hcov.1, hcov.2, ?_⟩
  have hTR := hTs.trans ((Nat.div_le_self m t).trans h.m_le_R)
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  have h' : T * (2 * (m / t / T)) ≤ R * 2 := by
    rw [mul_left_comm, mul_comm R]
    exact Nat.mul_le_mul_left 2 hTR
  exact_mod_cast h'

end IsingOrderedGap.AppAB4
