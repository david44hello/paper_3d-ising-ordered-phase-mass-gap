-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.Ising.Griffiths

/-!
# Lemma A.10 (`order:lp`): The Lebowitz–Pfister Inequality

Unconditional proof on every finite ferromagnetic Ising model `(V, J)` with fields `h, h'`
satisfying `|h' x| ≤ h x` for all `x ∈ V`:

  `|μ(σ_x) μ'(σ_y) - μ(σ_y) μ'(σ_x)| ≤ μ(σ_x σ_y) - μ'(σ_x σ_y)`.

Proof follows version 3 Appendix A.2 (Lemma A.10 / Lebowitz–Pfister 1981):
using independent configurations `(σ, τ)` and doubled variables `p_v = (σ_v + τ_v)/2`,
`q_v = (σ_v - τ_v)/2`, every monomial `∏_v p_v^{a_v} q_v^{b_v}` has nonnegative sum over
`(σ, τ)`, and the joint Hamiltonian `H(J, h, σ) + H(J, h', τ)` has nonnegative coefficients
in `p_u p_v`, `q_u q_v`, `p_u`, and `q_u`. Hence `E[p_x q_y] ≥ 0`, and exchanging `x, y`
gives the absolute value bound.
-/

@[expose] public section

open Finset

namespace IsingOrderedGap

section LebowitzPfister

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Doubled sum variable `p_v = (σ_v + τ_v) / 2 ∈ {-1, 0, 1}`. -/
noncomputable def pqP (σ τ : V → Bool) (v : V) : ℝ := (spin (σ v) + spin (τ v)) / 2

/-- Doubled difference variable `q_v = (σ_v - τ_v) / 2 ∈ {-1, 0, 1}`. -/
noncomputable def pqQ (σ τ : V → Bool) (v : V) : ℝ := (spin (σ v) - spin (τ v)) / 2

/-- Doubled monomial `∏_v p_v^{a_v} q_v^{b_v}`. -/
noncomputable def pqMono (a b : V → ℕ) (σ τ : V → Bool) : ℝ :=
  ∏ v : V, pqP σ τ v ^ a v * pqQ σ τ v ^ b v

omit [DecidableEq V] in
lemma pqMono_add (a₁ b₁ a₂ b₂ : V → ℕ) (σ τ : V → Bool) :
    pqMono (a₁ + a₂) (b₁ + b₂) σ τ = pqMono a₁ b₁ σ τ * pqMono a₂ b₂ σ τ := by
  simp only [pqMono, Pi.add_apply, pow_add, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  ring

lemma sum_pq_single_nonneg (m n : ℕ) :
    0 ≤ ∑ s : Bool, ∑ t : Bool, ((spin s + spin t) / 2) ^ m * ((spin s - spin t) / 2) ^ n := by
  cases m with
  | zero =>
    cases n with
    | zero =>
      simp [spin]
    | succ k =>
      simp only [Fintype.sum_bool, spin, ite_true, Bool.false_eq_true, ite_false, pow_zero, one_mul]
      have h1 : (1 - -1 : ℝ) / 2 = 1 := by norm_num
      have h2 : (-1 - 1 : ℝ) / 2 = -1 := by norm_num
      have h3 : (1 - 1 : ℝ) / 2 = 0 := by norm_num
      have h4 : (-1 - -1 : ℝ) / 2 = 0 := by norm_num
      rw [h1, h2, h3, h4, one_pow, zero_pow (Nat.succ_ne_zero k)]
      rcases Nat.even_or_odd (k + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hp : (-1 : ℝ) ^ (k + 1) = 1 := by rw [hr, ← two_mul, pow_mul]; norm_num
        rw [hp]; norm_num
      · have hp : (-1 : ℝ) ^ (k + 1) = -1 := by rw [hr, pow_add, pow_mul]; norm_num
        rw [hp]; norm_num
  | succ j =>
    cases n with
    | zero =>
      simp only [Fintype.sum_bool, spin, ite_true, Bool.false_eq_true, ite_false, pow_zero, mul_one]
      have h1 : (1 + 1 : ℝ) / 2 = 1 := by norm_num
      have h2 : (-1 + -1 : ℝ) / 2 = -1 := by norm_num
      have h3 : (1 + -1 : ℝ) / 2 = 0 := by norm_num
      have h4 : (-1 + 1 : ℝ) / 2 = 0 := by norm_num
      rw [h1, h2, h3, h4, one_pow, zero_pow (Nat.succ_ne_zero j)]
      rcases Nat.even_or_odd (j + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hp : (-1 : ℝ) ^ (j + 1) = 1 := by rw [hr, ← two_mul, pow_mul]; norm_num
        rw [hp]; norm_num
      · have hp : (-1 : ℝ) ^ (j + 1) = -1 := by rw [hr, pow_add, pow_mul]; norm_num
        rw [hp]; norm_num
    | succ k =>
      simp [spin]

lemma sum_pqMono_nonneg (a b : V → ℕ) :
    0 ≤ ∑ p : (V → Bool) × (V → Bool), pqMono a b p.1 p.2 := by
  have hprod :
      (∏ v : V, ∑ s : Bool × Bool,
        ((spin s.1 + spin s.2) / 2) ^ a v * ((spin s.1 - spin s.2) / 2) ^ b v) =
      ∑ p : (V → Bool) × (V → Bool), pqMono a b p.1 p.2 := by
    rw [Fintype.prod_sum]
    refine Fintype.sum_equiv
      { toFun := fun f : V → Bool × Bool => (fun v => (f v).1, fun v => (f v).2)
        invFun := fun p : (V → Bool) × (V → Bool) => fun v => (p.1 v, p.2 v)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } _ _ fun f => ?_
    rfl
  rw [← hprod]
  refine Finset.prod_nonneg fun v _ => ?_
  have hpair :
      (∑ s : Bool × Bool,
        ((spin s.1 + spin s.2) / 2) ^ a v * ((spin s.1 - spin s.2) / 2) ^ b v) =
      ∑ s : Bool, ∑ t : Bool,
        ((spin s + spin t) / 2) ^ a v * ((spin s - spin t) / 2) ^ b v :=
    Fintype.sum_prod_type _
  rw [hpair]
  exact sum_pq_single_nonneg (a v) (b v)

/-- Cone of doubled functions whose weighted sum against every `pqMono` is nonnegative. -/
def PQPositive (F : (V → Bool) × (V → Bool) → ℝ) : Prop :=
  ∀ a b : V → ℕ, 0 ≤ ∑ p : (V → Bool) × (V → Bool), F p * pqMono a b p.1 p.2

lemma pqPositive_one : PQPositive (V := V) (fun _ => 1) := by
  intro a b
  simpa using sum_pqMono_nonneg a b

lemma pqPositive_mul_exp {F : (V → Bool) × (V → Bool) → ℝ} (hF : PQPositive F)
    {c : ℝ} (hc : 0 ≤ c) (a₀ b₀ : V → ℕ) :
    PQPositive (fun p => F p * Real.exp (c * pqMono a₀ b₀ p.1 p.2)) := by
  intro a b
  -- Use `exp x = lim_{N → ∞} ∑_{n < N} x^n / n!` termwise on the finite sum over `(σ, τ)`.
  have hlim : Filter.Tendsto
      (fun N : ℕ => ∑ p : (V → Bool) × (V → Bool),
        F p * (∑ n ∈ Finset.range N, (c * pqMono a₀ b₀ p.1 p.2) ^ n / (n.factorial : ℝ)) *
          pqMono a b p.1 p.2)
      Filter.atTop
      (nhds (∑ p : (V → Bool) × (V → Bool),
        F p * Real.exp (c * pqMono a₀ b₀ p.1 p.2) * pqMono a b p.1 p.2)) := by
    refine tendsto_finsetSum _ fun p _ => ?_
    have hexp : Filter.Tendsto
        (fun N : ℕ => ∑ n ∈ Finset.range N, (c * pqMono a₀ b₀ p.1 p.2) ^ n / (n.factorial : ℝ))
        Filter.atTop (nhds (Real.exp (c * pqMono a₀ b₀ p.1 p.2))) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp (c * pqMono a₀ b₀ p.1 p.2)).tendsto_sum_nat
    exact (hexp.const_mul (F p)).mul_const (pqMono a b p.1 p.2)
  refine ge_of_tendsto' hlim fun N => ?_
  have hrewrite :
      (∑ p : (V → Bool) × (V → Bool),
        F p * (∑ n ∈ Finset.range N, (c * pqMono a₀ b₀ p.1 p.2) ^ n / (n.factorial : ℝ)) *
          pqMono a b p.1 p.2) =
      ∑ n ∈ Finset.range N, (c ^ n / (n.factorial : ℝ)) *
        ∑ p : (V → Bool) × (V → Bool), F p * pqMono (n • a₀ + a) (n • b₀ + b) p.1 p.2 := by
    have hpow : ∀ (n : ℕ) (p : (V → Bool) × (V → Bool)),
        pqMono a₀ b₀ p.1 p.2 ^ n = pqMono (n • a₀) (n • b₀) p.1 p.2 := by
      intro n p
      induction n with
      | zero => simp [pqMono]
      | succ k ih =>
        rw [pow_succ, ih, succ_nsmul, succ_nsmul, pqMono_add]
    calc
      ∑ p : (V → Bool) × (V → Bool),
          F p * (∑ n ∈ Finset.range N, (c * pqMono a₀ b₀ p.1 p.2) ^ n / (n.factorial : ℝ)) *
            pqMono a b p.1 p.2
          = ∑ p : (V → Bool) × (V → Bool), ∑ n ∈ Finset.range N,
              (c ^ n / (n.factorial : ℝ)) *
                (F p * (pqMono a₀ b₀ p.1 p.2 ^ n * pqMono a b p.1 p.2)) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [mul_pow]; ring
      _ = ∑ n ∈ Finset.range N, ∑ p : (V → Bool) × (V → Bool),
            (c ^ n / (n.factorial : ℝ)) *
              (F p * (pqMono a₀ b₀ p.1 p.2 ^ n * pqMono a b p.1 p.2)) :=
          Finset.sum_comm
      _ = ∑ n ∈ Finset.range N, (c ^ n / (n.factorial : ℝ)) *
            ∑ p : (V → Bool) × (V → Bool), F p * pqMono (n • a₀ + a) (n • b₀ + b) p.1 p.2 := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [← Finset.mul_sum]
          refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
          rw [hpow, ← pqMono_add]
  rw [hrewrite]
  refine Finset.sum_nonneg fun n _ => mul_nonneg (div_nonneg (pow_nonneg hc n) (Nat.cast_nonneg _))
    (hF (n • a₀ + a) (n • b₀ + b))

lemma pqPositive_exp_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (a₀ b₀ : ι → V → ℕ) :
    PQPositive (fun p : (V → Bool) × (V → Bool) =>
      Real.exp (∑ i ∈ s, c i * pqMono (a₀ i) (b₀ i) p.1 p.2)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using pqPositive_one (V := V)
  | insert i t hit ih =>
    have hct : ∀ j ∈ t, 0 ≤ c j := fun j hj => hc j (Finset.mem_insert_of_mem hj)
    have hci : 0 ≤ c i := hc i (Finset.mem_insert_self i t)
    have hstep := pqPositive_mul_exp (ih hct) hci (a₀ i) (b₀ i)
    refine fun a b => ?_
    have heq : (fun p : (V → Bool) × (V → Bool) =>
        Real.exp (∑ j ∈ insert i t, c j * pqMono (a₀ j) (b₀ j) p.1 p.2)) =
      (fun p => Real.exp (∑ j ∈ t, c j * pqMono (a₀ j) (b₀ j) p.1 p.2) *
        Real.exp (c i * pqMono (a₀ i) (b₀ i) p.1 p.2)) := by
      funext p
      rw [Finset.sum_insert hit, Real.exp_add, mul_comm]
    rw [heq]
    exact hstep a b

lemma pqMono_single_p (u : V) (σ τ : V → Bool) :
    pqMono (Pi.single u 1) 0 σ τ = pqP σ τ u := by
  classical
  unfold pqMono
  rw [Finset.prod_eq_single u]
  · simp
  · intro v _ hvu
    simp [Pi.single_eq_of_ne hvu]
  · intro hu; exact absurd (Finset.mem_univ u) hu

lemma pqMono_single_q (u : V) (σ τ : V → Bool) :
    pqMono 0 (Pi.single u 1) σ τ = pqQ σ τ u := by
  classical
  unfold pqMono
  rw [Finset.prod_eq_single u]
  · simp
  · intro v _ hvu
    simp [Pi.single_eq_of_ne hvu]
  · intro hu; exact absurd (Finset.mem_univ u) hu

lemma pqMono_pair_p (u v : V) (σ τ : V → Bool) :
    pqMono (Pi.single u 1 + Pi.single v 1) 0 σ τ = pqP σ τ u * pqP σ τ v := by
  rw [show (0 : V → ℕ) = 0 + 0 by simp, pqMono_add, pqMono_single_p, pqMono_single_p]

lemma pqMono_pair_q (u v : V) (σ τ : V → Bool) :
    pqMono 0 (Pi.single u 1 + Pi.single v 1) σ τ = pqQ σ τ u * pqQ σ τ v := by
  rw [show (0 : V → ℕ) = 0 + 0 by simp, pqMono_add, pqMono_single_q, pqMono_single_q]

lemma pqMono_p_q (u v : V) (σ τ : V → Bool) :
    pqMono (Pi.single u 1) (Pi.single v 1) σ τ = pqP σ τ u * pqQ σ τ v := by
  have h1 : (Pi.single u (1 : ℕ) : V → ℕ) = Pi.single u 1 + 0 := by simp
  have h2 : (Pi.single v (1 : ℕ) : V → ℕ) = 0 + Pi.single v 1 := by simp
  conv_lhs => rw [h1, h2]
  rw [pqMono_add, pqMono_single_p, pqMono_single_q]

lemma weight_mul_weight_pqPositive (J : V → V → ℝ) (hJ_nonneg : ∀ u v : V, 0 ≤ J u v)
    (h h' : V → ℝ) (hh : ∀ x : V, |h' x| ≤ h x) :
    PQPositive (fun p : (V → Bool) × (V → Bool) => weight J h p.1 * weight J h' p.2) := by
  -- Express `interaction J h σ + interaction J h' τ` as a nonnegative sum of `pqMono` terms:
  --   ∑_{u, v} J u v * (p_u p_v + q_u q_v) + ∑_u ((h u + h' u) p_u + (h u - h' u) q_u).
  let ι := (V × V) ⊕ (V × V) ⊕ V ⊕ V
  let c : ι → ℝ := fun
    | Sum.inl uv => J uv.1 uv.2
    | Sum.inr (Sum.inl uv) => J uv.1 uv.2
    | Sum.inr (Sum.inr (Sum.inl u)) => h u + h' u
    | Sum.inr (Sum.inr (Sum.inr u)) => h u - h' u
  let a₀ : ι → V → ℕ := fun
    | Sum.inl uv => Pi.single uv.1 1 + Pi.single uv.2 1
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr (Sum.inl u)) => Pi.single u 1
    | Sum.inr (Sum.inr (Sum.inr _)) => 0
  let b₀ : ι → V → ℕ := fun
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl uv) => Pi.single uv.1 1 + Pi.single uv.2 1
    | Sum.inr (Sum.inr (Sum.inl _)) => 0
    | Sum.inr (Sum.inr (Sum.inr u)) => Pi.single u 1
  have hc : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ c i := by
    rintro (uv | uv | u | u) _
    · exact hJ_nonneg uv.1 uv.2
    · exact hJ_nonneg uv.1 uv.2
    · have := (abs_le.mp (hh u)).1; linarith
    · have := (abs_le.mp (hh u)).2; linarith
  have heq : (fun p : (V → Bool) × (V → Bool) => weight J h p.1 * weight J h' p.2) =
      (fun p => Real.exp (∑ i : ι, c i * pqMono (a₀ i) (b₀ i) p.1 p.2)) := by
    funext ⟨σ, τ⟩
    rw [weight, weight, ← Real.exp_add]
    congr 1
    have hsum_uv :
        ∑ uv : V × V, J uv.1 uv.2 * (pqP σ τ uv.1 * pqP σ τ uv.2) +
        ∑ uv : V × V, J uv.1 uv.2 * (pqQ σ τ uv.1 * pqQ σ τ uv.2) =
        (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, J u v * (spin (σ u) * spin (σ v)) +
        (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, J u v * (spin (τ u) * spin (τ v)) := by
      rw [← Finset.sum_add_distrib, Fintype.sum_prod_type]
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp [pqP, pqQ]
      ring
    have hsum_u :
        ∑ u : V, (h u + h' u) * pqP σ τ u + ∑ u : V, (h u - h' u) * pqQ σ τ u =
        ∑ u : V, h u * spin (σ u) + ∑ u : V, h' u * spin (τ u) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp [pqP, pqQ]
      ring
    have hsum_all :
        ∑ i : ι, c i * pqMono (a₀ i) (b₀ i) σ τ =
        ∑ uv : V × V, J uv.1 uv.2 * (pqP σ τ uv.1 * pqP σ τ uv.2) +
        (∑ uv : V × V, J uv.1 uv.2 * (pqQ σ τ uv.1 * pqQ σ τ uv.2) +
         (∑ u : V, (h u + h' u) * pqP σ τ u +
          ∑ u : V, (h u - h' u) * pqQ σ τ u)) := by
      dsimp only [ι]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [c, a₀, b₀, pqMono_pair_p, pqMono_pair_q, pqMono_single_p, pqMono_single_q]
    rw [hsum_all]
    unfold interaction
    linarith
  rw [heq]
  exact pqPositive_exp_sum Finset.univ c hc a₀ b₀

/-- **Lemma A.10 (`order:lp`, Lebowitz–Pfister inequality, public v3).**
For any finite ferromagnetic Ising model `(V, J)` (`J u v ≥ 0`) and fields `h, h'` satisfying
`|h' v| ≤ h v` for all `v ∈ V`, and all `x, y ∈ V`:
`|μ(σ_x) μ'(σ_y) - μ(σ_y) μ'(σ_x)| ≤ μ(σ_x σ_y) - μ'(σ_x σ_y)`. -/
theorem lebowitz_pfister_proof (J : V → V → ℝ) (hJ_nonneg : ∀ u v : V, 0 ≤ J u v)
    (h h' : V → ℝ) (hh : ∀ v : V, |h' v| ≤ h v) (x y : V) :
    |gibbsMean J h (fun σ => spin (σ x)) * gibbsMean J h' (fun σ => spin (σ y)) -
     gibbsMean J h (fun σ => spin (σ y)) * gibbsMean J h' (fun σ => spin (σ x))| ≤
      gibbsMean J h (fun σ => spin (σ x) * spin (σ y)) -
      gibbsMean J h' (fun σ => spin (σ x) * spin (σ y)) := by
  have hpos := weight_mul_weight_pqPositive J hJ_nonneg h h' hh
  have hone : ∀ u v : V,
      0 ≤ gibbsMean J h (fun σ => spin (σ u) * spin (σ v)) -
          gibbsMean J h' (fun σ => spin (σ u) * spin (σ v)) +
          gibbsMean J h' (fun σ => spin (σ u)) * gibbsMean J h (fun σ => spin (σ v)) -
          gibbsMean J h (fun σ => spin (σ u)) * gibbsMean J h' (fun σ => spin (σ v)) := by
    intro u v
    have hraw : 0 ≤ ∑ p : (V → Bool) × (V → Bool),
        weight J h p.1 * weight J h' p.2 * (4 * (pqP p.1 p.2 u * pqQ p.1 p.2 v)) := by
      have h0 := hpos (Pi.single u 1) (Pi.single v 1)
      have hmul : 0 ≤ 4 * ∑ p : (V → Bool) × (V → Bool),
          weight J h p.1 * weight J h' p.2 * pqMono (Pi.single u 1) (Pi.single v 1) p.1 p.2 :=
        mul_nonneg (by norm_num) h0
      rw [Finset.mul_sum] at hmul
      refine le_trans hmul (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))
      rw [pqMono_p_q]; ring
    have hZ := mul_pos (partitionFn_pos J h) (partitionFn_pos J h')
    have hdiv : 0 ≤ (∑ p : (V → Bool) × (V → Bool),
        weight J h p.1 * weight J h' p.2 * (4 * (pqP p.1 p.2 u * pqQ p.1 p.2 v))) /
        (partitionFn J h * partitionFn J h') := div_nonneg hraw hZ.le
    have hident :
        (∑ p : (V → Bool) × (V → Bool),
          weight J h p.1 * weight J h' p.2 * (4 * (pqP p.1 p.2 u * pqQ p.1 p.2 v))) /
          (partitionFn J h * partitionFn J h') =
        gibbsMean J h (fun σ => spin (σ u) * spin (σ v)) -
        gibbsMean J h' (fun σ => spin (σ u) * spin (σ v)) +
        gibbsMean J h' (fun σ => spin (σ u)) * gibbsMean J h (fun σ => spin (σ v)) -
        gibbsMean J h (fun σ => spin (σ u)) * gibbsMean J h' (fun σ => spin (σ v)) := by
      have h4 : ∀ σ τ : V → Bool,
          weight J h σ * weight J h' τ * (4 * (pqP σ τ u * pqQ σ τ v)) =
          (weight J h σ * (spin (σ u) * spin (σ v))) * weight J h' τ -
          weight J h σ * (weight J h' τ * (spin (τ u) * spin (τ v))) +
          (weight J h σ * spin (σ v)) * (weight J h' τ * spin (τ u)) -
          (weight J h σ * spin (σ u)) * (weight J h' τ * spin (τ v)) := by
        intro σ τ; dsimp [pqP, pqQ]; ring
      rw [Fintype.sum_prod_type]
      simp_rw [h4, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hfac : ∀ (f g : (V → Bool) → ℝ),
          ∑ σ : V → Bool, ∑ τ : V → Bool, f σ * g τ =
          (∑ σ : V → Bool, f σ) * (∑ τ : V → Bool, g τ) := fun f g => by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.mul_sum]
      simp_rw [Finset.sum_sub_distrib, hfac]
      unfold gibbsMean partitionFn
      have hZ1 : (∑ σ : V → Bool, weight J h σ) ≠ 0 := (partitionFn_pos J h).ne'
      have hZ2 : (∑ τ : V → Bool, weight J h' τ) ≠ 0 := (partitionFn_pos J h').ne'
      field_simp [hZ1, hZ2]
    linarith
  have hxy := hone x y
  have hyx := hone y x
  have hcomm : gibbsMean J h (fun σ => spin (σ y) * spin (σ x)) =
      gibbsMean J h (fun σ => spin (σ x) * spin (σ y)) := by
    congr 1; funext σ; ring
  have hcomm' : gibbsMean J h' (fun σ => spin (σ y) * spin (σ x)) =
      gibbsMean J h' (fun σ => spin (σ x) * spin (σ y)) := by
    congr 1; funext σ; ring
  rw [hcomm, hcomm'] at hyx
  rw [abs_le]
  constructor <;> linarith

end LebowitzPfister

end IsingOrderedGap
