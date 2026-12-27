-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.LebowitzPfister
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Lemma B.1 (`meet:several`): A Random Current That Meets Several Sets

Unconditional finite-graph proof of version 3 Appendix B.1, Lemma B.1 (`meet:several`):
Let `J` be a finite ferromagnetic graph `(V, E, K)` with couplings `K e ≥ 0`.
For disjoint sets `U_1, ..., U_k ⊆ V`, let `L_i ⊆ U_i` contain all vertices of `U_i` with
neighbors outside `U_i`, and let `B_i ⊆ U_i \ L_i`. Let `v₀, vx ∈ V` lie outside `⋃_i (U_i \ L_i)`.
Then the unnormalized two-current weight `W_J(C ∩ B_i ≠ ∅ for all i = 1, ..., k)` (with
sources `{v₀, vx}` and `∅`) is at most `∏_i P_i`, where `P_i` is the probability that `B_i`
and `L_i` are connected in the sum of two sourceless currents on `U_i` with `L_i` collapsed
to a single vertex.

We represent each edge current `n_e ∈ ℕ` by its exact `(occupied, parity)` pushforward in
`CurrentEdgeState`:
- `closed` (`n_e = 0`, weight `1`),
- `openEven` (`n_e ≥ 2` even, weight `Real.cosh (K e) - 1 ≥ 0`),
- `openOdd` (`n_e ≥ 1` odd, weight `Real.sinh (K e) ≥ 0`),
which satisfies `1 + (cosh K - 1) + sinh K * X_e = exp (K * X_e)` for every `X_e ∈ {-1, 1}`
and yields exact finite-sum representations for Steps 1–4 of the paper's proof.
-/

@[expose] public section

open Finset

namespace IsingOrderedGap.RandomCurrentMeet

/-- Exact `(occupied, parity)` state of an edge in a random current:
`closed` (`n = 0`), `openEven` (`n ≥ 2` even), `openOdd` (`n ≥ 1` odd). -/
inductive EdgeState : Type
  | closed
  | openEven
  | openOdd
  deriving DecidableEq, Repr

instance : Fintype EdgeState where
  elems := {.closed, .openEven, .openOdd}
  complete x := by cases x <;> simp

/-- Whether an edge carries positive current (`n_e > 0`). -/
def EdgeState.isOpen : EdgeState → Bool
  | .closed => false
  | .openEven => true
  | .openOdd => true

/-- Whether an edge carries odd current (`n_e` odd). -/
def EdgeState.isOdd : EdgeState → Bool
  | .closed => false
  | .openEven => false
  | .openOdd => true

/-- Exact Poisson current weight pushed forward to `EdgeState`:
`1`, `cosh K - 1`, or `sinh K`. -/
noncomputable def EdgeState.weight (K : ℝ) : EdgeState → ℝ
  | .closed => 1
  | .openEven => Real.cosh K - 1
  | .openOdd => Real.sinh K

lemma EdgeState.weight_nonneg {K : ℝ} (hK : 0 ≤ K) (s : EdgeState) : 0 ≤ s.weight K := by
  cases s with
  | closed => exact zero_le_one
  | openEven =>
    change 0 ≤ Real.cosh K - 1
    linarith [Real.one_le_cosh K]
  | openOdd =>
    exact Real.sinh_nonneg_iff.mpr hK

/-- Fundamental spin-expansion identity on one edge:
`∑_{s : EdgeState} s.weight K * (if s.isOdd then x else 1) = exp (K * x)` for `x ∈ {-1, 1}`. -/
lemma EdgeState.sum_spin_eq_exp (K : ℝ) (b : Bool) :
    ∑ s : EdgeState, s.weight K * (if s.isOdd then spin b else 1) = Real.exp (K * spin b) := by
  have huniv : (Finset.univ : Finset EdgeState) = {.closed, .openEven, .openOdd} := rfl
  rw [huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    EdgeState.weight, EdgeState.isOdd, Bool.false_eq_true, ite_false, ite_true, mul_one,
    reduceCtorEq, or_self, not_false_eq_true]
  cases b
  · simp only [spin, Bool.false_eq_true, ite_false, mul_neg, mul_one]
    rw [Real.cosh_eq, Real.sinh_eq]
    ring
  · simp only [spin, ite_true, mul_one]
    rw [Real.cosh_eq, Real.sinh_eq]
    ring

/-! ### Finite ferromagnetic edge-indexed graph -/

/-- A finite graph with vertex type `V`, edge index type `E`, endpoints `u, v : E → V`,
and nonnegative couplings `K : E → ℝ`. -/
structure EdgeGraph (V E : Type*) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] where
  u : E → V
  v : E → V
  K : E → ℝ
  K_nonneg : ∀ e : E, 0 ≤ K e

section GraphTheory

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Spin product `σ_{u(e)} σ_{v(e)}` across edge `e`. -/
def EdgeGraph.edgeSpin (G : EdgeGraph V E) (e : E) (σ : V → Bool) : ℝ :=
  spin (σ (G.u e)) * spin (σ (G.v e))

/-- Edge-graph Hamiltonian `∑_{e ∈ S} K e * σ_{u(e)} σ_{v(e)}` on an edge subset `S ⊆ E`. -/
noncomputable def EdgeGraph.hamOn (G : EdgeGraph V E) (S : Finset E) (σ : V → Bool) : ℝ :=
  ∑ e ∈ S, G.K e * G.edgeSpin e σ

/-- Partition function on interior vertices `I ⊆ V` with boundary spins `σ` fixed on `Iᶜ`
and interactions restricted to edge set `S ⊆ E`. -/
noncomputable def EdgeGraph.partFnOn (G : EdgeGraph V E) (S : Finset E) (I : Finset V)
    (σ : V → Bool) : ℝ :=
  ∑ τ : I → Bool, Real.exp (G.hamOn S (fun x => if h : x ∈ I then τ ⟨x, h⟩ else σ x))

lemma EdgeGraph.partFnOn_pos (G : EdgeGraph V E) (S : Finset E) (I : Finset V) (σ : V → Bool) :
    0 < G.partFnOn S I σ :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) (Finset.univ_nonempty : (Finset.univ : Finset (I → Bool)).Nonempty)

/-- **Step 3 of Lemma B.1 (`meet:several`, partition-function monotonicity):**
For any edge set `S`, interior `I`, and subset of deleted edges `S_del ⊆ S`,
deleting `S_del` reduces the partition function by a smaller ratio under any boundary `σ`
than under all-plus boundary `+`:
  `Z_{S \ S_del}(σ) / Z_S(σ) ≥ Z_{S \ S_del}(+) / Z_S(+)`. -/
theorem EdgeGraph.partFnOn_ratio_ge_plus (G : EdgeGraph V E) (S S_del : Finset E)
    (hsub : S_del ⊆ S) (I : Finset V) (σ : V → Bool) :
    G.partFnOn (S \ S_del) I (fun _ => true) / G.partFnOn S I (fun _ => true) ≤
    G.partFnOn (S \ S_del) I σ / G.partFnOn S I σ := by
  -- Interpolate couplings on `S_del` by `s ∈ [0, 1]`:
  --   `f(s) = log Z_s(σ) - log Z_s(+)` has derivative
  --   `f'(s) = ∑_{e ∈ S_del} K_e (⟨X_e⟩_σ^{(s)} - ⟨X_e⟩_+^{(s)}) ≤ 0`
  -- by Lebowitz–Pfister (Lemma A.10) since boundary fields satisfy `|h_σ(v)| ≤ h_+(v)`!
  -- Here `h_σ(v)` is the effective magnetic field on `v ∈ I` from edges in `S` crossing `I` to `Iᶜ`.
  let K_s : ℝ → E → ℝ := fun s e => if e ∈ S_del then s * G.K e else G.K e
  -- Effective coupling matrix `J_s` and field `h_s` on `I` for boundary `τ_ext`:
  let J_s : ℝ → I → I → ℝ := fun s x y =>
    if x = y then 0 else
    ∑ e ∈ S, if (G.u e = x.1 ∧ G.v e = y.1) ∨ (G.u e = y.1 ∧ G.v e = x.1) then K_s s e else 0
  let h_s : ℝ → (V → Bool) → I → ℝ := fun s τ_ext x =>
    ∑ e ∈ S,
      ((if G.u e = x.1 ∧ G.v e ∉ I then K_s s e * spin (τ_ext (G.v e)) else 0) +
       (if G.v e = x.1 ∧ G.u e ∉ I then K_s s e * spin (τ_ext (G.u e)) else 0))
  -- Constant exterior-only energy term `C_s(τ_ext)` (independent of interior spins `τ : I → Bool`):
  let C_s : ℝ → (V → Bool) → ℝ := fun s τ_ext =>
    ∑ e ∈ S, if G.u e ∉ I ∧ G.v e ∉ I then K_s s e * spin (τ_ext (G.u e)) * spin (τ_ext (G.v e)) else 0
  -- Self-loop term `L_s` on `I` (constant `K_s s e * 1`, independent of `τ` and `τ_ext`):
  let L_s : ℝ → ℝ := fun s =>
    ∑ e ∈ S, if G.u e ∈ I ∧ G.v e = G.u e then K_s s e else 0
  -- Define `Z_s(τ_ext) = ∑_{τ : I → Bool} exp (∑_{e ∈ S} K_s s e * edgeSpin e (ext τ τ_ext))`.
  let Z : ℝ → (V → Bool) → ℝ := fun s τ_ext =>
    ∑ τ : I → Bool, Real.exp (∑ e ∈ S, K_s s e * G.edgeSpin e (fun x => if h : x ∈ I then τ ⟨x, h⟩ else τ_ext x))
  have hZ_pos : ∀ s τ_ext, 0 < Z s τ_ext := fun s τ_ext =>
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  -- Value at `s = 1` is `partFnOn S`, value at `s = 0` is `partFnOn (S \ S_del)`.
  have hZ1 : ∀ τ_ext, Z 1 τ_ext = G.partFnOn S I τ_ext := by
    intro τ_ext
    refine Finset.sum_congr rfl fun τ _ => congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_)
    dsimp [K_s]; split_ifs <;> ring
  have hZ0 : ∀ τ_ext, Z 0 τ_ext = G.partFnOn (S \ S_del) I τ_ext := by
    intro τ_ext
    refine Finset.sum_congr rfl fun τ _ => congrArg Real.exp ?_
    have hsplit : S = (S \ S_del) ∪ S_del := (Finset.sdiff_union_of_subset hsub).symm
    conv_lhs => rw [hsplit, Finset.sum_union Finset.sdiff_disjoint]
    have hzero : ∑ e ∈ S_del, K_s 0 e * G.edgeSpin e (fun x => if h : x ∈ I then τ ⟨x, h⟩ else τ_ext x) = 0 :=
      Finset.sum_eq_zero fun e he => by simp [K_s, he]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun e he => ?_
    have hnot : e ∉ S_del := (Finset.mem_sdiff.mp he).2
    simp [K_s, hnot]
  -- Define `g(s) = log (Z s σ) - log (Z s +)`. We show `g'(s) ≤ 0` for `s ∈ [0, 1]`, so `g(1) ≤ g(0)`.
  let g : ℝ → ℝ := fun s => Real.log (Z s σ) - Real.log (Z s (fun _ => true))
  have hderiv_Z : ∀ (τ_ext : V → Bool) (s : ℝ),
      HasDerivAt (fun t => Z t τ_ext)
        (∑ τ : I → Bool, Real.exp (∑ e ∈ S, K_s s e * G.edgeSpin e (fun x => if h : x ∈ I then τ ⟨x, h⟩ else τ_ext x)) *
          ∑ e ∈ S_del, G.K e * G.edgeSpin e (fun x => if h : x ∈ I then τ ⟨x, h⟩ else τ_ext x)) s := by
    intro τ_ext s
    refine HasDerivAt.fun_sum fun τ _ => ?_
    have hexp_d : HasDerivAt
        (fun t => ∑ e ∈ S, K_s t e * G.edgeSpin e (fun x => if h : x ∈ I then τ ⟨x, h⟩ else τ_ext x))
        (∑ e ∈ S_del, G.K e * G.edgeSpin e (fun x => if h : x ∈ I then τ ⟨x, h⟩ else τ_ext x)) s := by
      have hterm : ∀ e ∈ S, HasDerivAt
          (fun t => K_s t e * G.edgeSpin e (fun x => if h : x ∈ I then τ ⟨x, h⟩ else τ_ext x))
          (if e ∈ S_del then G.K e * G.edgeSpin e (fun x => if h : x ∈ I then τ ⟨x, h⟩ else τ_ext x) else 0) s := by
        intro e _
        by_cases he : e ∈ S_del
        · simp only [K_s, he, ite_true]
          simpa using ((hasDerivAt_id s).mul_const (G.K e)).mul_const
            (G.edgeSpin e (fun x => if h : x ∈ I then τ ⟨x, h⟩ else τ_ext x))
        · simp only [K_s, he, ite_false]
          exact hasDerivAt_const s _
      have hsum := HasDerivAt.fun_sum hterm
      have hfilt : (∑ e ∈ S, if e ∈ S_del then G.K e * G.edgeSpin e (fun x => if h : x ∈ I then τ ⟨x, h⟩ else τ_ext x) else 0) =
          ∑ e ∈ S_del, G.K e * G.edgeSpin e (fun x => if h : x ∈ I then τ ⟨x, h⟩ else τ_ext x) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
      rwa [hfilt] at hsum
    exact hexp_d.exp
  -- For any `s ∈ [0, 1]` and `e ∈ S_del`, the spin correlation `⟨X_e⟩_σ^{(s)} ≤ ⟨X_e⟩_+^{(s)}`
  -- by factoring out `exp (C_s s τ_ext + L_s s)` and applying `lebowitz_pfister_proof` / `spinMean_mono`.
  have hEdge_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ e ∈ S_del,
      (∑ τ : I → Bool, Real.exp (∑ e' ∈ S, K_s s e' * G.edgeSpin e' (fun x => if h : x ∈ I then τ ⟨x, h⟩ else σ x)) *
          G.edgeSpin e (fun x => if h : x ∈ I then τ ⟨x, h⟩ else σ x)) / Z s σ ≤
      (∑ τ : I → Bool, Real.exp (∑ e' ∈ S, K_s s e' * G.edgeSpin e' (fun x => if h : x ∈ I then τ ⟨x, h⟩ else true)) *
          G.edgeSpin e (fun x => if h : x ∈ I then τ ⟨x, h⟩ else true)) / Z s (fun _ => true) := by
    have hKs_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ e' : E, 0 ≤ K_s s e' := by
      intro s hs e'
      dsimp [K_s]
      split_ifs
      · exact mul_nonneg hs.1 (G.K_nonneg e')
      · exact G.K_nonneg e'
    have hJs_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x y : I, 0 ≤ J_s s x y := by
      intro s hs x y
      dsimp [J_s]
      split_ifs
      · exact le_rfl
      · refine Finset.sum_nonneg fun e' _ => ?_
        split_ifs
        · exact hKs_nn s hs e'
        · exact le_rfl
    have hhs_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : I, |h_s s σ x| ≤ h_s s (fun _ => true) x := by
      intro s hs x
      dsimp [h_s]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e' _ => ?_)
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · split_ifs
        · have hc := hKs_nn s hs e'
          cases σ (G.v e') <;> simp [spin, abs_of_nonneg hc]
        · simp
      · split_ifs
        · have hc := hKs_nn s hs e'
          cases σ (G.u e') <;> simp [spin, abs_of_nonneg hc]
        · simp
    have hdecomp : ∀ (s : ℝ) (τ_ext : V → Bool) (τ : I → Bool),
        ∑ e' ∈ S, K_s s e' * G.edgeSpin e' (fun x => if h : x ∈ I then τ ⟨x, h⟩ else τ_ext x) =
        interaction (J_s s) (h_s s τ_ext) τ + (C_s s τ_ext + L_s s) := by
      intro s τ_ext τ
      have hJ_rew :
          (1 / 2 : ℝ) * ∑ x : I, ∑ y : I, J_s s x y * (spin (τ x) * spin (τ y)) =
          ∑ e' ∈ S, (1 / 2 : ℝ) * ∑ x : I, ∑ y : I,
            if x ≠ y ∧ ((G.u e' = x.1 ∧ G.v e' = y.1) ∨ (G.u e' = y.1 ∧ G.v e' = x.1))
            then K_s s e' * (spin (τ x) * spin (τ y)) else 0 := by
        have hinner : ∀ x y : I,
            J_s s x y * (spin (τ x) * spin (τ y)) =
            ∑ e' ∈ S, if x ≠ y ∧ ((G.u e' = x.1 ∧ G.v e' = y.1) ∨ (G.u e' = y.1 ∧ G.v e' = x.1))
              then K_s s e' * (spin (τ x) * spin (τ y)) else 0 := by
          intro x y
          dsimp [J_s]
          by_cases hxy : x = y
          · simp [hxy]
          · simp only [hxy, ite_false, not_false_eq_true, true_and, Finset.sum_mul, ite_mul, zero_mul]
        simp_rw [hinner]
        have hswap1 :
            (∑ x : I, ∑ y : I, ∑ e' ∈ S,
              if x ≠ y ∧ ((G.u e' = x.1 ∧ G.v e' = y.1) ∨ (G.u e' = y.1 ∧ G.v e' = x.1))
              then K_s s e' * (spin (τ x) * spin (τ y)) else 0) =
            ∑ e' ∈ S, ∑ x : I, ∑ y : I,
              if x ≠ y ∧ ((G.u e' = x.1 ∧ G.v e' = y.1) ∨ (G.u e' = y.1 ∧ G.v e' = x.1))
              then K_s s e' * (spin (τ x) * spin (τ y)) else 0 := by
          calc (∑ x : I, ∑ y : I, ∑ e' ∈ S, _)
              = ∑ x : I, ∑ e' ∈ S, ∑ y : I, _ :=
                Finset.sum_congr rfl fun x _ => Finset.sum_comm
            _ = ∑ e' ∈ S, ∑ x : I, ∑ y : I, _ := Finset.sum_comm
        rw [hswap1, Finset.mul_sum]
      have hh_rew :
          ∑ x : I, h_s s τ_ext x * spin (τ x) =
          ∑ e' ∈ S, ∑ x : I,
            ((if G.u e' = x.1 ∧ G.v e' ∉ I then K_s s e' * spin (τ_ext (G.v e')) else 0) +
             (if G.v e' = x.1 ∧ G.u e' ∉ I then K_s s e' * spin (τ_ext (G.u e')) else 0)) * spin (τ x) := by
        dsimp [h_s]
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
      unfold interaction
      rw [hJ_rew, hh_rew]
      have hC_def : C_s s τ_ext =
          ∑ e' ∈ S, if G.u e' ∉ I ∧ G.v e' ∉ I then K_s s e' * spin (τ_ext (G.u e')) * spin (τ_ext (G.v e')) else 0 := rfl
      have hL_def : L_s s =
          ∑ e' ∈ S, if G.u e' ∈ I ∧ G.v e' = G.u e' then K_s s e' else 0 := rfl
      rw [hC_def, hL_def, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e' _ => ?_
      by_cases hu : G.u e' ∈ I <;> by_cases hv : G.v e' ∈ I
      · let x₀ : I := ⟨G.u e', hu⟩
        let y₀ : I := ⟨G.v e', hv⟩
        have hh0 : (∑ x : I,
            ((if G.u e' = x.1 ∧ G.v e' ∉ I then K_s s e' * spin (τ_ext (G.v e')) else 0) +
             (if G.v e' = x.1 ∧ G.u e' ∉ I then K_s s e' * spin (τ_ext (G.u e')) else 0)) * spin (τ x)) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          simp [hu, hv]
        have hC0 : (if G.u e' ∉ I ∧ G.v e' ∉ I then K_s s e' * spin (τ_ext (G.u e')) * spin (τ_ext (G.v e')) else 0) = 0 := by
          simp [hu]
        have hedge : G.edgeSpin e' (fun x => if h : x ∈ I then τ ⟨x, h⟩ else τ_ext x) =
            spin (τ x₀) * spin (τ y₀) := by
          simp [EdgeGraph.edgeSpin, hu, hv, x₀, y₀]
        rw [hh0, hC0, hedge]
        by_cases heq : G.v e' = G.u e'
        · have hJ0 : (∑ x : I, ∑ y : I,
              if x ≠ y ∧ ((G.u e' = x.1 ∧ G.v e' = y.1) ∨ (G.u e' = y.1 ∧ G.v e' = x.1))
              then K_s s e' * (spin (τ x) * spin (τ y)) else 0) = 0 := by
            refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
            split_ifs with hcond
            · rcases hcond with ⟨hxy, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
              · exact absurd (Subtype.ext (h1.symm.trans (heq.symm.trans h2))) hxy
              · exact absurd (Subtype.ext (h2.symm.trans (heq.trans h1))) hxy
            · rfl
          have hyx : y₀ = x₀ := Subtype.ext heq
          rw [hJ0, hyx, spin_mul_self]
          simp [hu, heq]
        · have hx₀y₀ : x₀ ≠ y₀ := fun h => heq (congrArg Subtype.val h).symm
          have hJ_val : (∑ x : I, ∑ y : I,
              if x ≠ y ∧ ((G.u e' = x.1 ∧ G.v e' = y.1) ∨ (G.u e' = y.1 ∧ G.v e' = x.1))
              then K_s s e' * (spin (τ x) * spin (τ y)) else 0) =
              2 * (K_s s e' * (spin (τ x₀) * spin (τ y₀))) := by
            have hsplit_xy : ∀ x y : I,
                (if x ≠ y ∧ ((G.u e' = x.1 ∧ G.v e' = y.1) ∨ (G.u e' = y.1 ∧ G.v e' = x.1))
                 then K_s s e' * (spin (τ x) * spin (τ y)) else 0) =
                (if x = x₀ ∧ y = y₀ then K_s s e' * (spin (τ x) * spin (τ y)) else 0) +
                (if x = y₀ ∧ y = x₀ then K_s s e' * (spin (τ x) * spin (τ y)) else 0) := by
              intro x y
              have hiff1 : (G.u e' = x.1 ∧ G.v e' = y.1) ↔ (x = x₀ ∧ y = y₀) :=
                ⟨fun ⟨h1, h2⟩ => ⟨Subtype.ext h1.symm, Subtype.ext h2.symm⟩,
                 fun ⟨h1, h2⟩ => ⟨congrArg Subtype.val h1.symm, congrArg Subtype.val h2.symm⟩⟩
              have hiff2 : (G.u e' = y.1 ∧ G.v e' = x.1) ↔ (x = y₀ ∧ y = x₀) :=
                ⟨fun ⟨h1, h2⟩ => ⟨Subtype.ext h2.symm, Subtype.ext h1.symm⟩,
                 fun ⟨h1, h2⟩ => ⟨congrArg Subtype.val h2.symm, congrArg Subtype.val h1.symm⟩⟩
              simp only [hiff1, hiff2]
              by_cases h1 : x = x₀ ∧ y = y₀
              · rcases h1 with ⟨rfl, rfl⟩
                simp [hx₀y₀]
              · by_cases h2 : x = y₀ ∧ y = x₀
                · rcases h2 with ⟨rfl, rfl⟩
                  simp [hx₀y₀.symm]
                · simp [h1, h2]
            simp_rw [hsplit_xy, Finset.sum_add_distrib]
            have hs1 : (∑ x : I, ∑ y : I, if x = x₀ ∧ y = y₀ then K_s s e' * (spin (τ x) * spin (τ y)) else 0) =
                K_s s e' * (spin (τ x₀) * spin (τ y₀)) := by
              rw [Finset.sum_eq_single x₀]
              · rw [Finset.sum_eq_single y₀]
                · simp
                · intro y _ hy; simp [hy]
                · intro hy; exact absurd (Finset.mem_univ y₀) hy
              · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hx]
              · intro hx; exact absurd (Finset.mem_univ x₀) hx
            have hs2 : (∑ x : I, ∑ y : I, if x = y₀ ∧ y = x₀ then K_s s e' * (spin (τ x) * spin (τ y)) else 0) =
                K_s s e' * (spin (τ y₀) * spin (τ x₀)) := by
              rw [Finset.sum_eq_single y₀]
              · rw [Finset.sum_eq_single x₀]
                · simp
                · intro y _ hy; simp [hy]
                · intro hy; exact absurd (Finset.mem_univ x₀) hy
              · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hx]
              · intro hx; exact absurd (Finset.mem_univ y₀) hx
            rw [hs1, hs2]
            ring
          rw [hJ_val]
          simp only [heq, and_false, ite_false]
          ring
      · let x₀ : I := ⟨G.u e', hu⟩
        have hJ0 : (∑ x : I, ∑ y : I,
            if x ≠ y ∧ ((G.u e' = x.1 ∧ G.v e' = y.1) ∨ (G.u e' = y.1 ∧ G.v e' = x.1))
            then K_s s e' * (spin (τ x) * spin (τ y)) else 0) = 0 := by
          refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
          split_ifs with hcond
          · rcases hcond with ⟨_, ⟨_, h2⟩ | ⟨_, h2⟩⟩
            · exact absurd (h2 ▸ y.2) hv
            · exact absurd (h2 ▸ x.2) hv
          · rfl
        have hvu : G.v e' ≠ G.u e' := fun heq => hv (heq.symm ▸ hu)
        have hh_val : (∑ x : I,
            ((if G.u e' = x.1 ∧ G.v e' ∉ I then K_s s e' * spin (τ_ext (G.v e')) else 0) +
             (if G.v e' = x.1 ∧ G.u e' ∉ I then K_s s e' * spin (τ_ext (G.u e')) else 0)) * spin (τ x)) =
            K_s s e' * spin (τ_ext (G.v e')) * spin (τ x₀) := by
          rw [Finset.sum_eq_single x₀]
          · simp [hu, hv, x₀]
          · intro x _ hx
            have hux : G.u e' ≠ x.1 := fun h => hx (Subtype.ext h.symm)
            simp [hu, hux]
          · intro hx; exact absurd (Finset.mem_univ x₀) hx
        have hedge : G.edgeSpin e' (fun x => if h : x ∈ I then τ ⟨x, h⟩ else τ_ext x) =
            spin (τ x₀) * spin (τ_ext (G.v e')) := by
          simp [EdgeGraph.edgeSpin, hu, hv, x₀]
        rw [hedge, hJ0, hh_val]
        simp only [hu, hv, hvu, not_false_eq_true, not_true_eq_false, false_and, and_false, ite_false]
        ring
      · let y₀ : I := ⟨G.v e', hv⟩
        have hJ0 : (∑ x : I, ∑ y : I,
            if x ≠ y ∧ ((G.u e' = x.1 ∧ G.v e' = y.1) ∨ (G.u e' = y.1 ∧ G.v e' = x.1))
            then K_s s e' * (spin (τ x) * spin (τ y)) else 0) = 0 := by
          refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
          split_ifs with hcond
          · rcases hcond with ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
            · exact absurd (h1 ▸ x.2) hu
            · exact absurd (h1 ▸ y.2) hu
          · rfl
        have hh_val : (∑ x : I,
            ((if G.u e' = x.1 ∧ G.v e' ∉ I then K_s s e' * spin (τ_ext (G.v e')) else 0) +
             (if G.v e' = x.1 ∧ G.u e' ∉ I then K_s s e' * spin (τ_ext (G.u e')) else 0)) * spin (τ x)) =
            K_s s e' * spin (τ_ext (G.u e')) * spin (τ y₀) := by
          rw [Finset.sum_eq_single y₀]
          · simp [hu, hv, y₀]
          · intro x _ hx
            have hvx : G.v e' ≠ x.1 := fun h => hx (Subtype.ext h.symm)
            simp [hv, hvx]
          · intro hx; exact absurd (Finset.mem_univ y₀) hx
        rw [hJ0, hh_val]
        simp [EdgeGraph.edgeSpin, hu, hv, y₀]
        ring
      · have hJ0 : (∑ x : I, ∑ y : I,
            if x ≠ y ∧ ((G.u e' = x.1 ∧ G.v e' = y.1) ∨ (G.u e' = y.1 ∧ G.v e' = x.1))
            then K_s s e' * (spin (τ x) * spin (τ y)) else 0) = 0 := by
          refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
          split_ifs with hcond
          · rcases hcond with ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
            · exact absurd (h1 ▸ x.2) hu
            · exact absurd (h1 ▸ y.2) hu
          · rfl
        have hh0 : (∑ x : I,
            ((if G.u e' = x.1 ∧ G.v e' ∉ I then K_s s e' * spin (τ_ext (G.v e')) else 0) +
             (if G.v e' = x.1 ∧ G.u e' ∉ I then K_s s e' * spin (τ_ext (G.u e')) else 0)) * spin (τ x)) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          have hux : G.u e' ≠ x.1 := fun h => hu (h ▸ x.2)
          have hvx : G.v e' ≠ x.1 := fun h => hv (h ▸ x.2)
          simp [hux, hvx]
        rw [hJ0, hh0]
        simp [EdgeGraph.edgeSpin, hu, hv]
        ring
    have hmean_eq : ∀ (s : ℝ) (τ_ext : V → Bool) (F : (I → Bool) → ℝ),
        (∑ τ : I → Bool, Real.exp (∑ e' ∈ S, K_s s e' * G.edgeSpin e' (fun x => if h : x ∈ I then τ ⟨x, h⟩ else τ_ext x)) * F τ) /
          Z s τ_ext =
        gibbsMean (J_s s) (h_s s τ_ext) F := by
      intro s τ_ext F
      have hnum : (∑ τ : I → Bool, Real.exp (∑ e' ∈ S, K_s s e' * G.edgeSpin e' (fun x => if h : x ∈ I then τ ⟨x, h⟩ else τ_ext x)) * F τ) =
          Real.exp (C_s s τ_ext + L_s s) * ∑ τ : I → Bool, weight (J_s s) (h_s s τ_ext) τ * F τ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [hdecomp s τ_ext τ, Real.exp_add]
        dsimp [weight]
        ring
      have hden : Z s τ_ext = Real.exp (C_s s τ_ext + L_s s) * partitionFn (J_s s) (h_s s τ_ext) := by
        dsimp [Z, partitionFn]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [hdecomp s τ_ext τ, Real.exp_add]
        dsimp [weight]
        ring
      rw [hnum, hden, mul_div_mul_left _ _ (Real.exp_pos _).ne']
      rfl
    intro s hs e _
    rw [hmean_eq s σ, hmean_eq s (fun _ => true)]
    by_cases hu : G.u e ∈ I <;> by_cases hv : G.v e ∈ I
    · have hf1 : (fun τ : I → Bool => G.edgeSpin e (fun x => if h : x ∈ I then τ ⟨x, h⟩ else σ x)) =
          (fun τ : I → Bool => spin (τ ⟨G.u e, hu⟩) * spin (τ ⟨G.v e, hv⟩)) := by
        funext τ; simp [EdgeGraph.edgeSpin, hu, hv]
      have hf2 : (fun τ : I → Bool => G.edgeSpin e (fun x => if h : x ∈ I then τ ⟨x, h⟩ else true)) =
          (fun τ : I → Bool => spin (τ ⟨G.u e, hu⟩) * spin (τ ⟨G.v e, hv⟩)) := by
        funext τ; simp [EdgeGraph.edgeSpin, hu, hv]
      rw [hf1, hf2]
      have hlp := lebowitz_pfister_proof (J_s s) (hJs_nn s hs) (h_s s (fun _ => true)) (h_s s σ)
        (hhs_le s hs) ⟨G.u e, hu⟩ ⟨G.v e, hv⟩
      linarith [abs_nonneg (gibbsMean (J_s s) (h_s s (fun _ => true)) (fun τ => spin (τ ⟨G.u e, hu⟩)) *
          gibbsMean (J_s s) (h_s s σ) (fun τ => spin (τ ⟨G.v e, hv⟩)) -
        gibbsMean (J_s s) (h_s s (fun _ => true)) (fun τ => spin (τ ⟨G.v e, hv⟩)) *
          gibbsMean (J_s s) (h_s s σ) (fun τ => spin (τ ⟨G.u e, hu⟩)))]
    · let x₀ : I := ⟨G.u e, hu⟩
      have h1 : gibbsMean (J_s s) (h_s s σ)
          (fun τ : I → Bool => G.edgeSpin e (fun x => if h : x ∈ I then τ ⟨x, h⟩ else σ x)) =
          spin (σ (G.v e)) * spinMean (J_s s) (h_s s σ) x₀ := by
        unfold spinMean gibbsMean
        have hrew : (∑ τ : I → Bool, weight (J_s s) (h_s s σ) τ *
            G.edgeSpin e (fun x => if h : x ∈ I then τ ⟨x, h⟩ else σ x)) =
            spin (σ (G.v e)) * ∑ τ : I → Bool, weight (J_s s) (h_s s σ) τ * spin (τ x₀) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => ?_
          simp [EdgeGraph.edgeSpin, hu, hv, x₀]
          ring
        rw [hrew, mul_div_assoc]
      have h2 : gibbsMean (J_s s) (h_s s (fun _ => true))
          (fun τ : I → Bool => G.edgeSpin e (fun x => if h : x ∈ I then τ ⟨x, h⟩ else true)) =
          spinMean (J_s s) (h_s s (fun _ => true)) x₀ := by
        unfold spinMean gibbsMean
        congr 1
        refine Finset.sum_congr rfl fun τ _ => ?_
        simp [EdgeGraph.edgeSpin, hu, hv, x₀, spin]
      rw [h1, h2]
      have hhi : spinMean (J_s s) (h_s s σ) x₀ ≤ spinMean (J_s s) (h_s s (fun _ => true)) x₀ :=
        spinMean_mono (J_s s) (hJs_nn s hs) (fun x => (abs_le.mp (hhs_le s hs x)).2) x₀
      have hlo : -spinMean (J_s s) (h_s s (fun _ => true)) x₀ ≤ spinMean (J_s s) (h_s s σ) x₀ := by
        rw [← spinMean_neg]
        exact spinMean_mono (J_s s) (hJs_nn s hs) (fun x => (abs_le.mp (hhs_le s hs x)).1) x₀
      cases σ (G.v e) <;> simp [spin] <;> linarith
    · let y₀ : I := ⟨G.v e, hv⟩
      have h1 : gibbsMean (J_s s) (h_s s σ)
          (fun τ : I → Bool => G.edgeSpin e (fun x => if h : x ∈ I then τ ⟨x, h⟩ else σ x)) =
          spin (σ (G.u e)) * spinMean (J_s s) (h_s s σ) y₀ := by
        unfold spinMean gibbsMean
        have hrew : (∑ τ : I → Bool, weight (J_s s) (h_s s σ) τ *
            G.edgeSpin e (fun x => if h : x ∈ I then τ ⟨x, h⟩ else σ x)) =
            spin (σ (G.u e)) * ∑ τ : I → Bool, weight (J_s s) (h_s s σ) τ * spin (τ y₀) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => ?_
          simp [EdgeGraph.edgeSpin, hu, hv, y₀]
          ring
        rw [hrew, mul_div_assoc]
      have h2 : gibbsMean (J_s s) (h_s s (fun _ => true))
          (fun τ : I → Bool => G.edgeSpin e (fun x => if h : x ∈ I then τ ⟨x, h⟩ else true)) =
          spinMean (J_s s) (h_s s (fun _ => true)) y₀ := by
        unfold spinMean gibbsMean
        congr 1
        refine Finset.sum_congr rfl fun τ _ => ?_
        simp [EdgeGraph.edgeSpin, hu, hv, y₀, spin]
      rw [h1, h2]
      have hhi : spinMean (J_s s) (h_s s σ) y₀ ≤ spinMean (J_s s) (h_s s (fun _ => true)) y₀ :=
        spinMean_mono (J_s s) (hJs_nn s hs) (fun x => (abs_le.mp (hhs_le s hs x)).2) y₀
      have hlo : -spinMean (J_s s) (h_s s (fun _ => true)) y₀ ≤ spinMean (J_s s) (h_s s σ) y₀ := by
        rw [← spinMean_neg]
        exact spinMean_mono (J_s s) (hJs_nn s hs) (fun x => (abs_le.mp (hhs_le s hs x)).1) y₀
      cases σ (G.u e) <;> simp [spin] <;> linarith
    · have h1 : gibbsMean (J_s s) (h_s s σ)
          (fun τ : I → Bool => G.edgeSpin e (fun x => if h : x ∈ I then τ ⟨x, h⟩ else σ x)) =
          spin (σ (G.u e)) * spin (σ (G.v e)) := by
        unfold gibbsMean
        have hrew : (∑ τ : I → Bool, weight (J_s s) (h_s s σ) τ *
            G.edgeSpin e (fun x => if h : x ∈ I then τ ⟨x, h⟩ else σ x)) =
            partitionFn (J_s s) (h_s s σ) * (spin (σ (G.u e)) * spin (σ (G.v e))) := by
          unfold partitionFn
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun τ _ => ?_
          simp [EdgeGraph.edgeSpin, hu, hv]
        rw [hrew, mul_div_cancel_left₀ _ (partitionFn_pos (J_s s) (h_s s σ)).ne']
      have h2 : gibbsMean (J_s s) (h_s s (fun _ => true))
          (fun τ : I → Bool => G.edgeSpin e (fun x => if h : x ∈ I then τ ⟨x, h⟩ else true)) = 1 := by
        unfold gibbsMean
        have hrew : (∑ τ : I → Bool, weight (J_s s) (h_s s (fun _ => true)) τ *
            G.edgeSpin e (fun x => if h : x ∈ I then τ ⟨x, h⟩ else true)) =
            partitionFn (J_s s) (h_s s (fun _ => true)) := by
          unfold partitionFn
          refine Finset.sum_congr rfl fun τ _ => ?_
          simp [EdgeGraph.edgeSpin, hu, hv, spin]
        rw [hrew, div_self (partitionFn_pos (J_s s) (h_s s (fun _ => true))).ne']
      rw [h1, h2]
      cases σ (G.u e) <;> cases σ (G.v e) <;> norm_num [spin]
  -- Now MVT (`antitoneOn_of_deriv_nonpos`) on `g(s)` over `[0, 1]` gives `g(1) ≤ g(0)`,
  -- which exponentiates directly to `Z 0 (+) / Z 1 (+) ≤ Z 0 σ / Z 1 σ`!
  have hderiv_g : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ g' : ℝ, HasDerivAt g g' s ∧ g' ≤ 0 := by
    intro s hs
    have hlog1 : HasDerivAt (fun t => Real.log (Z t σ))
        ((∑ τ : I → Bool, Real.exp (∑ e' ∈ S, K_s s e' * G.edgeSpin e' (fun x => if h : x ∈ I then τ ⟨x, h⟩ else σ x)) *
          ∑ e ∈ S_del, G.K e * G.edgeSpin e (fun x => if h : x ∈ I then τ ⟨x, h⟩ else σ x)) / Z s σ) s :=
      (hderiv_Z σ s).log (hZ_pos s σ).ne'
    have hlog2 : HasDerivAt (fun t => Real.log (Z t (fun _ => true)))
        ((∑ τ : I → Bool, Real.exp (∑ e' ∈ S, K_s s e' * G.edgeSpin e' (fun x => if h : x ∈ I then τ ⟨x, h⟩ else true)) *
          ∑ e ∈ S_del, G.K e * G.edgeSpin e (fun x => if h : x ∈ I then τ ⟨x, h⟩ else true)) / Z s (fun _ => true)) s :=
      (hderiv_Z (fun _ => true) s).log (hZ_pos s (fun _ => true)).ne'
    refine ⟨_, hlog1.sub hlog2, ?_⟩
    have hrew : ∀ (τ_ext : V → Bool),
        (∑ τ : I → Bool, Real.exp (∑ e' ∈ S, K_s s e' * G.edgeSpin e' (fun x => if h : x ∈ I then τ ⟨x, h⟩ else τ_ext x)) *
          ∑ e ∈ S_del, G.K e * G.edgeSpin e (fun x => if h : x ∈ I then τ ⟨x, h⟩ else τ_ext x)) / Z s τ_ext =
        ∑ e ∈ S_del, G.K e *
          ((∑ τ : I → Bool, Real.exp (∑ e' ∈ S, K_s s e' * G.edgeSpin e' (fun x => if h : x ∈ I then τ ⟨x, h⟩ else τ_ext x)) *
            G.edgeSpin e (fun x => if h : x ∈ I then τ ⟨x, h⟩ else τ_ext x)) / Z s τ_ext) := by
      intro τ_ext
      have hmul_div : ∀ e : E,
          G.K e * ((∑ τ : I → Bool, Real.exp (∑ e' ∈ S, K_s s e' * G.edgeSpin e' (fun x => if h : x ∈ I then τ ⟨x, h⟩ else τ_ext x)) *
            G.edgeSpin e (fun x => if h : x ∈ I then τ ⟨x, h⟩ else τ_ext x)) / Z s τ_ext) =
          (G.K e * ∑ τ : I → Bool, Real.exp (∑ e' ∈ S, K_s s e' * G.edgeSpin e' (fun x => if h : x ∈ I then τ ⟨x, h⟩ else τ_ext x)) *
            G.edgeSpin e (fun x => if h : x ∈ I then τ ⟨x, h⟩ else τ_ext x)) / Z s τ_ext := fun _ => (mul_div_assoc _ _ _).symm
      simp_rw [hmul_div]
      rw [← Finset.sum_div]
      congr 1
      calc ∑ τ : I → Bool, Real.exp _ * ∑ e ∈ S_del, G.K e * G.edgeSpin e _
          = ∑ τ : I → Bool, ∑ e ∈ S_del, G.K e * (Real.exp _ * G.edgeSpin e _) := by
            refine Finset.sum_congr rfl fun τ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => by ring
        _ = ∑ e ∈ S_del, ∑ τ : I → Bool, G.K e * (Real.exp _ * G.edgeSpin e _) := Finset.sum_comm
        _ = ∑ e ∈ S_del, G.K e * ∑ τ : I → Bool, Real.exp _ * G.edgeSpin e _ := by
            refine Finset.sum_congr rfl fun e _ => (Finset.mul_sum _ _ _).symm
    rw [hrew σ, hrew (fun _ => true), sub_nonpos]
    exact Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hEdge_le s hs e he) (G.K_nonneg e)
  have hg_anti : AntitoneOn g (Set.Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun s hs => (hderiv_g s hs).choose_spec.1.continuousAt.continuousWithinAt)
      (fun s hs => (hderiv_g s (interior_subset hs)).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun s hs => by
        obtain ⟨g', hg', hle⟩ := hderiv_g s (interior_subset hs)
        rwa [hg'.deriv])
  have hg_le : g 1 ≤ g 0 := hg_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hlog_le : Real.log (Z 0 (fun _ => true) / Z 1 (fun _ => true)) ≤ Real.log (Z 0 σ / Z 1 σ) := by
    rw [Real.log_div (hZ_pos 0 _).ne' (hZ_pos 1 _).ne', Real.log_div (hZ_pos 0 _).ne' (hZ_pos 1 _).ne']
    dsimp [g] at hg_le
    linarith
  have hrat := (Real.log_le_log_iff (div_pos (hZ_pos 0 _) (hZ_pos 1 _)) (div_pos (hZ_pos 0 _) (hZ_pos 1 _))).mp hlog_le
  rwa [hZ0, hZ1, hZ0, hZ1] at hrat

/-! ### Full random-current definitions and Lemma B.1 (`meet:several`) -/

/-- A random-current configuration on edge set `E`, represented by its exact `(occupied, parity)`
pushforward `E → EdgeState`. -/
abbrev CurrentConfig (E : Type*) := E → EdgeState

/-- Weight `∏_{e ∈ S} (n e).weight (G.K e)` of a current restricted to edges `S ⊆ E`. -/
noncomputable def EdgeGraph.currWeight (G : EdgeGraph V E) (S : Finset E)
    (n : CurrentConfig E) : ℝ :=
  ∏ e ∈ S, (n e).weight (G.K e)

/-- Source-parity condition: the number of `openOdd` edges in `S` incident to `x` (counting a
self-loop twice, i.e., `0 mod 2`) has parity matching `x ∈ A`. -/
def EdgeGraph.hasSources (G : EdgeGraph V E) (S : Finset E) (n : CurrentConfig E)
    (A : Finset V) : Prop :=
  ∀ x : V,
    Odd ((S.filter fun e => (n e).isOdd && decide (G.u e = x)).card +
         (S.filter fun e => (n e).isOdd && decide (G.v e = x)).card) ↔ x ∈ A

instance (G : EdgeGraph V E) (S : Finset E) (n : CurrentConfig E) (A : Finset V) :
    Decidable (G.hasSources S n A) := by
  unfold EdgeGraph.hasSources; infer_instance

/-- Undirected simple graph of open edges in `n₁ + n₂` restricted to edge set `S ⊆ E`. -/
def EdgeGraph.openAdj (G : EdgeGraph V E) (S : Finset E) (n₁ n₂ : CurrentConfig E)
    (x y : V) : Prop :=
  ∃ e ∈ S, ((n₁ e).isOpen ∨ (n₂ e).isOpen) ∧
    ((G.u e = x ∧ G.v e = y) ∨ (G.u e = y ∧ G.v e = x))

/-- Reachability between `x` and `y` using open edges of `n₁ + n₂` in `S`. -/
def EdgeGraph.connectedIn (G : EdgeGraph V E) (S : Finset E) (n₁ n₂ : CurrentConfig E)
    (x y : V) : Prop :=
  Relation.ReflTransGen (G.openAdj S n₁ n₂) x y

/-- Set-to-set reachability in `n₁ + n₂` using edges in `S`. -/
def EdgeGraph.setsConnectedIn (G : EdgeGraph V E) (S : Finset E) (n₁ n₂ : CurrentConfig E)
    (A B : Finset V) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, G.connectedIn S n₁ n₂ a b

/-- Interior edges `E_i` of a region `U` with boundary `L ⊆ U`: edges having both endpoints in `U`
and at least one endpoint in `U \ L`. -/
def EdgeGraph.interiorEdges (G : EdgeGraph V E) (U L : Finset V) : Finset E :=
  Finset.univ.filter fun e =>
    G.u e ∈ U ∧ G.v e ∈ U ∧ (G.u e ∉ L ∨ G.v e ∉ L)

open scoped Classical in
/-- Unnormalized two-current weight on the whole graph `G` with sources `A` and `∅`
(equals `Z_G² * W_G(event)` where `W_G = ⟨σ_A⟩_G * P^{A, ∅}`). -/
noncomputable def EdgeGraph.twoCurrentEventWeight (G : EdgeGraph V E) (A : Finset V)
    (ev : CurrentConfig E → CurrentConfig E → Prop) : ℝ :=
  ∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
    if G.hasSources Finset.univ n₁ A ∧ G.hasSources Finset.univ n₂ ∅ ∧ ev n₁ n₂
    then G.currWeight Finset.univ n₁ * G.currWeight Finset.univ n₂
    else 0

open scoped Classical in
/-- Two-current connection probability `P_i` on `(U, L, B)` with `L` collapsed to one vertex:
probability that `B` is connected to `L` in two sourceless currents on `E_i` (with arbitrary
even parity on `L` and zero sources on `U \ L`). Equivalently, `1 - N_i(+, +) / Z_i(+)^2`. -/
noncomputable def EdgeGraph.collapsedConnectProb (G : EdgeGraph V E) (U L B : Finset V) : ℝ :=
  let Ei := G.interiorEdges U L
  let I := U \ L
  (∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
    if (∀ e ∉ Ei, n₁ e = .closed ∧ n₂ e = .closed) ∧
       (∀ x ∈ I, ¬ Odd ((Ei.filter fun e => (n₁ e).isOdd && decide (G.u e = x)).card +
                        (Ei.filter fun e => (n₁ e).isOdd && decide (G.v e = x)).card)) ∧
       (∀ x ∈ I, ¬ Odd ((Ei.filter fun e => (n₂ e).isOdd && decide (G.u e = x)).card +
                        (Ei.filter fun e => (n₂ e).isOdd && decide (G.v e = x)).card)) ∧
       G.setsConnectedIn Ei n₁ n₂ B L
    then G.currWeight Ei n₁ * G.currWeight Ei n₂
    else 0) /
  ((2 : ℝ) ^ (-(2 * I.card : ℤ)) * G.partFnOn Ei I (fun _ => true) ^ 2)

/-! ### Helper lemmas for Steps 1–4 of Lemma B.1 (`meet:several`) -/

section MeetHelpers

open scoped Classical

/-- Weighted Cauchy–Schwarz inequality on a finite set (without square roots). -/
lemma weighted_sq_sum_mul_le {ι : Type*} (s : Finset ι) (w f g : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * f i * g i) ^ 2 ≤
      (∑ i ∈ s, w i * f i ^ 2) * (∑ i ∈ s, w i * g i ^ 2) := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * (f i * g j - f j * g i) ^ 2 :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (sq_nonneg _)
  have hexp :
      (∑ i ∈ s, ∑ j ∈ s, w i * w j * (f i * g j - f j * g i) ^ 2) =
      2 * ((∑ i ∈ s, w i * f i ^ 2) * (∑ j ∈ s, w j * g j ^ 2) -
           (∑ i ∈ s, w i * f i * g i) ^ 2) := by
    have h1 : ∀ i j, w i * w j * (f i * g j - f j * g i) ^ 2 =
        (w i * f i ^ 2) * (w j * g j ^ 2) + (w j * f j ^ 2) * (w i * g i ^ 2) -
        2 * ((w i * f i * g i) * (w j * f j * g j)) := fun _ _ => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hmul : ∀ a b : ι → ℝ, (∑ i ∈ s, ∑ j ∈ s, a i * b j) = (∑ i ∈ s, a i) * (∑ j ∈ s, b j) := by
      intro a b; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hmul2 : (∑ i ∈ s, ∑ j ∈ s, 2 * ((w i * f i * g i) * (w j * f j * g j))) =
        2 * ((∑ i ∈ s, w i * f i * g i) * (∑ j ∈ s, w j * f j * g j)) := by
      rw [← hmul (fun i => w i * f i * g i) (fun j => w j * f j * g j), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hmul_swap : (∑ i ∈ s, ∑ j ∈ s, (w j * f j ^ 2) * (w i * g i ^ 2)) =
        (∑ j ∈ s, w j * f j ^ 2) * (∑ i ∈ s, w i * g i ^ 2) := by
      rw [Finset.sum_comm]; exact hmul _ _
    rw [hmul, hmul_swap, hmul2]
    ring
  linarith

lemma zpow_neg_nat_mul_pow (m : ℕ) : (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ m = 1 := by
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero]

lemma sum_comm_3 {α β γ : Type*} (s : Finset α) (t : Finset β) (u : Finset γ)
    (f : α → β → γ → ℝ) :
    (∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, f a b c) = ∑ c ∈ u, ∑ a ∈ s, ∑ b ∈ t, f a b c := by
  calc (∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, f a b c)
      = ∑ a ∈ s, ∑ c ∈ u, ∑ b ∈ t, f a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c ∈ u, ∑ a ∈ s, ∑ b ∈ t, f a b c := Finset.sum_comm

lemma sum_comm_22 {α β γ δ : Type*} (s : Finset α) (t : Finset β) (u : Finset γ) (v : Finset δ)
    (f : α → β → γ → δ → ℝ) :
    (∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ d ∈ v, f a b c d) =
    ∑ c ∈ u, ∑ d ∈ v, ∑ a ∈ s, ∑ b ∈ t, f a b c d := by
  calc (∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ d ∈ v, f a b c d)
      = ∑ a ∈ s, ∑ b ∈ t, ∑ d ∈ v, ∑ c ∈ u, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ d ∈ v, ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, f a b c d := sum_comm_3 s t v _
    _ = ∑ d ∈ v, ∑ c ∈ u, ∑ a ∈ s, ∑ b ∈ t, f a b c d :=
        Finset.sum_congr rfl fun _ _ => sum_comm_3 s t u _
    _ = ∑ c ∈ u, ∑ d ∈ v, ∑ a ∈ s, ∑ b ∈ t, f a b c d := Finset.sum_comm

/-- Merge two edge functions along `S₁`. -/
def mergeOn {α : Type*} (S₁ : Finset E) (f₁ f₂ : E → α) : E → α :=
  fun e => if e ∈ S₁ then f₁ e else f₂ e

lemma sum_supported_empty {α : Type*} [Fintype α] [DecidableEq α] (z : α) (F : (E → α) → ℝ) :
    (∑ f : E → α, if ∀ e ∉ (∅ : Finset E), f e = z then F f else 0) = F (fun _ => z) := by
  rw [Finset.sum_eq_single (fun _ => z)]
  · simp
  · intro f _ hf
    split_ifs with hall
    · exact absurd (funext fun e => hall e (Finset.notMem_empty e)) hf
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sum_supported_singleton {α : Type*} [Fintype α] [DecidableEq α] (z : α) (e₀ : E) (F : (E → α) → ℝ) :
    (∑ f : E → α, if ∀ e ∉ ({e₀} : Finset E), f e = z then F f else 0) =
    ∑ a : α, F (Function.update (fun _ => z) e₀ a) := by
  rw [← Finset.sum_filter]
  refine (Finset.sum_bij (fun (a : α) _ => Function.update (fun _ => z) e₀ a)
    (fun a _ => ?_) (fun a₁ _ a₂ _ h => ?_) (fun f hf => ?_) (fun _ _ => rfl)).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    intro e he
    simp [he]
  · have := congrFun h e₀
    simpa using this
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hf
    refine ⟨f e₀, Finset.mem_univ _, funext fun e => ?_⟩
    by_cases he : e = e₀
    · subst he; simp
    · simp [he, hf e he]

lemma sum_supported_union_disjoint {α : Type*} [Fintype α] [DecidableEq α] (z : α)
    {S₁ S₂ : Finset E} (hdisj : Disjoint S₁ S₂) (F : (E → α) → ℝ) :
    (∑ f : E → α, if ∀ e ∉ S₁ ∪ S₂, f e = z then F f else 0) =
    ∑ f₁ : E → α, ∑ f₂ : E → α,
      if (∀ e ∉ S₁, f₁ e = z) ∧ (∀ e ∉ S₂, f₂ e = z)
      then F (mergeOn S₁ f₁ f₂) else 0 := by
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter, ← Finset.sum_filter]
  refine (Finset.sum_bij (fun (p : (E → α) × (E → α)) _ => mergeOn S₁ p.1 p.2)
    (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ h => ?_) (fun f hf => ?_) (fun _ _ => rfl)).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    intro e he
    have he1 : e ∉ S₁ := fun h1 => he (Finset.mem_union_left _ h1)
    have he2 : e ∉ S₂ := fun h2 => he (Finset.mem_union_right _ h2)
    simp [mergeOn, he1, hp.2 e he2]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    refine Prod.ext (funext fun e => ?_) (funext fun e => ?_)
    · by_cases he1 : e ∈ S₁
      · have := congrFun h e; simpa [mergeOn, he1] using this
      · rw [hp₁.1 e he1, hp₂.1 e he1]
    · by_cases he2 : e ∈ S₂
      · have he1 : e ∉ S₁ := Finset.disjoint_right.mp hdisj he2
        have := congrFun h e; simpa [mergeOn, he1] using this
      · rw [hp₁.2 e he2, hp₂.2 e he2]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    refine ⟨(fun e => if e ∈ S₁ then f e else z, fun e => if e ∈ S₂ then f e else z), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun e he => by simp [he], fun e he => by simp [he]⟩
    · funext e
      by_cases he1 : e ∈ S₁
      · simp [mergeOn, he1]
      · by_cases he2 : e ∈ S₂
        · simp [mergeOn, he1, he2]
        · have he12 : e ∉ S₁ ∪ S₂ := by simp [he1, he2]
          simp [mergeOn, he1, he2, hf e he12]

/-- Boolean-subgraph vertex degree (counting self-loops twice). -/
def EdgeGraph.degBool (G : EdgeGraph V E) (S : Finset E) (b : E → Bool) (x : V) : ℕ :=
  (S.filter fun e => b e && decide (G.u e = x)).card +
  (S.filter fun e => b e && decide (G.v e = x)).card

/-- Odd-current vertex degree (counting self-loops twice). -/
def EdgeGraph.degOdd (G : EdgeGraph V E) (S : Finset E) (n : CurrentConfig E) (x : V) : ℕ :=
  G.degBool S (fun e => (n e).isOdd) x

lemma EdgeGraph.degBool_empty (G : EdgeGraph V E) (b : E → Bool) (x : V) :
    G.degBool ∅ b x = 0 := by
  simp [EdgeGraph.degBool]

lemma EdgeGraph.degBool_congr (G : EdgeGraph V E) (S : Finset E) {b₁ b₂ : E → Bool}
    (hb : ∀ e ∈ S, b₁ e = b₂ e) (x : V) :
    G.degBool S b₁ x = G.degBool S b₂ x := by
  unfold EdgeGraph.degBool
  congr 2 <;> refine Finset.filter_congr fun e he => by rw [hb e he]

lemma EdgeGraph.degBool_union_disjoint (G : EdgeGraph V E) {S₁ S₂ : Finset E}
    (hdisj : Disjoint S₁ S₂) (b : E → Bool) (x : V) :
    G.degBool (S₁ ∪ S₂) b x = G.degBool S₁ b x + G.degBool S₂ b x := by
  unfold EdgeGraph.degBool
  rw [Finset.filter_union, Finset.filter_union,
    Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  omega

lemma EdgeGraph.degBool_singleton (G : EdgeGraph V E) (e : E) (b : E → Bool) (x : V) :
    G.degBool {e} b x =
      if b e then (if G.u e = x then 1 else 0) + (if G.v e = x then 1 else 0) else 0 := by
  unfold EdgeGraph.degBool
  by_cases hb : b e <;> by_cases hu : G.u e = x <;> by_cases hv : G.v e = x <;>
    simp [Finset.filter_singleton, hb, hu, hv]

lemma EdgeGraph.degBool_insert (G : EdgeGraph V E) {e : E} {T : Finset E} (he : e ∉ T)
    (b : E → Bool) (x : V) :
    G.degBool (insert e T) b x =
      (if b e then (if G.u e = x then 1 else 0) + (if G.v e = x then 1 else 0) else 0) +
      G.degBool T b x := by
  have hins : insert e T = {e} ∪ T := by ext a; simp
  rw [hins, G.degBool_union_disjoint (Finset.disjoint_singleton_left.mpr he), G.degBool_singleton]

lemma EdgeGraph.currWeight_nonneg (G : EdgeGraph V E) (S : Finset E) (n : CurrentConfig E) :
    0 ≤ G.currWeight S n :=
  Finset.prod_nonneg fun e _ => EdgeState.weight_nonneg (G.K_nonneg e) (n e)

lemma EdgeGraph.currWeight_congr (G : EdgeGraph V E) (S : Finset E) {n₁ n₂ : CurrentConfig E}
    (hn : ∀ e ∈ S, n₁ e = n₂ e) : G.currWeight S n₁ = G.currWeight S n₂ :=
  Finset.prod_congr rfl fun e he => by rw [hn e he]

lemma EdgeGraph.currWeight_union_disjoint (G : EdgeGraph V E) {S₁ S₂ : Finset E}
    (hdisj : Disjoint S₁ S₂) (n : CurrentConfig E) :
    G.currWeight (S₁ ∪ S₂) n = G.currWeight S₁ n * G.currWeight S₂ n :=
  Finset.prod_union hdisj

lemma EdgeGraph.prod_ite_isOdd_edgeSpin (G : EdgeGraph V E) (S : Finset E)
    (n : CurrentConfig E) (σ : V → Bool) :
    ∏ e ∈ S, (if (n e).isOdd then G.edgeSpin e σ else 1) =
      ∏ x : V, spin (σ x) ^ G.degOdd S n x := by
  induction S using Finset.induction_on with
  | empty =>
    simp [EdgeGraph.degOdd, EdgeGraph.degBool]
  | insert e T he ih =>
    rw [Finset.prod_insert he, ih]
    have hdeg : ∀ x : V, G.degOdd (insert e T) n x =
        (if (n e).isOdd then (if G.u e = x then 1 else 0) + (if G.v e = x then 1 else 0) else 0) +
        G.degOdd T n x := fun x => G.degBool_insert he _ x
    simp_rw [hdeg]
    by_cases hodd : (n e).isOdd
    · simp only [hodd, ite_true, pow_add, Finset.prod_mul_distrib]
      have hsingle : ∀ w : V, (∏ x : V, spin (σ x) ^ (if w = x then 1 else 0)) = spin (σ w) := by
        intro w
        rw [Finset.prod_eq_single w]
        · simp
        · intro x _ hxw; simp [hxw.symm]
        · intro hw; exact absurd (Finset.mem_univ w) hw
      rw [hsingle (G.u e), hsingle (G.v e)]
      rfl
    · simp [hodd]

lemma EdgeGraph.exp_hamOn_eq_sum_curr (G : EdgeGraph V E) (S : Finset E) (σ : V → Bool) :
    Real.exp (G.hamOn S σ) =
    ∑ n : CurrentConfig E,
      if ∀ e ∉ S, n e = .closed then
        G.currWeight S n * ∏ x : V, spin (σ x) ^ G.degOdd S n x
      else 0 := by
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_supported_empty EdgeState.closed]
    simp [EdgeGraph.hamOn, EdgeGraph.currWeight, EdgeGraph.degOdd, EdgeGraph.degBool]
  | insert e₀ T he₀ ih =>
    have hins : insert e₀ T = {e₀} ∪ T := by ext e; simp
    have hdisj : Disjoint ({e₀} : Finset E) T := Finset.disjoint_singleton_left.mpr he₀
    rw [EdgeGraph.hamOn, Finset.sum_insert he₀, Real.exp_add]
    change Real.exp (G.K e₀ * G.edgeSpin e₀ σ) * Real.exp (G.hamOn T σ) = _
    simp_rw [← G.prod_ite_isOdd_edgeSpin]
    rw [hins, sum_supported_union_disjoint EdgeState.closed hdisj]
    have hrew : ∀ n₁ n₂ : CurrentConfig E,
        (if (∀ e ∉ ({e₀} : Finset E), n₁ e = .closed) ∧ (∀ e ∉ T, n₂ e = .closed)
         then G.currWeight ({e₀} ∪ T) (mergeOn {e₀} n₁ n₂) *
              ∏ e ∈ {e₀} ∪ T, (if (mergeOn {e₀} n₁ n₂ e).isOdd then G.edgeSpin e σ else 1)
         else 0) =
        (if ∀ e ∉ ({e₀} : Finset E), n₁ e = .closed then
           (n₁ e₀).weight (G.K e₀) * (if (n₁ e₀).isOdd then G.edgeSpin e₀ σ else 1)
         else 0) *
        (if ∀ e ∉ T, n₂ e = .closed then
           G.currWeight T n₂ * ∏ e ∈ T, (if (n₂ e).isOdd then G.edgeSpin e σ else 1)
         else 0) := by
      intro n₁ n₂
      by_cases h1 : ∀ e ∉ ({e₀} : Finset E), n₁ e = .closed <;>
        by_cases h2 : ∀ e ∉ T, n₂ e = .closed
      · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_left h2]
        rw [G.currWeight_union_disjoint hdisj, Finset.prod_union hdisj]
        have hw1 : G.currWeight {e₀} (mergeOn {e₀} n₁ n₂) = (n₁ e₀).weight (G.K e₀) := by
          simp [EdgeGraph.currWeight, mergeOn]
        have hw2 : G.currWeight T (mergeOn {e₀} n₁ n₂) = G.currWeight T n₂ :=
          G.currWeight_congr T fun e he => by
            have hne : e ≠ e₀ := fun h => he₀ (h ▸ he)
            simp [mergeOn, hne]
        have hp1 : (∏ e ∈ ({e₀} : Finset E),
            if (mergeOn {e₀} n₁ n₂ e).isOdd then G.edgeSpin e σ else 1) =
            if (n₁ e₀).isOdd then G.edgeSpin e₀ σ else 1 := by
          simp [mergeOn]
        have hp2 : (∏ e ∈ T, if (mergeOn {e₀} n₁ n₂ e).isOdd then G.edgeSpin e σ else 1) =
            ∏ e ∈ T, (if (n₂ e).isOdd then G.edgeSpin e σ else 1) :=
          Finset.prod_congr rfl fun e he => by
            have hne : e ≠ e₀ := fun h => he₀ (h ▸ he)
            simp [mergeOn, hne]
        rw [hw1, hw2, hp1, hp2]
        ring
      · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right h2, mul_zero]
      · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1, zero_mul]
      · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1, zero_mul]
    simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_mul]
    congr 1
    · rw [sum_supported_singleton EdgeState.closed e₀]
      simp only [Function.update_self]
      have hbeq : G.edgeSpin e₀ σ = spin (σ (G.u e₀) == σ (G.v e₀)) := by
        simp [EdgeGraph.edgeSpin, spin_beq]
      rw [hbeq, ← EdgeState.sum_spin_eq_exp]
    · rw [ih]
      refine Finset.sum_congr rfl fun n₂ _ => ?_
      split_ifs
      · rw [G.prod_ite_isOdd_edgeSpin]
      · rfl

lemma sum_bool_spin_pow (m : ℕ) :
    (∑ b : Bool, spin b ^ m) = if ¬ Odd m then (2 : ℝ) else 0 := by
  rw [Fintype.sum_bool]
  rcases Nat.even_or_odd m with h | h
  · have hno : ¬ Odd m := Nat.not_odd_iff_even.mpr h
    have hm1 : (-1 : ℝ) ^ m = 1 := h.neg_one_pow
    simp [spin, hno, hm1]
    norm_num
  · have hm1 : (-1 : ℝ) ^ m = -1 := h.neg_one_pow
    simp [spin, h, hm1]

lemma sum_spin_pow_univ (d : V → ℕ) :
    (∑ σ : V → Bool, ∏ x : V, spin (σ x) ^ d x) =
      if ∀ x : V, ¬ Odd (d x) then (2 : ℝ) ^ Fintype.card V else 0 := by
  rw [← Fintype.prod_sum (fun (x : V) (b : Bool) => spin b ^ d x)]
  simp_rw [sum_bool_spin_pow]
  split_ifs with hall
  · have hcongr : (∏ x : V, if ¬ Odd (d x) then (2 : ℝ) else 0) = ∏ _x : V, (2 : ℝ) :=
      Finset.prod_congr rfl fun x _ => ite_eq_left (hall x)
    rw [hcongr, Finset.prod_const, Finset.card_univ]
  · rw [not_forall] at hall
    obtain ⟨x₀, hx₀⟩ := hall
    rw [not_not] at hx₀
    exact Finset.prod_eq_zero (Finset.mem_univ x₀) (by simp [hx₀])

lemma sum_spin_pow_on_subset (I : Finset V) (σ : V → Bool) (d : V → ℕ) :
    (∑ τ : I → Bool, ∏ x : V, spin (if h : x ∈ I then τ ⟨x, h⟩ else σ x) ^ d x) =
    if ∀ x ∈ I, ¬ Odd (d x) then
      (2 : ℝ) ^ I.card * ∏ x ∈ Finset.univ \ I, spin (σ x) ^ d x
    else 0 := by
  have hsplit : ∀ τ : I → Bool,
      (∏ x : V, spin (if h : x ∈ I then τ ⟨x, h⟩ else σ x) ^ d x) =
      (∏ x ∈ Finset.univ \ I, spin (σ x) ^ d x) * (∏ u : I, spin (τ u) ^ d u.1) := by
    intro τ
    rw [← Finset.prod_sdiff (Finset.subset_univ I)]
    congr 1
    · refine Finset.prod_congr rfl fun x hx => ?_
      have hxI : x ∉ I := (Finset.mem_sdiff.mp hx).2
      simp [hxI]
    · rw [← Finset.prod_attach I]
      refine Finset.prod_congr rfl fun u _ => ?_
      simp [u.2]
  simp_rw [hsplit, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun (u : I) (b : Bool) => spin b ^ d u.1)]
  simp_rw [sum_bool_spin_pow]
  split_ifs with hall
  · have hcongr : (∏ u : I, if ¬ Odd (d u.1) then (2 : ℝ) else 0) = ∏ _u : I, (2 : ℝ) :=
      Finset.prod_congr rfl fun u _ => ite_eq_left (hall u.1 u.2)
    rw [hcongr, Finset.prod_const, Finset.card_univ, Fintype.card_coe, mul_comm]
  · rw [not_forall] at hall
    obtain ⟨x₀, hx₀⟩ := hall
    rw [not_imp, not_not] at hx₀
    have hz : (∏ u : I, if ¬ Odd (d u.1) then (2 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨x₀, hx₀.1⟩) (by simp [hx₀.2])
    rw [hz, mul_zero]

/-- Exterior boundary spin sign `∏_{x ∉ I} σ_x^{degOdd S n x}`. -/
def extSign (G : EdgeGraph V E) (I : Finset V) (S : Finset E)
    (n : CurrentConfig E) (σ : V → Bool) : ℝ :=
  ∏ x ∈ Finset.univ \ I, spin (σ x) ^ G.degOdd S n x

/-- Sourceless interior current condition on `(S, I)`. -/
def validCurr (G : EdgeGraph V E) (S : Finset E) (I : Finset V) (n : CurrentConfig E) : Prop :=
  (∀ e ∉ S, n e = .closed) ∧ (∀ x ∈ I, ¬ Odd (G.degOdd S n x))

lemma EdgeGraph.partFnOn_eq_sum_curr (G : EdgeGraph V E) (S : Finset E)
    (I : Finset V) (σ : V → Bool) :
    (2 : ℝ) ^ (-(I.card : ℤ)) * G.partFnOn S I σ =
    ∑ n : CurrentConfig E,
      if validCurr G S I n then G.currWeight S n * extSign G I S n σ else 0 := by
  unfold EdgeGraph.partFnOn
  simp_rw [G.exp_hamOn_eq_sum_curr]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hsupp : ∀ e ∉ S, n e = .closed
  · have hsum_τ :
        (∑ τ : I → Bool, if ∀ e ∉ S, n e = .closed then
          G.currWeight S n * ∏ x : V, spin (if h : x ∈ I then τ ⟨x, h⟩ else σ x) ^ G.degOdd S n x else 0) =
        G.currWeight S n * ∑ τ : I → Bool, ∏ x : V, spin (if h : x ∈ I then τ ⟨x, h⟩ else σ x) ^ G.degOdd S n x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => ite_eq_left hsupp
    rw [hsum_τ, sum_spin_pow_on_subset]
    unfold validCurr
    by_cases hpar : ∀ x ∈ I, ¬ Odd (G.degOdd S n x)
    · rw [ite_eq_left hpar, ite_eq_left ⟨hsupp, hpar⟩]
      change (2 : ℝ) ^ (-(I.card : ℤ)) * (G.currWeight S n * ((2 : ℝ) ^ I.card * extSign G I S n σ)) = _
      calc (2 : ℝ) ^ (-(I.card : ℤ)) * (G.currWeight S n * ((2 : ℝ) ^ I.card * extSign G I S n σ))
          = ((2 : ℝ) ^ (-(I.card : ℤ)) * (2 : ℝ) ^ I.card) * (G.currWeight S n * extSign G I S n σ) := by ring
        _ = G.currWeight S n * extSign G I S n σ := by rw [zpow_neg_nat_mul_pow, one_mul]
    · rw [ite_eq_right hpar, mul_zero, mul_zero, ite_eq_right (fun h => hpar h.2)]
  · have hsum_0 :
        (∑ τ : I → Bool, if ∀ e ∉ S, n e = .closed then
          G.currWeight S n * ∏ x : V, spin (if h : x ∈ I then τ ⟨x, h⟩ else σ x) ^ G.degOdd S n x else 0) = 0 :=
      Finset.sum_eq_zero fun _ _ => ite_eq_right hsupp
    rw [hsum_0, mul_zero]
    unfold validCurr
    rw [ite_eq_right (fun h => hsupp h.1)]

lemma EdgeGraph.partFnOn_spin_eq_sum_curr (G : EdgeGraph V E) (S : Finset E)
    (I : Finset V) {y : V} (hy : y ∈ I) (σ : V → Bool) :
    (2 : ℝ) ^ (-(I.card : ℤ)) *
      (∑ τ : I → Bool,
        Real.exp (G.hamOn S (fun x => if h : x ∈ I then τ ⟨x, h⟩ else σ x)) *
        spin (if h : y ∈ I then τ ⟨y, h⟩ else σ y)) =
    ∑ n : CurrentConfig E,
      if (∀ e ∉ S, n e = .closed) ∧ (∀ x ∈ I, Odd (G.degOdd S n x) ↔ x = y) then
        G.currWeight S n * extSign G I S n σ
      else 0 := by
  simp_rw [G.exp_hamOn_eq_sum_curr, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hsupp : ∀ e ∉ S, n e = .closed
  · let d : V → ℕ := fun x => G.degOdd S n x + if x = y then 1 else 0
    have hprod_d : ∀ τ : I → Bool,
        (∏ x : V, spin (if h : x ∈ I then τ ⟨x, h⟩ else σ x) ^ G.degOdd S n x) *
          spin (if h : y ∈ I then τ ⟨y, h⟩ else σ y) =
        ∏ x : V, spin (if h : x ∈ I then τ ⟨x, h⟩ else σ x) ^ d x := by
      intro τ
      have hsingle : spin (if h : y ∈ I then τ ⟨y, h⟩ else σ y) =
          ∏ x : V, spin (if h : x ∈ I then τ ⟨x, h⟩ else σ x) ^ (if x = y then 1 else 0) := by
        rw [Finset.prod_eq_single y]
        · simp
        · intro x _ hxy; simp [hxy]
        · intro h; exact absurd (Finset.mem_univ y) h
      rw [hsingle, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun x _ => (pow_add _ _ _).symm
    have hpar_iff : (∀ x ∈ I, ¬ Odd (d x)) ↔ (∀ x ∈ I, Odd (G.degOdd S n x) ↔ x = y) := by
      refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
      · have hx0 := h x hx
        dsimp [d] at hx0
        by_cases hxy : x = y
        · subst hxy
          simp only [ite_true, Nat.odd_add_one, not_not, iff_true] at hx0 ⊢
          exact hx0
        · simpa [hxy] using hx0
      · have hx0 := h x hx
        dsimp [d]
        by_cases hxy : x = y
        · subst hxy
          simp only [ite_true, Nat.odd_add_one, not_not]
          exact hx0.mpr rfl
        · simp only [hxy, ite_false, add_zero]
          exact fun ho => hxy (hx0.mp ho)
    have hext_d : (∏ x ∈ Finset.univ \ I, spin (σ x) ^ d x) = extSign G I S n σ := by
      refine Finset.prod_congr rfl fun x hx => ?_
      have hxy : x ≠ y := fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ hy)
      simp [d, hxy]
    have hpull : (∑ τ : I → Bool,
        (if ∀ e ∉ S, n e = .closed then
          G.currWeight S n * (∏ x : V, spin (if h : x ∈ I then τ ⟨x, h⟩ else σ x) ^ G.degOdd S n x)
         else 0) * spin (if h : y ∈ I then τ ⟨y, h⟩ else σ y)) =
        G.currWeight S n * ∑ τ : I → Bool, ∏ x : V, spin (if h : x ∈ I then τ ⟨x, h⟩ else σ x) ^ d x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [ite_eq_left hsupp, mul_assoc, hprod_d τ]
    rw [hpull, sum_spin_pow_on_subset, hext_d]
    by_cases hpar : ∀ x ∈ I, ¬ Odd (d x)
    · rw [ite_eq_left hpar, ite_eq_left ⟨hsupp, hpar_iff.mp hpar⟩]
      calc (2 : ℝ) ^ (-(I.card : ℤ)) * (G.currWeight S n * ((2 : ℝ) ^ I.card * extSign G I S n σ))
          = ((2 : ℝ) ^ (-(I.card : ℤ)) * (2 : ℝ) ^ I.card) * (G.currWeight S n * extSign G I S n σ) := by ring
        _ = G.currWeight S n * extSign G I S n σ := by rw [zpow_neg_nat_mul_pow, one_mul]
    · rw [ite_eq_right hpar, mul_zero, mul_zero, ite_eq_right (fun h => hpar (hpar_iff.mpr h.2))]
  · have hsum_0 : (∑ τ : I → Bool,
        (if ∀ e ∉ S, n e = .closed then
          G.currWeight S n * (∏ x : V, spin (if h : x ∈ I then τ ⟨x, h⟩ else σ x) ^ G.degOdd S n x)
         else 0) * spin (if h : y ∈ I then τ ⟨y, h⟩ else σ y)) = 0 :=
      Finset.sum_eq_zero fun _ _ => by rw [ite_eq_right hsupp, zero_mul]
    rw [hsum_0, mul_zero, ite_eq_right (fun h => hsupp h.1)]

lemma EdgeGraph.hasSources_fourier (G : EdgeGraph V E) (n : CurrentConfig E) (A : Finset V) :
    (if G.hasSources Finset.univ n A then (1 : ℝ) else 0) =
    (2 : ℝ) ^ (-(Fintype.card V : ℤ)) *
      ∑ σ : V → Bool, (∏ x ∈ A, spin (σ x)) * ∏ e : E, (if (n e).isOdd then G.edgeSpin e σ else 1) := by
  let d : V → ℕ := fun x => G.degOdd Finset.univ n x + if x ∈ A then 1 else 0
  have hprod_d : ∀ σ : V → Bool,
      (∏ x ∈ A, spin (σ x)) * (∏ e : E, if (n e).isOdd then G.edgeSpin e σ else 1) =
      ∏ x : V, spin (σ x) ^ d x := by
    intro σ
    rw [G.prod_ite_isOdd_edgeSpin]
    have hA : (∏ x ∈ A, spin (σ x)) = ∏ x : V, spin (σ x) ^ (if x ∈ A then 1 else 0) := by
      have huniv : (Finset.univ : Finset V) = A ∪ (Finset.univ \ A) :=
        (Finset.union_sdiff_of_subset (Finset.subset_univ A)).symm
      rw [huniv, Finset.prod_union Finset.disjoint_sdiff]
      have h1 : (∏ x ∈ A, spin (σ x) ^ (if x ∈ A then 1 else 0)) = ∏ x ∈ A, spin (σ x) :=
        Finset.prod_congr rfl fun x hx => by simp [hx]
      have h2 : (∏ x ∈ Finset.univ \ A, spin (σ x) ^ (if x ∈ A then 1 else 0)) = 1 :=
        Finset.prod_eq_one fun x hx => by simp [(Finset.mem_sdiff.mp hx).2]
      rw [h1, h2, mul_one]
    rw [hA, mul_comm, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun x _ => (pow_add _ _ _).symm
  simp_rw [hprod_d, sum_spin_pow_univ]
  have hiff : (∀ x : V, ¬ Odd (d x)) ↔ G.hasSources Finset.univ n A := by
    unfold EdgeGraph.hasSources
    refine ⟨fun h x => ?_, fun h x => ?_⟩
    · have hx := h x
      dsimp [d, EdgeGraph.degOdd, EdgeGraph.degBool] at hx
      by_cases hxA : x ∈ A
      · simp only [hxA, ite_true, Nat.odd_add_one, not_not, iff_true] at hx ⊢
        exact hx
      · simpa [hxA] using hx
    · have hx := h x
      dsimp [d, EdgeGraph.degOdd, EdgeGraph.degBool]
      by_cases hxA : x ∈ A
      · simp only [hxA, ite_true, Nat.odd_add_one, not_not]
        exact hx.mpr hxA
      · simp only [hxA, ite_false, add_zero]
        exact fun ho => hxA (hx.mp ho)
  by_cases hs : G.hasSources Finset.univ n A
  · rw [ite_eq_left hs, ite_eq_left (hiff.mpr hs), zpow_neg_nat_mul_pow]
  · rw [ite_eq_right hs, ite_eq_right (fun h => hs (hiff.mp h)), mul_zero]

/-! ### Step 4C: Finite `EdgeState` switching lemma for a single target vertex `{y}` -/

/-- Combined `(occupied, total parity)` state of `n₁(e) + n₂(e)`. -/
def EdgeState.combine (s₁ s₂ : EdgeState) : EdgeState :=
  if s₁.isOpen || s₂.isOpen then
    if xor s₁.isOdd s₂.isOdd then .openOdd else .openEven
  else .closed

/-- Combined two-current edge weight for a fixed `(combine s₁ s₂, s₁.isOdd)` fiber:
`1` for `.closed`, `sinh² K` for `.openEven`, and `sinh K cosh K` for `.openOdd`
(independent of `s₁.isOdd`!). -/
noncomputable def EdgeState.combinedWeight (K : ℝ) : EdgeState → ℝ
  | .closed => 1
  | .openEven => Real.sinh K ^ 2
  | .openOdd => Real.sinh K * Real.cosh K

lemma EdgeState.combine_isOpen (s₁ s₂ : EdgeState) :
    (EdgeState.combine s₁ s₂).isOpen = (s₁.isOpen || s₂.isOpen) := by
  cases s₁ <;> cases s₂ <;> rfl

lemma EdgeState.combine_isOdd (s₁ s₂ : EdgeState) :
    (EdgeState.combine s₁ s₂).isOdd = xor s₁.isOdd s₂.isOdd := by
  cases s₁ <;> cases s₂ <;> rfl

lemma EdgeState.isOdd_right_of_combine (s₁ s₂ : EdgeState) :
    s₂.isOdd = xor s₁.isOdd (EdgeState.combine s₁ s₂).isOdd := by
  cases s₁ <;> cases s₂ <;> rfl

lemma EdgeState.single_edge_fiber_sum (K : ℝ) (F : EdgeState → Bool → ℝ) :
    (∑ s₁ : EdgeState, ∑ s₂ : EdgeState,
      s₁.weight K * s₂.weight K * F (EdgeState.combine s₁ s₂) s₁.isOdd) =
    ∑ m₀ : EdgeState, ∑ b₀ : Bool,
      if m₀ = .closed → b₀ = false then m₀.combinedWeight K * F m₀ b₀ else 0 := by
  have huniv : (Finset.univ : Finset EdgeState) = {.closed, .openEven, .openOdd} := rfl
  rw [huniv]
  simp only [Fintype.sum_bool, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.sum_singleton, reduceCtorEq, or_self, not_false_eq_true, EdgeState.combine,
    EdgeState.isOpen, EdgeState.isOdd, EdgeState.weight, EdgeState.combinedWeight,
    Bool.false_eq_true, Bool.or_false, Bool.or_true, ite_true, ite_false,
    forall_true_left, IsEmpty.forall_iff]
  change 1 * 1 * F .closed false +
      (1 * (Real.cosh K - 1) * F .openEven false + 1 * Real.sinh K * F .openOdd false) +
      (((Real.cosh K - 1) * 1 * F .openEven false +
        ((Real.cosh K - 1) * (Real.cosh K - 1) * F .openEven false +
         (Real.cosh K - 1) * Real.sinh K * F .openOdd false)) +
       (Real.sinh K * 1 * F .openOdd true +
        (Real.sinh K * (Real.cosh K - 1) * F .openOdd true +
         Real.sinh K * Real.sinh K * F .openEven true))) =
    (0 + 1 * F .closed false) +
      ((Real.sinh K ^ 2 * F .openEven true + Real.sinh K ^ 2 * F .openEven false) +
       (Real.sinh K * Real.cosh K * F .openOdd true + Real.sinh K * Real.cosh K * F .openOdd false))
  have hcs : Real.cosh K ^ 2 = 1 + Real.sinh K ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq K]
  calc 1 * 1 * F .closed false +
        (1 * (Real.cosh K - 1) * F .openEven false + 1 * Real.sinh K * F .openOdd false) +
        (((Real.cosh K - 1) * 1 * F .openEven false +
          ((Real.cosh K - 1) * (Real.cosh K - 1) * F .openEven false +
           (Real.cosh K - 1) * Real.sinh K * F .openOdd false)) +
         (Real.sinh K * 1 * F .openOdd true +
          (Real.sinh K * (Real.cosh K - 1) * F .openOdd true +
           Real.sinh K * Real.sinh K * F .openEven true)))
      = F .closed false + (Real.cosh K ^ 2 - 1) * F .openEven false +
        Real.sinh K ^ 2 * F .openEven true +
        Real.sinh K * Real.cosh K * F .openOdd true +
        Real.sinh K * Real.cosh K * F .openOdd false := by ring
    _ = (0 + 1 * F .closed false) +
        ((Real.sinh K ^ 2 * F .openEven true + Real.sinh K ^ 2 * F .openEven false) +
         (Real.sinh K * Real.cosh K * F .openOdd true + Real.sinh K * Real.cosh K * F .openOdd false)) := by
      rw [hcs]; ring

lemma EdgeGraph.sum_curr_pair_fiber (G : EdgeGraph V E) (S : Finset E)
    (Φ : CurrentConfig E → (E → Bool) → (E → Bool) → ℝ) :
    (∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
      if (∀ e ∉ S, n₁ e = .closed) ∧ (∀ e ∉ S, n₂ e = .closed) then
        G.currWeight S n₁ * G.currWeight S n₂ *
          Φ (fun e => EdgeState.combine (n₁ e) (n₂ e)) (fun e => (n₁ e).isOdd) (fun e => (n₂ e).isOdd)
      else 0) =
    ∑ m : CurrentConfig E, ∑ b₁ : E → Bool,
      if (∀ e ∉ S, m e = .closed) ∧ (∀ e, m e = .closed → b₁ e = false) then
        (∏ e ∈ S, (m e).combinedWeight (G.K e)) *
          Φ m b₁ (fun e => xor (b₁ e) (m e).isOdd)
      else 0 := by
  induction S using Finset.induction_on generalizing Φ with
  | empty =>
    have hlhs : (∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
        if (∀ e ∉ (∅ : Finset E), n₁ e = .closed) ∧ (∀ e ∉ (∅ : Finset E), n₂ e = .closed) then
          G.currWeight ∅ n₁ * G.currWeight ∅ n₂ *
            Φ (fun e => EdgeState.combine (n₁ e) (n₂ e)) (fun e => (n₁ e).isOdd) (fun e => (n₂ e).isOdd)
        else 0) = Φ (fun _ => .closed) (fun _ => false) (fun _ => false) := by
      have hsplit : ∀ n₁ : CurrentConfig E,
          (∑ n₂ : CurrentConfig E,
            if (∀ e ∉ (∅ : Finset E), n₁ e = .closed) ∧ (∀ e ∉ (∅ : Finset E), n₂ e = .closed) then
              G.currWeight ∅ n₁ * G.currWeight ∅ n₂ *
                Φ (fun e => EdgeState.combine (n₁ e) (n₂ e)) (fun e => (n₁ e).isOdd) (fun e => (n₂ e).isOdd)
            else 0) =
          if ∀ e ∉ (∅ : Finset E), n₁ e = .closed then
            G.currWeight ∅ n₁ * G.currWeight ∅ (fun _ => .closed) *
              Φ (fun e => EdgeState.combine (n₁ e) .closed) (fun e => (n₁ e).isOdd) (fun _ => false)
          else 0 := by
        intro n₁
        split_ifs with h1
        · have hrew1 :
              (∑ n₂ : CurrentConfig E,
                if (∀ e ∉ (∅ : Finset E), n₁ e = .closed) ∧ (∀ e ∉ (∅ : Finset E), n₂ e = .closed) then
                  G.currWeight ∅ n₁ * G.currWeight ∅ n₂ *
                    Φ (fun e => EdgeState.combine (n₁ e) (n₂ e)) (fun e => (n₁ e).isOdd) (fun e => (n₂ e).isOdd)
                else 0) =
              ∑ n₂ : CurrentConfig E,
                if ∀ e ∉ (∅ : Finset E), n₂ e = .closed then
                  G.currWeight ∅ n₁ * G.currWeight ∅ n₂ *
                    Φ (fun e => EdgeState.combine (n₁ e) (n₂ e)) (fun e => (n₁ e).isOdd) (fun e => (n₂ e).isOdd)
                else 0 := by
            refine Finset.sum_congr rfl fun n₂ _ => ?_
            by_cases h2 : ∀ e ∉ (∅ : Finset E), n₂ e = .closed
            · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h2]
            · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right h2]
          rw [hrew1]
          exact sum_supported_empty EdgeState.closed _
        · refine Finset.sum_eq_zero fun n₂ _ => ?_
          split_ifs with h12
          · exact absurd h12.1 h1
          · rfl
      simp_rw [hsplit]
      rw [sum_supported_empty EdgeState.closed]
      simp [EdgeGraph.currWeight, EdgeState.combine, EdgeState.isOpen, EdgeState.isOdd]
    have hrhs : (∑ m : CurrentConfig E, ∑ b₁ : E → Bool,
        if (∀ e ∉ (∅ : Finset E), m e = .closed) ∧ (∀ e, m e = .closed → b₁ e = false) then
          (∏ e ∈ (∅ : Finset E), (m e).combinedWeight (G.K e)) *
            Φ m b₁ (fun e => xor (b₁ e) (m e).isOdd)
        else 0) = Φ (fun _ => .closed) (fun _ => false) (fun _ => false) := by
      have hsplit : ∀ m : CurrentConfig E,
          (∑ b₁ : E → Bool,
            if (∀ e ∉ (∅ : Finset E), m e = .closed) ∧ (∀ e, m e = .closed → b₁ e = false) then
              (∏ e ∈ (∅ : Finset E), (m e).combinedWeight (G.K e)) *
                Φ m b₁ (fun e => xor (b₁ e) (m e).isOdd)
            else 0) =
          if ∀ e ∉ (∅ : Finset E), m e = .closed then
            Φ m (fun _ => false) (fun e => (m e).isOdd)
          else 0 := by
        intro m
        split_ifs with hm
        · have hrew_m :
              (∑ b₁ : E → Bool,
                if (∀ e ∉ (∅ : Finset E), m e = .closed) ∧ (∀ e, m e = .closed → b₁ e = false) then
                  (∏ e ∈ (∅ : Finset E), (m e).combinedWeight (G.K e)) *
                    Φ m b₁ (fun e => xor (b₁ e) (m e).isOdd)
                else 0) =
              ∑ b₁ : E → Bool,
                if ∀ e ∉ (∅ : Finset E), b₁ e = false then
                  Φ m b₁ (fun e => xor (b₁ e) (m e).isOdd)
                else 0 := by
            refine Finset.sum_congr rfl fun b₁ _ => ?_
            have hiff : ((∀ e ∉ (∅ : Finset E), m e = .closed) ∧ (∀ e, m e = .closed → b₁ e = false)) ↔
                (∀ e ∉ (∅ : Finset E), b₁ e = false) :=
              ⟨fun ⟨_, hb⟩ e _ => hb e (hm e (Finset.notMem_empty e)),
               fun hb => ⟨hm, fun e _ => hb e (Finset.notMem_empty e)⟩⟩
            rw [Finset.prod_empty, one_mul]
            exact if_congr hiff rfl rfl
          rw [hrew_m, sum_supported_empty false]
          simp
        · refine Finset.sum_eq_zero fun b₁ _ => ?_
          split_ifs with h12
          · exact absurd h12.1 hm
          · rfl
      simp_rw [hsplit]
      rw [sum_supported_empty EdgeState.closed]
      simp [EdgeState.isOdd]
    rw [hlhs, hrhs]
  | insert e₀ T he₀ ih =>
    have hins : insert e₀ T = {e₀} ∪ T := by ext e; simp
    have hdisj : Disjoint ({e₀} : Finset E) T := Finset.disjoint_singleton_left.mpr he₀
    -- Split `n₁` and `n₂` into `{e₀}` and `T`.
    have hlhs :
        (∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
          if (∀ e ∉ insert e₀ T, n₁ e = .closed) ∧ (∀ e ∉ insert e₀ T, n₂ e = .closed) then
            G.currWeight (insert e₀ T) n₁ * G.currWeight (insert e₀ T) n₂ *
              Φ (fun e => EdgeState.combine (n₁ e) (n₂ e)) (fun e => (n₁ e).isOdd) (fun e => (n₂ e).isOdd)
          else 0) =
        ∑ s₁ : EdgeState, ∑ s₂ : EdgeState,
          s₁.weight (G.K e₀) * s₂.weight (G.K e₀) *
            ∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
              if (∀ e ∉ T, n₁ e = .closed) ∧ (∀ e ∉ T, n₂ e = .closed) then
                G.currWeight T n₁ * G.currWeight T n₂ *
                  Φ (Function.update (fun e => EdgeState.combine (n₁ e) (n₂ e)) e₀ (EdgeState.combine s₁ s₂))
                    (Function.update (fun e => (n₁ e).isOdd) e₀ s₁.isOdd)
                    (Function.update (fun e => (n₂ e).isOdd) e₀ s₂.isOdd)
              else 0 := by
      have hstep1 : ∀ n₁ : CurrentConfig E,
          (∑ n₂ : CurrentConfig E,
            if (∀ e ∉ insert e₀ T, n₁ e = .closed) ∧ (∀ e ∉ insert e₀ T, n₂ e = .closed) then
              G.currWeight (insert e₀ T) n₁ * G.currWeight (insert e₀ T) n₂ *
                Φ (fun e => EdgeState.combine (n₁ e) (n₂ e)) (fun e => (n₁ e).isOdd) (fun e => (n₂ e).isOdd)
            else 0) =
          if ∀ e ∉ insert e₀ T, n₁ e = .closed then
            ∑ s₂ : EdgeState, ∑ n₂ : CurrentConfig E,
              if ∀ e ∉ T, n₂ e = .closed then
                G.currWeight (insert e₀ T) n₁ * (s₂.weight (G.K e₀) * G.currWeight T n₂) *
                  Φ (fun e => EdgeState.combine (n₁ e) (Function.update n₂ e₀ s₂ e))
                    (fun e => (n₁ e).isOdd)
                    (fun e => (Function.update n₂ e₀ s₂ e).isOdd)
              else 0
          else 0 := by
        intro n₁
        split_ifs with h1
        · have hrew1 :
              (∑ n₂ : CurrentConfig E,
                if (∀ e ∉ insert e₀ T, n₁ e = .closed) ∧ (∀ e ∉ insert e₀ T, n₂ e = .closed) then
                  G.currWeight (insert e₀ T) n₁ * G.currWeight (insert e₀ T) n₂ *
                    Φ (fun e => EdgeState.combine (n₁ e) (n₂ e)) (fun e => (n₁ e).isOdd) (fun e => (n₂ e).isOdd)
                else 0) =
              ∑ n₂ : CurrentConfig E,
                if ∀ e ∉ ({e₀} ∪ T : Finset E), n₂ e = .closed then
                  G.currWeight ({e₀} ∪ T) n₁ * G.currWeight ({e₀} ∪ T) n₂ *
                    Φ (fun e => EdgeState.combine (n₁ e) (n₂ e)) (fun e => (n₁ e).isOdd) (fun e => (n₂ e).isOdd)
                else 0 := by
            have h1_u : ∀ e ∉ ({e₀} ∪ T : Finset E), n₁ e = .closed := by rwa [← hins]
            rw [← hins]
            exact Finset.sum_congr rfl fun n₂ _ => if_congr ⟨fun h => h.2, fun h => ⟨h1_u, h⟩⟩ rfl rfl
          rw [hrew1, sum_supported_union_disjoint EdgeState.closed hdisj]
          have h2eq : ∀ u₂ n₂ : CurrentConfig E,
              (if (∀ e ∉ ({e₀} : Finset E), u₂ e = .closed) ∧ (∀ e ∉ T, n₂ e = .closed) then
                G.currWeight ({e₀} ∪ T) n₁ * G.currWeight ({e₀} ∪ T) (mergeOn {e₀} u₂ n₂) *
                  Φ (fun e => EdgeState.combine (n₁ e) (mergeOn {e₀} u₂ n₂ e))
                    (fun e => (n₁ e).isOdd) (fun e => (mergeOn {e₀} u₂ n₂ e).isOdd)
              else 0) =
              if ∀ e ∉ ({e₀} : Finset E), u₂ e = .closed then
                if ∀ e ∉ T, n₂ e = .closed then
                  G.currWeight ({e₀} ∪ T) n₁ * ((u₂ e₀).weight (G.K e₀) * G.currWeight T n₂) *
                    Φ (fun e => EdgeState.combine (n₁ e) (Function.update n₂ e₀ (u₂ e₀) e))
                      (fun e => (n₁ e).isOdd) (fun e => (Function.update n₂ e₀ (u₂ e₀) e).isOdd)
                else 0
              else 0 := by
            intro u₂ n₂
            by_cases hu₂ : ∀ e ∉ ({e₀} : Finset E), u₂ e = .closed <;>
              by_cases hn₂ : ∀ e ∉ T, n₂ e = .closed
            · rw [ite_eq_left ⟨hu₂, hn₂⟩, ite_eq_left hu₂, ite_eq_left hn₂]
              have hmerge : mergeOn {e₀} u₂ n₂ = Function.update n₂ e₀ (u₂ e₀) := by
                funext e; by_cases he : e = e₀ <;> simp [mergeOn, he]
              have hcw : G.currWeight ({e₀} ∪ T) (Function.update n₂ e₀ (u₂ e₀)) =
                  (u₂ e₀).weight (G.K e₀) * G.currWeight T n₂ := by
                rw [G.currWeight_union_disjoint hdisj]
                congr 1
                · simp [EdgeGraph.currWeight]
                · exact G.currWeight_congr T fun e he => by
                    have hne : e ≠ e₀ := fun h => he₀ (h ▸ he)
                    simp [hne]
              rw [hmerge, hcw]
            · rw [ite_eq_right (fun h => hn₂ h.2), ite_eq_left hu₂, ite_eq_right hn₂]
            · rw [ite_eq_right (fun h => hu₂ h.1), ite_eq_right hu₂]
            · rw [ite_eq_right (fun h => hu₂ h.1), ite_eq_right hu₂]
          simp_rw [h2eq]
          have hpull : (∑ u₂ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
              if ∀ e ∉ ({e₀} : Finset E), u₂ e = .closed then
                if ∀ e ∉ T, n₂ e = .closed then
                  G.currWeight ({e₀} ∪ T) n₁ * ((u₂ e₀).weight (G.K e₀) * G.currWeight T n₂) *
                    Φ (fun e => EdgeState.combine (n₁ e) (Function.update n₂ e₀ (u₂ e₀) e))
                      (fun e => (n₁ e).isOdd) (fun e => (Function.update n₂ e₀ (u₂ e₀) e).isOdd)
                else 0
              else 0) =
              ∑ u₂ : CurrentConfig E, if ∀ e ∉ ({e₀} : Finset E), u₂ e = .closed then
                ∑ n₂ : CurrentConfig E, if ∀ e ∉ T, n₂ e = .closed then
                  G.currWeight ({e₀} ∪ T) n₁ * ((u₂ e₀).weight (G.K e₀) * G.currWeight T n₂) *
                    Φ (fun e => EdgeState.combine (n₁ e) (Function.update n₂ e₀ (u₂ e₀) e))
                      (fun e => (n₁ e).isOdd) (fun e => (Function.update n₂ e₀ (u₂ e₀) e).isOdd)
                else 0
              else 0 :=
            Finset.sum_congr rfl fun u₂ _ => by
              by_cases hu₂ : ∀ e ∉ ({e₀} : Finset E), u₂ e = .closed
              · simp only [ite_eq_left hu₂]
              · simp only [ite_eq_right hu₂, Finset.sum_const_zero]
          rw [hpull, sum_supported_singleton EdgeState.closed e₀]
          simp only [Function.update_self, hins]
        · refine Finset.sum_eq_zero fun n₂ _ => ?_
          split_ifs with h12
          · exact absurd h12.1 h1
          · rfl
      simp_rw [hstep1]
      rw [hins, sum_supported_union_disjoint EdgeState.closed hdisj]
      have h1eq : ∀ u₁ n₁ : CurrentConfig E,
          (if (∀ e ∉ ({e₀} : Finset E), u₁ e = .closed) ∧ (∀ e ∉ T, n₁ e = .closed) then
            ∑ s₂ : EdgeState, ∑ n₂ : CurrentConfig E,
              if ∀ e ∉ T, n₂ e = .closed then
                G.currWeight ({e₀} ∪ T) (mergeOn {e₀} u₁ n₁) * (s₂.weight (G.K e₀) * G.currWeight T n₂) *
                  Φ (fun e => EdgeState.combine (mergeOn {e₀} u₁ n₁ e) (Function.update n₂ e₀ s₂ e))
                    (fun e => (mergeOn {e₀} u₁ n₁ e).isOdd)
                    (fun e => (Function.update n₂ e₀ s₂ e).isOdd)
              else 0
          else 0) =
          if ∀ e ∉ ({e₀} : Finset E), u₁ e = .closed then
            if ∀ e ∉ T, n₁ e = .closed then
              ∑ s₂ : EdgeState, ∑ n₂ : CurrentConfig E,
                if ∀ e ∉ T, n₂ e = .closed then
                  ((u₁ e₀).weight (G.K e₀) * G.currWeight T n₁) * (s₂.weight (G.K e₀) * G.currWeight T n₂) *
                    Φ (Function.update (fun e => EdgeState.combine (n₁ e) (n₂ e)) e₀ (EdgeState.combine (u₁ e₀) s₂))
                      (Function.update (fun e => (n₁ e).isOdd) e₀ (u₁ e₀).isOdd)
                      (Function.update (fun e => (n₂ e).isOdd) e₀ s₂.isOdd)
                else 0
            else 0
          else 0 := by
        intro u₁ n₁
        by_cases hu₁ : ∀ e ∉ ({e₀} : Finset E), u₁ e = .closed <;>
          by_cases hn₁ : ∀ e ∉ T, n₁ e = .closed
        · have hmerge : mergeOn {e₀} u₁ n₁ = Function.update n₁ e₀ (u₁ e₀) := by
            funext e; by_cases he : e = e₀ <;> simp [mergeOn, he]
          have hcw : G.currWeight ({e₀} ∪ T) (Function.update n₁ e₀ (u₁ e₀)) =
              (u₁ e₀).weight (G.K e₀) * G.currWeight T n₁ := by
            rw [G.currWeight_union_disjoint hdisj]
            congr 1
            · simp [EdgeGraph.currWeight]
            · exact G.currWeight_congr T fun e he => by
                have hne : e ≠ e₀ := fun h => he₀ (h ▸ he)
                simp [hne]
          rw [ite_eq_left ⟨hu₁, hn₁⟩, ite_eq_left hu₁, ite_eq_left hn₁, hmerge]
          refine Finset.sum_congr rfl fun s₂ _ => Finset.sum_congr rfl fun n₂ _ => ?_
          split_ifs
          · rw [hcw]
            congr 2
            · funext e; by_cases he : e = e₀ <;> simp [he]
            · funext e; by_cases he : e = e₀ <;> simp [he]
            · funext e; by_cases he : e = e₀ <;> simp [he]
          · rfl
        · rw [ite_eq_right (fun h => hn₁ h.2), ite_eq_left hu₁, ite_eq_right hn₁]
        · rw [ite_eq_right (fun h => hu₁ h.1), ite_eq_right hu₁]
        · rw [ite_eq_right (fun h => hu₁ h.1), ite_eq_right hu₁]
      simp_rw [h1eq]
      have hpull1 : (∑ u₁ : CurrentConfig E, ∑ n₁ : CurrentConfig E,
          if ∀ e ∉ ({e₀} : Finset E), u₁ e = .closed then
            if ∀ e ∉ T, n₁ e = .closed then
              ∑ s₂ : EdgeState, ∑ n₂ : CurrentConfig E,
                if ∀ e ∉ T, n₂ e = .closed then
                  ((u₁ e₀).weight (G.K e₀) * G.currWeight T n₁) * (s₂.weight (G.K e₀) * G.currWeight T n₂) *
                    Φ (Function.update (fun e => EdgeState.combine (n₁ e) (n₂ e)) e₀ (EdgeState.combine (u₁ e₀) s₂))
                      (Function.update (fun e => (n₁ e).isOdd) e₀ (u₁ e₀).isOdd)
                      (Function.update (fun e => (n₂ e).isOdd) e₀ s₂.isOdd)
                else 0
            else 0
          else 0) =
          ∑ u₁ : CurrentConfig E, if ∀ e ∉ ({e₀} : Finset E), u₁ e = .closed then
            ∑ n₁ : CurrentConfig E, if ∀ e ∉ T, n₁ e = .closed then
              ∑ s₂ : EdgeState, ∑ n₂ : CurrentConfig E,
                if ∀ e ∉ T, n₂ e = .closed then
                  ((u₁ e₀).weight (G.K e₀) * G.currWeight T n₁) * (s₂.weight (G.K e₀) * G.currWeight T n₂) *
                    Φ (Function.update (fun e => EdgeState.combine (n₁ e) (n₂ e)) e₀ (EdgeState.combine (u₁ e₀) s₂))
                      (Function.update (fun e => (n₁ e).isOdd) e₀ (u₁ e₀).isOdd)
                      (Function.update (fun e => (n₂ e).isOdd) e₀ s₂.isOdd)
                else 0
            else 0
          else 0 :=
        Finset.sum_congr rfl fun u₁ _ => by
          by_cases hu₁ : ∀ e ∉ ({e₀} : Finset E), u₁ e = .closed
          · simp only [ite_eq_left hu₁]
          · simp only [ite_eq_right hu₁, Finset.sum_const_zero]
      rw [hpull1, sum_supported_singleton EdgeState.closed e₀]
      simp only [Function.update_self]
      refine Finset.sum_congr rfl fun s₁ _ => ?_
      have hcomm :
          (∑ n₁ : CurrentConfig E, if ∀ e ∉ T, n₁ e = .closed then
            ∑ s₂ : EdgeState, ∑ n₂ : CurrentConfig E,
              if ∀ e ∉ T, n₂ e = .closed then
                (s₁.weight (G.K e₀) * G.currWeight T n₁) * (s₂.weight (G.K e₀) * G.currWeight T n₂) *
                  Φ (Function.update (fun e => EdgeState.combine (n₁ e) (n₂ e)) e₀ (EdgeState.combine s₁ s₂))
                    (Function.update (fun e => (n₁ e).isOdd) e₀ s₁.isOdd)
                    (Function.update (fun e => (n₂ e).isOdd) e₀ s₂.isOdd)
              else 0
          else 0) =
          ∑ n₁ : CurrentConfig E, ∑ s₂ : EdgeState, ∑ n₂ : CurrentConfig E,
            if (∀ e ∉ T, n₁ e = .closed) ∧ (∀ e ∉ T, n₂ e = .closed) then
              (s₁.weight (G.K e₀) * s₂.weight (G.K e₀)) *
                (G.currWeight T n₁ * G.currWeight T n₂ *
                  Φ (Function.update (fun e => EdgeState.combine (n₁ e) (n₂ e)) e₀ (EdgeState.combine s₁ s₂))
                    (Function.update (fun e => (n₁ e).isOdd) e₀ s₁.isOdd)
                    (Function.update (fun e => (n₂ e).isOdd) e₀ s₂.isOdd))
            else 0 := by
        refine Finset.sum_congr rfl fun n₁ _ => ?_
        by_cases hn₁ : ∀ e ∉ T, n₁ e = .closed
        · rw [ite_eq_left hn₁]
          refine Finset.sum_congr rfl fun s₂ _ => Finset.sum_congr rfl fun n₂ _ => ?_
          by_cases hn₂ : ∀ e ∉ T, n₂ e = .closed
          · rw [ite_eq_left hn₂, ite_eq_left ⟨hn₁, hn₂⟩]; ring
          · rw [ite_eq_right hn₂, ite_eq_right (fun h => hn₂ h.2)]
        · rw [ite_eq_right hn₁]
          exact (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            ite_eq_right fun h => hn₁ h.1).symm
      rw [hcomm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n₂ _ => ?_
      split_ifs <;> ring
    rw [hlhs]
    -- Apply IH on `T` for each `(s₁, s₂)` and use `EdgeState.single_edge_fiber_sum` at `e₀`.
    have hih : ∀ s₁ s₂ : EdgeState,
        (∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
          if (∀ e ∉ T, n₁ e = .closed) ∧ (∀ e ∉ T, n₂ e = .closed) then
            G.currWeight T n₁ * G.currWeight T n₂ *
              Φ (Function.update (fun e => EdgeState.combine (n₁ e) (n₂ e)) e₀ (EdgeState.combine s₁ s₂))
                (Function.update (fun e => (n₁ e).isOdd) e₀ s₁.isOdd)
                (Function.update (fun e => (n₂ e).isOdd) e₀ s₂.isOdd)
          else 0) =
        ∑ m' : CurrentConfig E, ∑ b₁' : E → Bool,
          if (∀ e ∉ T, m' e = .closed) ∧ (∀ e, m' e = .closed → b₁' e = false) then
            (∏ e ∈ T, (m' e).combinedWeight (G.K e)) *
              Φ (Function.update m' e₀ (EdgeState.combine s₁ s₂))
                (Function.update b₁' e₀ s₁.isOdd)
                (fun e => xor (Function.update b₁' e₀ s₁.isOdd e)
                              (Function.update m' e₀ (EdgeState.combine s₁ s₂) e).isOdd)
          else 0 := by
      intro s₁ s₂
      rw [ih (fun m' b₁' b₂' =>
        Φ (Function.update m' e₀ (EdgeState.combine s₁ s₂))
          (Function.update b₁' e₀ s₁.isOdd)
          (Function.update b₂' e₀ s₂.isOdd))]
      refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun b₁' _ => ?_
      split_ifs
      · congr 2
        funext e
        by_cases he : e = e₀
        · subst he
          simp only [Function.update_self]
          exact EdgeState.isOdd_right_of_combine s₁ s₂
        · simp [he]
      · rfl
    simp_rw [hih]
    -- Now split the RHS over `(m₀, m')` on `{e₀} ∪ T` and `(b₀, b₁')` on `{e₀} ∪ T`.
    have hrhs :
        (∑ m : CurrentConfig E, ∑ b₁ : E → Bool,
          if (∀ e ∉ insert e₀ T, m e = .closed) ∧ (∀ e, m e = .closed → b₁ e = false) then
            (∏ e ∈ insert e₀ T, (m e).combinedWeight (G.K e)) *
              Φ m b₁ (fun e => xor (b₁ e) (m e).isOdd)
          else 0) =
        ∑ m' : CurrentConfig E, ∑ b₁' : E → Bool,
          if (∀ e ∉ T, m' e = .closed) ∧ (∀ e, m' e = .closed → b₁' e = false) then
            (∏ e ∈ T, (m' e).combinedWeight (G.K e)) *
              ∑ m₀ : EdgeState, ∑ b₀ : Bool,
                if m₀ = .closed → b₀ = false then
                  m₀.combinedWeight (G.K e₀) *
                    Φ (Function.update m' e₀ m₀) (Function.update b₁' e₀ b₀)
                      (fun e => xor (Function.update b₁' e₀ b₀ e) (Function.update m' e₀ m₀ e).isOdd)
                else 0
          else 0 := by
      have hbm : ∀ m : CurrentConfig E,
          (∑ b₁ : E → Bool,
            if (∀ e ∉ insert e₀ T, m e = .closed) ∧ (∀ e, m e = .closed → b₁ e = false) then
              (∏ e ∈ insert e₀ T, (m e).combinedWeight (G.K e)) *
                Φ m b₁ (fun e => xor (b₁ e) (m e).isOdd)
            else 0) =
          if ∀ e ∉ insert e₀ T, m e = .closed then
            ∑ b₀ : Bool, ∑ b₁' : E → Bool,
              if (∀ e ∉ T, b₁' e = false) ∧ (∀ e ∈ T, m e = .closed → b₁' e = false) ∧
                 (m e₀ = .closed → b₀ = false) then
                (∏ e ∈ insert e₀ T, (m e).combinedWeight (G.K e)) *
                  Φ m (Function.update b₁' e₀ b₀) (fun e => xor (Function.update b₁' e₀ b₀ e) (m e).isOdd)
              else 0
          else 0 := by
        intro m
        split_ifs with hm
        · have hsupp_b : ∀ b₁ : E → Bool,
              ((∀ e ∉ insert e₀ T, m e = .closed) ∧ (∀ e, m e = .closed → b₁ e = false)) ↔
              (∀ e ∉ ({e₀} ∪ T : Finset E), b₁ e = false) ∧ (∀ e ∈ T, m e = .closed → b₁ e = false) ∧
                (m e₀ = .closed → b₁ e₀ = false) := fun b₁ => by
            rw [← hins]
            exact ⟨fun ⟨_, hb⟩ => ⟨fun e he => hb e (hm e he), fun e _ he => hb e he, hb e₀⟩,
                   fun ⟨hb1, hb2, hb0⟩ => ⟨hm, fun e hme => by
                     by_cases he : e = e₀
                     · subst he; exact hb0 hme
                     · by_cases heT : e ∈ T
                       · exact hb2 e heT hme
                       · exact hb1 e (by simp [he, heT])⟩⟩
          have hrew_b : (∑ b₁ : E → Bool,
              if (∀ e ∉ insert e₀ T, m e = .closed) ∧ (∀ e, m e = .closed → b₁ e = false) then
                (∏ e ∈ insert e₀ T, (m e).combinedWeight (G.K e)) *
                  Φ m b₁ (fun e => xor (b₁ e) (m e).isOdd)
              else 0) =
              ∑ b₁ : E → Bool, if ∀ e ∉ ({e₀} ∪ T : Finset E), b₁ e = false then
                if (∀ e ∈ T, m e = .closed → b₁ e = false) ∧ (m e₀ = .closed → b₁ e₀ = false) then
                  (∏ e ∈ insert e₀ T, (m e).combinedWeight (G.K e)) *
                    Φ m b₁ (fun e => xor (b₁ e) (m e).isOdd)
                else 0
              else 0 :=
            Finset.sum_congr rfl fun b₁ _ => by
              have hs := hsupp_b b₁
              by_cases hb1 : ∀ e ∉ ({e₀} ∪ T : Finset E), b₁ e = false <;>
                by_cases hb2 : (∀ e ∈ T, m e = .closed → b₁ e = false) ∧ (m e₀ = .closed → b₁ e₀ = false)
              · rw [ite_eq_left (hs.mpr ⟨hb1, hb2.1, hb2.2⟩), ite_eq_left hb1, ite_eq_left hb2]
              · rw [ite_eq_right (fun h => hb2 ⟨(hs.mp h).2.1, (hs.mp h).2.2⟩), ite_eq_left hb1, ite_eq_right hb2]
              · rw [ite_eq_right (fun h => hb1 (hs.mp h).1), ite_eq_right hb1]
              · rw [ite_eq_right (fun h => hb1 (hs.mp h).1), ite_eq_right hb1]
          rw [hrew_b, sum_supported_union_disjoint false hdisj]
          have h2b : ∀ u₀ b₁' : E → Bool,
              (if (∀ e ∉ ({e₀} : Finset E), u₀ e = false) ∧ (∀ e ∉ T, b₁' e = false) then
                if (∀ e ∈ T, m e = .closed → mergeOn {e₀} u₀ b₁' e = false) ∧
                   (m e₀ = .closed → mergeOn {e₀} u₀ b₁' e₀ = false) then
                  (∏ e ∈ insert e₀ T, (m e).combinedWeight (G.K e)) *
                    Φ m (mergeOn {e₀} u₀ b₁') (fun e => xor (mergeOn {e₀} u₀ b₁' e) (m e).isOdd)
                else 0
              else 0) =
              if ∀ e ∉ ({e₀} : Finset E), u₀ e = false then
                if (∀ e ∉ T, b₁' e = false) ∧ (∀ e ∈ T, m e = .closed → b₁' e = false) ∧
                   (m e₀ = .closed → u₀ e₀ = false) then
                  (∏ e ∈ insert e₀ T, (m e).combinedWeight (G.K e)) *
                    Φ m (Function.update b₁' e₀ (u₀ e₀))
                      (fun e => xor (Function.update b₁' e₀ (u₀ e₀) e) (m e).isOdd)
                else 0
              else 0 := by
            intro u₀ b₁'
            by_cases hu₀ : ∀ e ∉ ({e₀} : Finset E), u₀ e = false <;>
              by_cases hb₁' : ∀ e ∉ T, b₁' e = false
            · rw [ite_eq_left ⟨hu₀, hb₁'⟩, ite_eq_left hu₀]
              have hmerge : mergeOn {e₀} u₀ b₁' = Function.update b₁' e₀ (u₀ e₀) := by
                funext e; by_cases he : e = e₀ <;> simp [mergeOn, he]
              have hT_cond : (∀ e ∈ T, m e = .closed → Function.update b₁' e₀ (u₀ e₀) e = false) ↔
                  (∀ e ∈ T, m e = .closed → b₁' e = false) := by
                refine ⟨fun h e heT hme => ?_, fun h e heT hme => ?_⟩
                · have hne : e ≠ e₀ := fun h0 => he₀ (h0 ▸ heT)
                  simpa [hne] using h e heT hme
                · have hne : e ≠ e₀ := fun h0 => he₀ (h0 ▸ heT)
                  simpa [hne] using h e heT hme
              rw [hmerge]
              have hiff_inner :
                  ((∀ e ∈ T, m e = .closed → Function.update b₁' e₀ (u₀ e₀) e = false) ∧
                   (m e₀ = .closed → Function.update b₁' e₀ (u₀ e₀) e₀ = false)) ↔
                  ((∀ e ∉ T, b₁' e = false) ∧ (∀ e ∈ T, m e = .closed → b₁' e = false) ∧
                   (m e₀ = .closed → u₀ e₀ = false)) := by
                rw [hT_cond, Function.update_self]
                exact ⟨fun h => ⟨hb₁', h⟩, fun h => h.2⟩
              exact if_congr hiff_inner rfl rfl
            · rw [ite_eq_right (fun h => hb₁' h.2), ite_eq_left hu₀, ite_eq_right (fun h => hb₁' h.1)]
            · rw [ite_eq_right (fun h => hu₀ h.1), ite_eq_right hu₀]
            · rw [ite_eq_right (fun h => hu₀ h.1), ite_eq_right hu₀]
          simp_rw [h2b]
          have hpull_b : (∑ u₀ : E → Bool, ∑ b₁' : E → Bool,
              if ∀ e ∉ ({e₀} : Finset E), u₀ e = false then
                if (∀ e ∉ T, b₁' e = false) ∧ (∀ e ∈ T, m e = .closed → b₁' e = false) ∧
                   (m e₀ = .closed → u₀ e₀ = false) then
                  (∏ e ∈ insert e₀ T, (m e).combinedWeight (G.K e)) *
                    Φ m (Function.update b₁' e₀ (u₀ e₀))
                      (fun e => xor (Function.update b₁' e₀ (u₀ e₀) e) (m e).isOdd)
                else 0
              else 0) =
              ∑ u₀ : E → Bool, if ∀ e ∉ ({e₀} : Finset E), u₀ e = false then
                ∑ b₁' : E → Bool,
                  if (∀ e ∉ T, b₁' e = false) ∧ (∀ e ∈ T, m e = .closed → b₁' e = false) ∧
                     (m e₀ = .closed → u₀ e₀ = false) then
                    (∏ e ∈ insert e₀ T, (m e).combinedWeight (G.K e)) *
                      Φ m (Function.update b₁' e₀ (u₀ e₀))
                        (fun e => xor (Function.update b₁' e₀ (u₀ e₀) e) (m e).isOdd)
                  else 0
              else 0 :=
            Finset.sum_congr rfl fun u₀ _ => by
              by_cases hu₀ : ∀ e ∉ ({e₀} : Finset E), u₀ e = false
              · simp only [ite_eq_left hu₀]
              · simp only [ite_eq_right hu₀, Finset.sum_const_zero]
          rw [hpull_b, sum_supported_singleton false e₀]
          simp only [Function.update_self]
        · refine Finset.sum_eq_zero fun b₁ _ => ?_
          split_ifs with h12
          · exact absurd h12.1 hm
          · rfl
      simp_rw [hbm]
      rw [hins, sum_supported_union_disjoint EdgeState.closed hdisj]
      have hm_eq : ∀ u_m m' : CurrentConfig E,
          (if (∀ e ∉ ({e₀} : Finset E), u_m e = .closed) ∧ (∀ e ∉ T, m' e = .closed) then
            ∑ b₀ : Bool, ∑ b₁' : E → Bool,
              if (∀ e ∉ T, b₁' e = false) ∧ (∀ e ∈ T, mergeOn {e₀} u_m m' e = .closed → b₁' e = false) ∧
                 (mergeOn {e₀} u_m m' e₀ = .closed → b₀ = false) then
                (∏ e ∈ {e₀} ∪ T, (mergeOn {e₀} u_m m' e).combinedWeight (G.K e)) *
                  Φ (mergeOn {e₀} u_m m') (Function.update b₁' e₀ b₀)
                    (fun e => xor (Function.update b₁' e₀ b₀ e) (mergeOn {e₀} u_m m' e).isOdd)
              else 0
          else 0) =
          if ∀ e ∉ ({e₀} : Finset E), u_m e = .closed then
            ∑ b₁' : E → Bool,
              if (∀ e ∉ T, m' e = .closed) ∧ (∀ e, m' e = .closed → b₁' e = false) then
                (∏ e ∈ T, (m' e).combinedWeight (G.K e)) *
                  ∑ b₀ : Bool,
                    if (u_m e₀ = .closed → b₀ = false) then
                      (u_m e₀).combinedWeight (G.K e₀) *
                        Φ (Function.update m' e₀ (u_m e₀)) (Function.update b₁' e₀ b₀)
                          (fun e => xor (Function.update b₁' e₀ b₀ e) (Function.update m' e₀ (u_m e₀) e).isOdd)
                    else 0
              else 0
          else 0 := by
        intro u_m m'
        by_cases hum : ∀ e ∉ ({e₀} : Finset E), u_m e = .closed <;>
          by_cases hm' : ∀ e ∉ T, m' e = .closed
        · have hmerge : mergeOn {e₀} u_m m' = Function.update m' e₀ (u_m e₀) := by
            funext e; by_cases he : e = e₀ <;> simp [mergeOn, he]
          have hprod_m : (∏ e ∈ {e₀} ∪ T, (Function.update m' e₀ (u_m e₀) e).combinedWeight (G.K e)) =
              (u_m e₀).combinedWeight (G.K e₀) * ∏ e ∈ T, (m' e).combinedWeight (G.K e) := by
            rw [Finset.prod_union hdisj]
            congr 1
            · simp
            · exact Finset.prod_congr rfl fun e he => by
                have hne : e ≠ e₀ := fun h => he₀ (h ▸ he)
                simp [hne]
          rw [ite_eq_left ⟨hum, hm'⟩, ite_eq_left hum]
          simp_rw [hmerge, hprod_m]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₁' _ => ?_
          have hb_iff : ((∀ e ∉ T, b₁' e = false) ∧
              (∀ e ∈ T, Function.update m' e₀ (u_m e₀) e = .closed → b₁' e = false)) ↔
              (∀ e, m' e = .closed → b₁' e = false) := by
            refine ⟨fun ⟨h1, h2⟩ e hme => ?_, fun h => ⟨fun e he => h e (hm' e he), fun e heT hup => ?_⟩⟩
            · by_cases heT : e ∈ T
              · have hne : e ≠ e₀ := fun h0 => he₀ (h0 ▸ heT)
                exact h2 e heT (by simpa [hne] using hme)
              · exact h1 e heT
            · have hne : e ≠ e₀ := fun h0 => he₀ (h0 ▸ heT)
              exact h e (by simpa [hne] using hup)
          by_cases hb : ∀ e, m' e = .closed → b₁' e = false
          · rw [ite_eq_left ⟨hm', hb⟩, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b₀ _ => ?_
            have hb' := hb_iff.mpr hb
            by_cases hb0 : u_m e₀ = .closed → b₀ = false
            · have hcond_L : (∀ e ∉ T, b₁' e = false) ∧
                  (∀ e ∈ T, Function.update m' e₀ (u_m e₀) e = .closed → b₁' e = false) ∧
                  (Function.update m' e₀ (u_m e₀) e₀ = .closed → b₀ = false) :=
                ⟨hb'.1, hb'.2, by simpa using hb0⟩
              rw [ite_eq_left hcond_L, ite_eq_left hb0]
              ring
            · have hncond_L : ¬ ((∀ e ∉ T, b₁' e = false) ∧
                  (∀ e ∈ T, Function.update m' e₀ (u_m e₀) e = .closed → b₁' e = false) ∧
                  (Function.update m' e₀ (u_m e₀) e₀ = .closed → b₀ = false)) :=
                fun h => hb0 (by simpa using h.2.2)
              rw [ite_eq_right hncond_L, ite_eq_right hb0, mul_zero]
          · have hnb : ¬ ((∀ e ∉ T, b₁' e = false) ∧
                (∀ e ∈ T, Function.update m' e₀ (u_m e₀) e = .closed → b₁' e = false)) :=
              fun h => hb (hb_iff.mp h)
            rw [ite_eq_right (fun h => hb h.2)]
            exact Finset.sum_eq_zero fun b₀ _ => ite_eq_right fun ⟨h1, h2, _⟩ => hnb ⟨h1, h2⟩
        · rw [ite_eq_right (fun h => hm' h.2), ite_eq_left hum]
          exact (Finset.sum_eq_zero fun _ _ => ite_eq_right fun h => hm' h.1).symm
        · rw [ite_eq_right (fun h => hum h.1), ite_eq_right hum]
        · rw [ite_eq_right (fun h => hum h.1), ite_eq_right hum]
      simp_rw [hm_eq]
      have hpull_m : (∑ u_m : CurrentConfig E, ∑ m' : CurrentConfig E,
          if ∀ e ∉ ({e₀} : Finset E), u_m e = .closed then
            ∑ b₁' : E → Bool,
              if (∀ e ∉ T, m' e = .closed) ∧ (∀ e, m' e = .closed → b₁' e = false) then
                (∏ e ∈ T, (m' e).combinedWeight (G.K e)) *
                  ∑ b₀ : Bool,
                    if u_m e₀ = .closed → b₀ = false then
                      (u_m e₀).combinedWeight (G.K e₀) *
                        Φ (Function.update m' e₀ (u_m e₀)) (Function.update b₁' e₀ b₀)
                          (fun e => xor (Function.update b₁' e₀ b₀ e) (Function.update m' e₀ (u_m e₀) e).isOdd)
                    else 0
              else 0
          else 0) =
          ∑ u_m : CurrentConfig E, if ∀ e ∉ ({e₀} : Finset E), u_m e = .closed then
            ∑ m' : CurrentConfig E, ∑ b₁' : E → Bool,
              if (∀ e ∉ T, m' e = .closed) ∧ (∀ e, m' e = .closed → b₁' e = false) then
                (∏ e ∈ T, (m' e).combinedWeight (G.K e)) *
                  ∑ b₀ : Bool,
                    if u_m e₀ = .closed → b₀ = false then
                      (u_m e₀).combinedWeight (G.K e₀) *
                        Φ (Function.update m' e₀ (u_m e₀)) (Function.update b₁' e₀ b₀)
                          (fun e => xor (Function.update b₁' e₀ b₀ e) (Function.update m' e₀ (u_m e₀) e).isOdd)
                    else 0
              else 0
          else 0 :=
        Finset.sum_congr rfl fun u_m _ => by
          by_cases hum : ∀ e ∉ ({e₀} : Finset E), u_m e = .closed
          · simp only [ite_eq_left hum]
          · simp only [ite_eq_right hum, Finset.sum_const_zero]
      rw [hpull_m, sum_supported_singleton EdgeState.closed e₀]
      simp only [Function.update_self]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₁' _ => ?_
      split_ifs
      · rw [Finset.mul_sum]
      · exact Finset.sum_eq_zero fun _ _ => rfl
    rw [hrhs]
    -- Swap `(s₁, s₂)` inside `(m', b₁')` on the LHS and apply `single_edge_fiber_sum`.
    have hswap_lhs :
        (∑ s₁ : EdgeState, ∑ s₂ : EdgeState,
          s₁.weight (G.K e₀) * s₂.weight (G.K e₀) *
            ∑ m' : CurrentConfig E, ∑ b₁' : E → Bool,
              if (∀ e ∉ T, m' e = .closed) ∧ (∀ e, m' e = .closed → b₁' e = false) then
                (∏ e ∈ T, (m' e).combinedWeight (G.K e)) *
                  Φ (Function.update m' e₀ (EdgeState.combine s₁ s₂))
                    (Function.update b₁' e₀ s₁.isOdd)
                    (fun e => xor (Function.update b₁' e₀ s₁.isOdd e)
                                  (Function.update m' e₀ (EdgeState.combine s₁ s₂) e).isOdd)
              else 0) =
        ∑ m' : CurrentConfig E, ∑ b₁' : E → Bool,
          if (∀ e ∉ T, m' e = .closed) ∧ (∀ e, m' e = .closed → b₁' e = false) then
            (∏ e ∈ T, (m' e).combinedWeight (G.K e)) *
              ∑ s₁ : EdgeState, ∑ s₂ : EdgeState,
                s₁.weight (G.K e₀) * s₂.weight (G.K e₀) *
                  Φ (Function.update m' e₀ (EdgeState.combine s₁ s₂))
                    (Function.update b₁' e₀ s₁.isOdd)
                    (fun e => xor (Function.update b₁' e₀ s₁.isOdd e)
                                  (Function.update m' e₀ (EdgeState.combine s₁ s₂) e).isOdd)
          else 0 := by
      simp_rw [Finset.mul_sum]
      rw [sum_comm_22]
      refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun b₁' _ => ?_
      split_ifs
      · exact Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => by ring
      · exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => mul_zero _
    rw [hswap_lhs]
    refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun b₁' _ => ?_
    split_ifs
    · congr 1
      exact EdgeState.single_edge_fiber_sum (G.K e₀) (fun m₀ b₀ =>
        Φ (Function.update m' e₀ m₀) (Function.update b₁' e₀ b₀)
          (fun e => xor (Function.update b₁' e₀ b₀ e) (Function.update m' e₀ m₀ e).isOdd))
    · rfl

/-- Handshaking lemma: if no `b`-active edge of `S` crosses the cut `(C, V \ C)`, then the sum of
`degBool S b x` over `x ∈ C` is even. -/
lemma EdgeGraph.even_sum_degBool_of_closed_cut (G : EdgeGraph V E) (S : Finset E)
    (b : E → Bool) (C : Finset V)
    (hcut : ∀ e ∈ S, b e = true → (G.u e ∈ C ↔ G.v e ∈ C)) :
    Even (∑ x ∈ C, G.degBool S b x) := by
  induction S using Finset.induction_on with
  | empty =>
    simp [EdgeGraph.degBool_empty]
  | insert e T he ih =>
    have ihT : Even (∑ x ∈ C, G.degBool T b x) :=
      ih fun e' he' => hcut e' (Finset.mem_insert_of_mem he')
    simp_rw [G.degBool_insert he]
    rw [Finset.sum_add_distrib]
    refine Even.add ?_ ihT
    by_cases hb : b e
    · simp only [hb, ite_true, Finset.sum_add_distrib]
      have hsingle : ∀ w : V, (∑ x ∈ C, if w = x then 1 else 0) = if w ∈ C then 1 else 0 := by
        intro w
        by_cases hw : w ∈ C
        · rw [Finset.sum_eq_single w]
          · simp [hw]
          · intro x _ hxw; simp [hxw.symm]
          · intro h; exact absurd hw h
        · rw [Finset.sum_eq_zero]
          · simp [hw]
          · intro x hx
            have hne : w ≠ x := fun h => hw (h ▸ hx)
            simp [hne]
      rw [hsingle (G.u e), hsingle (G.v e)]
      have hiff := hcut e (Finset.mem_insert_self e T) hb
      by_cases hu : G.u e ∈ C
      · have hv : G.v e ∈ C := hiff.mp hu
        simp [hu, hv]
      · have hv : G.v e ∉ C := fun h => hu (hiff.mpr h)
        simp [hu, hv]
    · simp [hb]

/-- Vertex degree in an edge subset `P ⊆ E`. -/
def EdgeGraph.degSet (G : EdgeGraph V E) (P : Finset E) (x : V) : ℕ :=
  G.degBool P (fun _ => true) x

/-- Flipping `b` along `P ⊆ S` shifts `degBool S b x` by `degSet P x` modulo 2. -/
lemma EdgeGraph.degBool_flip_add (G : EdgeGraph V E) {P S : Finset E} (hPS : P ⊆ S)
    (b : E → Bool) (x : V) :
    ∃ k : ℕ, G.degBool S (fun e => if e ∈ P then !b e else b e) x + G.degBool S b x =
      G.degSet P x + 2 * k := by
  have hsplit : S = P ∪ (S \ P) := (Finset.union_sdiff_of_subset hPS).symm
  have hdisj : Disjoint P (S \ P) := Finset.disjoint_sdiff
  refine ⟨G.degBool (S \ P) b x, ?_⟩
  conv_lhs => rw [hsplit, G.degBool_union_disjoint hdisj, G.degBool_union_disjoint hdisj]
  have hout : G.degBool (S \ P) (fun e => if e ∈ P then !b e else b e) x = G.degBool (S \ P) b x :=
    G.degBool_congr (S \ P) (fun e he => by simp [(Finset.mem_sdiff.mp he).2]) x
  have hin : G.degBool P (fun e => if e ∈ P then !b e else b e) x + G.degBool P b x = G.degSet P x := by
    have hcongr : G.degBool P (fun e => if e ∈ P then !b e else b e) x = G.degBool P (fun e => !b e) x :=
      G.degBool_congr P (fun e he => by simp [he]) x
    rw [hcongr]
    unfold EdgeGraph.degSet EdgeGraph.degBool
    dsimp only
    have hpart : ∀ q : E → Bool,
        (P.filter fun e => (!b e) && q e).card + (P.filter fun e => b e && q e).card =
        (P.filter fun e => true && q e).card := by
      intro q
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext e; cases hb : b e <;> simp [hb]
      · rw [Finset.disjoint_left]
        intro e h1 h2
        simp only [Finset.mem_filter] at h1 h2
        cases hb : b e <;> simp [hb] at h1 h2
    have hu := hpart (fun e => decide (G.u e = x))
    have hv := hpart (fun e => decide (G.v e = x))
    omega
  rw [hout, ← add_assoc, add_right_comm (G.degBool P _ x), hin]
  omega

/-- Open-edge adjacency in a single current `m` on `S`. -/
def EdgeGraph.singleOpenAdj (G : EdgeGraph V E) (S : Finset E) (m : CurrentConfig E)
    (x z : V) : Prop :=
  ∃ e ∈ S, (m e).isOpen ∧ ((G.u e = x ∧ G.v e = z) ∨ (G.u e = z ∧ G.v e = x))

/-- Every open walk from `x` to `z` in `(S, m)` yields an open edge subset `P ⊆ S` whose odd-degree
vertices are `{x, z}` (empty when `x = z`). -/
lemma EdgeGraph.exists_odd_path_subset (G : EdgeGraph V E) (S : Finset E) (m : CurrentConfig E)
    {x z : V} (hconn : Relation.ReflTransGen (G.singleOpenAdj S m) x z) :
    ∃ P : Finset E, P ⊆ S ∧ (∀ e ∈ P, (m e).isOpen = true) ∧
      (∀ w : V, decide (Odd (G.degSet P w)) = xor (decide (w = x)) (decide (w = z))) := by
  induction hconn with
  | refl =>
    refine ⟨∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _), fun w => ?_⟩
    simp [EdgeGraph.degSet, EdgeGraph.degBool]
  | @tail b c _ hadj ih =>
    obtain ⟨P₀, hP₀S, hP₀open, hP₀odd⟩ := ih
    obtain ⟨e, heS, heopen, hends⟩ := hadj
    by_cases hbc : b = c
    · subst hbc
      exact ⟨P₀, hP₀S, hP₀open, hP₀odd⟩
    · let P : Finset E := if e ∈ P₀ then P₀.erase e else insert e P₀
      have hPS : P ⊆ S := by
        dsimp [P]; split_ifs
        · exact (Finset.erase_subset e P₀).trans hP₀S
        · exact Finset.insert_subset_iff.mpr ⟨heS, hP₀S⟩
      have hPopen : ∀ e' ∈ P, (m e').isOpen = true := by
        intro e' he'
        dsimp [P] at he'
        split_ifs at he' with heP₀
        · exact hP₀open e' (Finset.mem_of_mem_erase he')
        · rcases Finset.mem_insert.mp he' with rfl | he'₀
          · exact heopen
          · exact hP₀open e' he'₀
      refine ⟨P, hPS, hPopen, fun w => ?_⟩
      have hsum : ∃ k : ℕ, G.degSet P w + G.degSet P₀ w = G.degSet {e} w + 2 * k := by
        dsimp [P]
        split_ifs with heP₀
        · refine ⟨G.degSet (P₀.erase e) w, ?_⟩
          have hins : P₀ = {e} ∪ P₀.erase e := by
            ext a; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
            exact ⟨fun h => by by_cases ha : a = e <;> [exact Or.inl ha; exact Or.inr ⟨ha, h⟩],
                   fun h => h.elim (fun ha => ha ▸ heP₀) And.right⟩
          have hd : G.degSet P₀ w = G.degSet {e} w + G.degSet (P₀.erase e) w := by
            unfold EdgeGraph.degSet
            conv_lhs => rw [hins]
            exact G.degBool_union_disjoint (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase e P₀)) _ w
          omega
        · refine ⟨G.degSet P₀ w, ?_⟩
          have hins : insert e P₀ = {e} ∪ P₀ := by ext a; simp
          have hd : G.degSet (insert e P₀) w = G.degSet {e} w + G.degSet P₀ w := by
            unfold EdgeGraph.degSet
            rw [hins]
            exact G.degBool_union_disjoint (Finset.disjoint_singleton_left.mpr heP₀) _ w
          omega
      obtain ⟨k, hk⟩ := hsum
      have he_odd : decide (Odd (G.degSet {e} w)) = xor (decide (w = b)) (decide (w = c)) := by
        unfold EdgeGraph.degSet
        rw [G.degBool_singleton]
        rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · by_cases hwb : w = G.u e
          · subst hwb; simp [hbc, Ne.symm hbc]
          · by_cases hwc : w = G.v e
            · subst hwc; simp [hwb, hbc]
            · simp [hwb, hwc, Ne.symm hwb, Ne.symm hwc]
        · by_cases hwb : w = G.v e
          · subst hwb; simp [hbc, Ne.symm hbc]
          · by_cases hwc : w = G.u e
            · subst hwc; simp [hwb, hbc]
            · simp [hwb, hwc, Ne.symm hwb, Ne.symm hwc]
      have hparity : decide (Odd (G.degSet P w)) =
          xor (decide (Odd (G.degSet P₀ w))) (decide (Odd (G.degSet {e} w))) := by
        have hiff : Odd (G.degSet P w + G.degSet P₀ w) ↔ Odd (G.degSet {e} w) := by
          rw [hk, Nat.odd_add]
          have he2 : Even (2 * k) := ⟨k, two_mul k⟩
          simp [he2]
        rw [Nat.odd_add, ← Nat.not_odd_iff_even] at hiff
        by_cases h1 : Odd (G.degSet P w) <;> by_cases h2 : Odd (G.degSet P₀ w) <;>
          by_cases h3 : Odd (G.degSet {e} w) <;> simp [h1, h2, h3] at hiff ⊢
      rw [hparity, hP₀odd w, he_odd]
      cases decide (w = x) <;> cases decide (w = b) <;> cases decide (w = c) <;> rfl

/-- Local connected two-current sum on `(U, L, B)` restricted to edge set `S`. -/
noncomputable def M_local (G : EdgeGraph V E) (U L B : Finset V) (S : Finset E)
    (σ σ' : V → Bool) : ℝ :=
  let I := U \ L
  ∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
    if validCurr G S I n₁ ∧ validCurr G S I n₂ ∧ G.setsConnectedIn S n₁ n₂ B L
    then (G.currWeight S n₁ * extSign G I S n₁ σ) * (G.currWeight S n₂ * extSign G I S n₂ σ')
    else 0

/-- Local disconnected two-current sum on `(U, L, B)` restricted to edge set `S`. -/
noncomputable def N_local (G : EdgeGraph V E) (U L B : Finset V) (S : Finset E)
    (σ σ' : V → Bool) : ℝ :=
  let I := U \ L
  ∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
    if validCurr G S I n₁ ∧ validCurr G S I n₂ ∧ ¬ G.setsConnectedIn S n₁ n₂ B L
    then (G.currWeight S n₁ * extSign G I S n₁ σ) * (G.currWeight S n₂ * extSign G I S n₂ σ')
    else 0

/-- Normalized partition function `2^{-|U \ L|} Z_S(σ)`. -/
noncomputable def Z_local (G : EdgeGraph V E) (U L : Finset V) (S : Finset E)
    (σ : V → Bool) : ℝ :=
  (2 : ℝ) ^ (-((U \ L).card : ℤ)) * G.partFnOn S (U \ L) σ

lemma Z_local_pos (G : EdgeGraph V E) (U L : Finset V) (S : Finset E) (σ : V → Bool) :
    0 < Z_local G U L S σ :=
  mul_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _) (G.partFnOn_pos S (U \ L) σ)

lemma M_local_add_N_local (G : EdgeGraph V E) (U L B : Finset V) (S : Finset E)
    (σ σ' : V → Bool) :
    M_local G U L B S σ σ' + N_local G U L B S σ σ' =
      Z_local G U L S σ * Z_local G U L S σ' := by
  unfold M_local N_local Z_local
  simp_rw [G.partFnOn_eq_sum_curr, ← Finset.sum_add_distrib]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun n₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₂ _ => ?_
  by_cases hv1 : validCurr G S (U \ L) n₁ <;> by_cases hv2 : validCurr G S (U \ L) n₂ <;>
    by_cases hc : G.setsConnectedIn S n₁ n₂ B L <;> simp [hv1, hv2, hc]

/-- **Single-vertex switching lemma (`Step 4` of Lemma B.1):**
For `y ∈ U \ L` and `S ⊆ G.interiorEdges U L`, `M_local G U L {y} S σ σ` equals a square,
namely `(2^{-|U \ L|} ∑_τ exp(H_S) spin(τ y))² ≥ 0`. -/
lemma M_local_singleton_eq_sq (G : EdgeGraph V E) {U L : Finset V} {S : Finset E}
    (hS : S ⊆ G.interiorEdges U L) {y : V} (hy : y ∈ U \ L) (σ : V → Bool) :
    M_local G U L {y} S σ σ =
      ((2 : ℝ) ^ (-((U \ L).card : ℤ)) *
        ∑ τ : ↥(U \ L) → Bool,
          Real.exp (G.hamOn S (fun x => if h : x ∈ U \ L then τ ⟨x, h⟩ else σ x)) *
          spin (if h : y ∈ U \ L then τ ⟨y, h⟩ else σ y)) ^ 2 := by
  let I := U \ L
  rw [G.partFnOn_spin_eq_sum_curr S I hy σ, sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  -- Express both LHS (`M_local`) and RHS via `sum_curr_pair_fiber`.
  let mConnL : CurrentConfig E → Prop := fun m =>
    ∃ a ∈ L, Relation.ReflTransGen (G.singleOpenAdj S m) y a
  let signProd : (E → Bool) → (E → Bool) → ℝ := fun b₁ b₂ =>
    (∏ x ∈ Finset.univ \ I, spin (σ x) ^ G.degBool S b₁ x) *
    (∏ x ∈ Finset.univ \ I, spin (σ x) ^ G.degBool S b₂ x)
  have hconn_eq : ∀ n₁ n₂ : CurrentConfig E,
      G.setsConnectedIn S n₁ n₂ {y} L ↔ mConnL (fun e => EdgeState.combine (n₁ e) (n₂ e)) := by
    intro n₁ n₂
    have hadj : G.openAdj S n₁ n₂ = G.singleOpenAdj S (fun e => EdgeState.combine (n₁ e) (n₂ e)) := by
      funext u v
      unfold EdgeGraph.openAdj EdgeGraph.singleOpenAdj
      simp [EdgeState.combine_isOpen, Bool.or_eq_true]
    unfold EdgeGraph.setsConnectedIn EdgeGraph.connectedIn mConnL
    simp [hadj]
  have hlhs_rew : M_local G U L {y} S σ σ =
      ∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
        if (∀ e ∉ S, n₁ e = .closed) ∧ (∀ e ∉ S, n₂ e = .closed) then
          G.currWeight S n₁ * G.currWeight S n₂ *
            (if (∀ x ∈ I, ¬ Odd (G.degBool S (fun e => (n₁ e).isOdd) x)) ∧
                (∀ x ∈ I, ¬ Odd (G.degBool S (fun e => (n₂ e).isOdd) x)) ∧
                mConnL (fun e => EdgeState.combine (n₁ e) (n₂ e))
             then signProd (fun e => (n₁ e).isOdd) (fun e => (n₂ e).isOdd) else 0)
        else 0 := by
    unfold M_local
    dsimp only
    refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
    simp only [validCurr, extSign, EdgeGraph.degOdd, hconn_eq]
    change (if ((∀ e ∉ S, n₁ e = .closed) ∧ (∀ x ∈ I, ¬ Odd (G.degBool S (fun e => (n₁ e).isOdd) x))) ∧
               ((∀ e ∉ S, n₂ e = .closed) ∧ (∀ x ∈ I, ¬ Odd (G.degBool S (fun e => (n₂ e).isOdd) x))) ∧
               mConnL (fun e => EdgeState.combine (n₁ e) (n₂ e))
            then (G.currWeight S n₁ * ∏ x ∈ Finset.univ \ I, spin (σ x) ^ G.degBool S (fun e => (n₁ e).isOdd) x) *
                 (G.currWeight S n₂ * ∏ x ∈ Finset.univ \ I, spin (σ x) ^ G.degBool S (fun e => (n₂ e).isOdd) x)
            else 0) = _
    by_cases h12 : (∀ e ∉ S, n₁ e = .closed) ∧ (∀ e ∉ S, n₂ e = .closed)
    · rw [ite_eq_left h12]
      by_cases hrest : (∀ x ∈ I, ¬ Odd (G.degBool S (fun e => (n₁ e).isOdd) x)) ∧
          (∀ x ∈ I, ¬ Odd (G.degBool S (fun e => (n₂ e).isOdd) x)) ∧
          mConnL (fun e => EdgeState.combine (n₁ e) (n₂ e))
      · rw [ite_eq_left ⟨⟨h12.1, hrest.1⟩, ⟨h12.2, hrest.2.1⟩, hrest.2.2⟩, ite_eq_left hrest]
        dsimp only [signProd]
        ring
      · rw [ite_eq_right (fun h => hrest ⟨h.1.2, h.2.1.2, h.2.2⟩), ite_eq_right hrest, mul_zero]
    · rw [ite_eq_right (fun h => h12 ⟨h.1.1, h.2.1.1⟩), ite_eq_right h12]
  have hrhs_rew :
      (∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
        (if (∀ e ∉ S, n₁ e = .closed) ∧ (∀ x ∈ I, Odd (G.degOdd S n₁ x) ↔ x = y) then
          G.currWeight S n₁ * extSign G I S n₁ σ else 0) *
        (if (∀ e ∉ S, n₂ e = .closed) ∧ (∀ x ∈ I, Odd (G.degOdd S n₂ x) ↔ x = y) then
          G.currWeight S n₂ * extSign G I S n₂ σ else 0)) =
      ∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
        if (∀ e ∉ S, n₁ e = .closed) ∧ (∀ e ∉ S, n₂ e = .closed) then
          G.currWeight S n₁ * G.currWeight S n₂ *
            (if (∀ x ∈ I, Odd (G.degBool S (fun e => (n₁ e).isOdd) x) ↔ x = y) ∧
                (∀ x ∈ I, Odd (G.degBool S (fun e => (n₂ e).isOdd) x) ↔ x = y)
             then signProd (fun e => (n₁ e).isOdd) (fun e => (n₂ e).isOdd) else 0)
        else 0 := by
    refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
    by_cases h12 : (∀ e ∉ S, n₁ e = .closed) ∧ (∀ e ∉ S, n₂ e = .closed)
    · by_cases hp12 : (∀ x ∈ I, Odd (G.degOdd S n₁ x) ↔ x = y) ∧
          (∀ x ∈ I, Odd (G.degOdd S n₂ x) ↔ x = y)
      · rw [ite_eq_left ⟨h12.1, hp12.1⟩, ite_eq_left ⟨h12.2, hp12.2⟩, ite_eq_left h12]
        have hp12' : (∀ x ∈ I, Odd (G.degBool S (fun e => (n₁ e).isOdd) x) ↔ x = y) ∧
            (∀ x ∈ I, Odd (G.degBool S (fun e => (n₂ e).isOdd) x) ↔ x = y) := hp12
        rw [ite_eq_left hp12']
        dsimp only [extSign, EdgeGraph.degOdd, signProd]
        ring
      · by_cases hp1 : ∀ x ∈ I, Odd (G.degOdd S n₁ x) ↔ x = y
        · have hnp2 : ¬ (∀ x ∈ I, Odd (G.degOdd S n₂ x) ↔ x = y) :=
            fun hp2 => hp12 ⟨hp1, hp2⟩
          rw [ite_eq_right (fun h : (∀ e ∉ S, n₂ e = .closed) ∧ _ => hnp2 h.2), mul_zero, ite_eq_left h12]
          have hnp12' : ¬ ((∀ x ∈ I, Odd (G.degBool S (fun e => (n₁ e).isOdd) x) ↔ x = y) ∧
              (∀ x ∈ I, Odd (G.degBool S (fun e => (n₂ e).isOdd) x) ↔ x = y)) := hp12
          rw [ite_eq_right hnp12', mul_zero]
        · rw [ite_eq_right (fun h : (∀ e ∉ S, n₁ e = .closed) ∧ _ => hp1 h.2), zero_mul, ite_eq_left h12]
          have hnp12' : ¬ ((∀ x ∈ I, Odd (G.degBool S (fun e => (n₁ e).isOdd) x) ↔ x = y) ∧
              (∀ x ∈ I, Odd (G.degBool S (fun e => (n₂ e).isOdd) x) ↔ x = y)) := hp12
          rw [ite_eq_right hnp12', mul_zero]
    · by_cases h1 : ∀ e ∉ S, n₁ e = .closed
      · have hn2 : ¬ (∀ e ∉ S, n₂ e = .closed) := fun h2 => h12 ⟨h1, h2⟩
        rw [ite_eq_right (fun h : _ ∧ (∀ x ∈ I, Odd (G.degOdd S n₂ x) ↔ x = y) => hn2 h.1),
          mul_zero, ite_eq_right h12]
      · rw [ite_eq_right (fun h : _ ∧ (∀ x ∈ I, Odd (G.degOdd S n₁ x) ↔ x = y) => h1 h.1),
          zero_mul, ite_eq_right h12]
  rw [hlhs_rew, hrhs_rew,
    G.sum_curr_pair_fiber S (fun m b₁ b₂ =>
      if (∀ x ∈ I, ¬ Odd (G.degBool S b₁ x)) ∧ (∀ x ∈ I, ¬ Odd (G.degBool S b₂ x)) ∧ mConnL m
      then signProd b₁ b₂ else 0),
    G.sum_curr_pair_fiber S (fun _ b₁ b₂ =>
      if (∀ x ∈ I, Odd (G.degBool S b₁ x) ↔ x = y) ∧ (∀ x ∈ I, Odd (G.degBool S b₂ x) ↔ x = y)
      then signProd b₁ b₂ else 0)]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hmS : ∀ e ∉ S, m e = .closed
  · have hm_cond : ∀ b₁ : E → Bool,
        ((∀ e ∉ S, m e = .closed) ∧ (∀ e, m e = .closed → b₁ e = false)) ↔
        (∀ e, m e = .closed → b₁ e = false) :=
      fun _ => ⟨And.right, fun h => ⟨hmS, h⟩⟩
    simp_rw [hm_cond]
    have hpull_m : ∀ (Ψ : (E → Bool) → ℝ),
        (∑ b₁ : E → Bool, if ∀ e, m e = .closed → b₁ e = false then
          (∏ e ∈ S, (m e).combinedWeight (G.K e)) * Ψ b₁ else 0) =
        (∏ e ∈ S, (m e).combinedWeight (G.K e)) *
          ∑ b₁ : E → Bool, if ∀ e, m e = .closed → b₁ e = false then Ψ b₁ else 0 := by
      intro Ψ
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      split_ifs <;> ring
    rw [hpull_m, hpull_m]
    congr 1
    by_cases hconn : mConnL m
    · -- Connected case: switch parity along one open path `P ⊆ S` from `y` to `a₀ ∈ L`.
      obtain ⟨a₀, ha₀L, hpath⟩ := hconn
      obtain ⟨P, hPS, hPopen, hPodd⟩ := G.exists_odd_path_subset S m hpath
      let flipP : (E → Bool) → (E → Bool) := fun b e => if e ∈ P then !b e else b e
      have hinv : Function.Involutive flipP := fun b => by
        funext e; dsimp [flipP]; split_ifs <;> simp
      conv_rhs => rw [← Equiv.sum_comp hinv.toPerm]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      have hperm : ∀ b : E → Bool, Function.Involutive.toPerm flipP hinv b = flipP b := fun _ => rfl
      simp_rw [hperm]
      have hclosed_iff : (∀ e, m e = .closed → flipP b₁ e = false) ↔
          (∀ e, m e = .closed → b₁ e = false) := by
        refine ⟨fun h e hme => ?_, fun h e hme => ?_⟩
        · have heP : e ∉ P := fun hp => by
            have := hPopen e hp; rw [hme] at this; exact Bool.false_ne_true this
          simpa [flipP, heP] using h e hme
        · have heP : e ∉ P := fun hp => by
            have := hPopen e hp; rw [hme] at this; exact Bool.false_ne_true this
          simpa [flipP, heP] using h e hme
      by_cases hmb : ∀ e, m e = .closed → b₁ e = false
      · rw [ite_eq_left hmb, ite_eq_left (hclosed_iff.mpr hmb)]
        let b₂ : E → Bool := fun e => xor (b₁ e) (m e).isOdd
        have hb₂_flip : (fun e => xor (flipP b₁ e) (m e).isOdd) = flipP b₂ := by
          funext e; dsimp [flipP, b₂]
          by_cases he : e ∈ P
          · simp only [he, ite_true]; cases b₁ e <;> cases (m e).isOdd <;> rfl
          · simp [he]
        rw [hb₂_flip]
        have hpar_flip : ∀ b : E → Bool,
            (∀ x ∈ I, ¬ Odd (G.degBool S b x)) ↔
            (∀ x ∈ I, Odd (G.degBool S (flipP b) x) ↔ x = y) := by
          intro b
          have hpt : ∀ x ∈ I, (¬ Odd (G.degBool S b x)) ↔
              (Odd (G.degBool S (flipP b) x) ↔ x = y) := by
            intro x hxI
            obtain ⟨k, hk⟩ := G.degBool_flip_add hPS b x
            have hxa₀ : x ≠ a₀ := fun h => (Finset.mem_sdiff.mp hxI).2 (h ▸ ha₀L)
            have hPx : decide (Odd (G.degSet P x)) = decide (x = y) := by
              rw [hPodd x]
              simp [hxa₀]
            have hadd : Odd (G.degBool S (flipP b) x + G.degBool S b x) ↔ (x = y) := by
              have h1 : Odd (G.degBool S (flipP b) x + G.degBool S b x) ↔ Odd (G.degSet P x) := by
                rw [hk, Nat.odd_add]
                have he2 : Even (2 * k) := ⟨k, two_mul k⟩
                simp [he2]
              exact h1.trans ⟨fun h => of_decide_eq_true (hPx.symm.trans (decide_eq_true h)),
                              fun h => of_decide_eq_true (hPx.trans (decide_eq_true h))⟩
            rw [Nat.odd_add, ← Nat.not_odd_iff_even] at hadd
            have hiff_assoc : ∀ (P Q R : Prop), ((Q ↔ P) ↔ R) → (P ↔ (Q ↔ R)) := by
              intro P Q R h
              by_cases hp : P <;> by_cases hq : Q <;> by_cases hr : R <;>
                simp [hp, hq, hr] at h ⊢
            exact hiff_assoc _ _ _ hadd
          exact ⟨fun h x hx => (hpt x hx).mp (h x hx), fun h x hx => (hpt x hx).mpr (h x hx)⟩
        by_cases hp : (∀ x ∈ I, ¬ Odd (G.degBool S b₁ x)) ∧ (∀ x ∈ I, ¬ Odd (G.degBool S b₂ x))
        · have hp_flip : (∀ x ∈ I, Odd (G.degBool S (flipP b₁) x) ↔ x = y) ∧
              (∀ x ∈ I, Odd (G.degBool S (flipP b₂) x) ↔ x = y) :=
            ⟨(hpar_flip b₁).mp hp.1, (hpar_flip b₂).mp hp.2⟩
          rw [ite_eq_left ⟨hp.1, hp.2, ⟨a₀, ha₀L, hpath⟩⟩, ite_eq_left hp_flip]
          -- Show `signProd b₁ b₂ = signProd (flipP b₁) (flipP b₂)` since `(σ_x^{degSet P x})² = 1`.
          dsimp [signProd]
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun x _ => ?_
          obtain ⟨k₁, hk₁⟩ := G.degBool_flip_add hPS b₁ x
          obtain ⟨k₂, hk₂⟩ := G.degBool_flip_add hPS b₂ x
          have hsq : ∀ t : ℕ, spin (σ x) ^ (2 * t) = 1 := by
            intro t
            rw [pow_mul]
            have : spin (σ x) ^ 2 = 1 := by rw [sq, spin_mul_self]
            rw [this, one_pow]
          have hpow : ∀ (a c k : ℕ), a + c = G.degSet P x + 2 * k →
              spin (σ x) ^ a = spin (σ x) ^ G.degSet P x * spin (σ x) ^ c := by
            intro a c k hsum_k
            have h1 : spin (σ x) ^ a * spin (σ x) ^ c = spin (σ x) ^ G.degSet P x := by
              rw [← pow_add, hsum_k, pow_add, hsq k, mul_one]
            calc spin (σ x) ^ a
                = spin (σ x) ^ a * (spin (σ x) ^ c * spin (σ x) ^ c) := by
                  rw [← pow_add, ← two_mul, hsq c, mul_one]
              _ = (spin (σ x) ^ a * spin (σ x) ^ c) * spin (σ x) ^ c := by ring
              _ = spin (σ x) ^ G.degSet P x * spin (σ x) ^ c := by rw [h1]
          rw [hpow _ _ k₁ hk₁, hpow _ _ k₂ hk₂]
          calc spin (σ x) ^ G.degBool S b₁ x * spin (σ x) ^ G.degBool S b₂ x
              = 1 * (spin (σ x) ^ G.degBool S b₁ x * spin (σ x) ^ G.degBool S b₂ x) := (one_mul _).symm
            _ = spin (σ x) ^ (2 * G.degSet P x) *
                (spin (σ x) ^ G.degBool S b₁ x * spin (σ x) ^ G.degBool S b₂ x) := by rw [hsq]
            _ = (spin (σ x) ^ G.degSet P x * spin (σ x) ^ G.degBool S b₁ x) *
                (spin (σ x) ^ G.degSet P x * spin (σ x) ^ G.degBool S b₂ x) := by
                rw [two_mul, pow_add]; ring
        · have hnp_flip : ¬ ((∀ x ∈ I, Odd (G.degBool S (flipP b₁) x) ↔ x = y) ∧
              (∀ x ∈ I, Odd (G.degBool S (flipP b₂) x) ↔ x = y)) :=
            fun hf => hp ⟨(hpar_flip b₁).mpr hf.1, (hpar_flip b₂).mpr hf.2⟩
          rw [ite_eq_right (fun h : _ ∧ _ ∧ mConnL m => hp ⟨h.1, h.2.1⟩), ite_eq_right hnp_flip]
      · rw [ite_eq_right hmb, ite_eq_right (fun h => hmb (hclosed_iff.mp h))]
    · -- Disconnected case: LHS is `0`, and RHS is `0` by handshaking on the `m`-open component of `y`.
      simp only [hconn, and_false, ite_false]
      have h0 : (∑ b₁ : E → Bool, if ∀ e, m e = .closed → b₁ e = false then (0 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ => by split_ifs <;> rfl
      rw [h0]
      symm
      refine Finset.sum_eq_zero fun b₁ _ => ?_
      by_cases hmb : ∀ e, m e = .closed → b₁ e = false
      · rw [ite_eq_left hmb, ite_eq_right]
        rintro ⟨hb₁_src, _⟩
        let C : Finset V := Finset.univ.filter fun x => Relation.ReflTransGen (G.singleOpenAdj S m) y x
        have hyC : y ∈ C := by
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Relation.ReflTransGen.refl
        have hCI : C ⊆ I := by
          intro x hxC
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hxC
          have hxU : x ∈ U := by
            rcases Relation.ReflTransGen.cases_tail hxC with rfl | ⟨w, _, hadj⟩
            · exact (Finset.mem_sdiff.mp hy).1
            · obtain ⟨e, heS, _, hends⟩ := hadj
              have heEi := hS heS
              simp only [EdgeGraph.interiorEdges, Finset.mem_filter, Finset.mem_univ, true_and] at heEi
              rcases hends with ⟨_, rfl⟩ | ⟨rfl, _⟩
              · exact heEi.2.1
              · exact heEi.1
          have hxL : x ∉ L := fun hL => hconn ⟨x, hL, hxC⟩
          exact Finset.mem_sdiff.mpr ⟨hxU, hxL⟩
        have heven : Even (∑ x ∈ C, G.degBool S b₁ x) := by
          refine G.even_sum_degBool_of_closed_cut S b₁ C fun e heS hbe => ?_
          have hopen : (m e).isOpen = true := by
            cases hm : m e
            · have := hmb e hm; rw [this] at hbe; exact absurd hbe Bool.false_ne_true
            · rfl
            · rfl
          refine ⟨fun huC => ?_, fun hvC => ?_⟩
          · simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at huC ⊢
            exact huC.tail ⟨e, heS, hopen, Or.inl ⟨rfl, rfl⟩⟩
          · simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hvC ⊢
            exact hvC.tail ⟨e, heS, hopen, Or.inr ⟨rfl, rfl⟩⟩
        have hodd_sum : Odd (∑ x ∈ C, G.degBool S b₁ x) := by
          rw [← Finset.add_sum_erase C _ hyC]
          have hy_odd : Odd (G.degBool S b₁ y) := (hb₁_src y hy).mpr rfl
          have herase_even : Even (∑ x ∈ C.erase y, G.degBool S b₁ x) := by
            have hall : ∀ x ∈ C.erase y, Even (G.degBool S b₁ x) := by
              intro x hx
              rw [← Nat.not_odd_iff_even]
              intro ho
              exact (Finset.mem_erase.mp hx).1 ((hb₁_src x (hCI (Finset.mem_of_mem_erase hx))).mp ho)
            exact Finset.even_sum (fun x => G.degBool S b₁ x) hall
          exact Odd.add_even hy_odd herase_even
        exact (Nat.not_odd_iff_even.mpr heven) hodd_sum
      · exact ite_eq_right hmb
  · rw [Finset.sum_eq_zero fun _ _ => ite_eq_right fun h => hmS h.1,
        Finset.sum_eq_zero fun _ _ => ite_eq_right fun h => hmS h.1]

/-! ### Step 2 & Step 4B: Unified open-cluster decomposition when `A₀` is disconnected from `L` -/

/-- Open cluster of a set `A₀` in `n₁ + n₂` using edges of `S`. -/
noncomputable def clusterIn (G : EdgeGraph V E) (S : Finset E) (A₀ : Finset V)
    (n₁ n₂ : CurrentConfig E) : Finset V :=
  Finset.univ.filter fun x => ∃ a ∈ A₀, G.connectedIn S n₁ n₂ a x

/-- Interior cluster edges `S_in(D) = {e ∈ S | u(e) ∈ D ∧ v(e) ∈ D}`. -/
def edgesIn (G : EdgeGraph V E) (S : Finset E) (D : Finset V) : Finset E :=
  S.filter fun e => G.u e ∈ D ∧ G.v e ∈ D

/-- Exterior cluster edges `S_out(D) = {e ∈ S | u(e) ∉ D ∧ v(e) ∉ D}`. -/
def edgesOut (G : EdgeGraph V E) (S : Finset E) (D : Finset V) : Finset E :=
  S.filter fun e => G.u e ∉ D ∧ G.v e ∉ D

/-- Nonnegative boundary-independent cluster weight `Ψ_D` on `edgesIn G S D`. -/
noncomputable def Ψ_cluster (G : EdgeGraph V E) (S : Finset E) (A₀ D : Finset V) : ℝ :=
  let Sin := edgesIn G S D
  ∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
    if (∀ e ∉ Sin, n₁ e = .closed) ∧ (∀ e ∉ Sin, n₂ e = .closed) ∧
       (∀ x ∈ D, ¬ Odd (G.degOdd Sin n₁ x)) ∧
       (∀ x ∈ D, ¬ Odd (G.degOdd Sin n₂ x)) ∧
       (∀ x : V, (∃ a ∈ A₀, G.connectedIn Sin n₁ n₂ a x) ↔ x ∈ D)
    then G.currWeight Sin n₁ * G.currWeight Sin n₂
    else 0

lemma Ψ_cluster_nonneg (G : EdgeGraph V E) (S : Finset E) (A₀ D : Finset V) :
    0 ≤ Ψ_cluster G S A₀ D :=
  Finset.sum_nonneg fun n₁ _ => Finset.sum_nonneg fun n₂ _ => by
    split_ifs
    · exact mul_nonneg (G.currWeight_nonneg _ n₁) (G.currWeight_nonneg _ n₂)
    · exact le_rfl

lemma connectedIn_mono (G : EdgeGraph V E) {S₁ S₂ : Finset E} (hsub : S₁ ⊆ S₂)
    (n₁ n₂ : CurrentConfig E) {x y : V} (h : G.connectedIn S₁ n₁ n₂ x y) :
    G.connectedIn S₂ n₁ n₂ x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hadj ih =>
    obtain ⟨e, he, hop, hends⟩ := hadj
    exact ih.tail ⟨e, hsub he, hop, hends⟩

lemma connectedIn_congr (G : EdgeGraph V E) (S : Finset E)
    {n₁ n₂ m₁ m₂ : CurrentConfig E}
    (h1 : ∀ e ∈ S, n₁ e = m₁ e) (h2 : ∀ e ∈ S, n₂ e = m₂ e) (x y : V) :
    G.connectedIn S n₁ n₂ x y ↔ G.connectedIn S m₁ m₂ x y := by
  have hadj : G.openAdj S n₁ n₂ = G.openAdj S m₁ m₂ := by
    funext u v
    unfold EdgeGraph.openAdj
    refine propext ⟨fun ⟨e, he, hop, hends⟩ => ⟨e, he, ?_, hends⟩,
                    fun ⟨e, he, hop, hends⟩ => ⟨e, he, ?_, hends⟩⟩
    · rwa [← h1 e he, ← h2 e he]
    · rwa [h1 e he, h2 e he]
  unfold EdgeGraph.connectedIn
  rw [hadj]

lemma connectedIn_stays_of_no_cut (G : EdgeGraph V E) (S : Finset E) (D : Finset V)
    {n₁ n₂ : CurrentConfig E}
    (hcut : ∀ e ∈ S, e ∉ edgesIn G S D ∪ edgesOut G S D → n₁ e = .closed ∧ n₂ e = .closed) :
    (∀ a ∈ D, ∀ x : V, G.connectedIn S n₁ n₂ a x ↔ x ∈ D ∧ G.connectedIn (edgesIn G S D) n₁ n₂ a x) ∧
    (∀ b ∉ D, ∀ x : V, G.connectedIn S n₁ n₂ b x ↔ x ∉ D ∧ G.connectedIn (edgesOut G S D) n₁ n₂ b x) := by
  have hno_open_cut : ∀ e ∈ S, ((n₁ e).isOpen ∨ (n₂ e).isOpen) →
      (G.u e ∈ D ∧ G.v e ∈ D) ∨ (G.u e ∉ D ∧ G.v e ∉ D) := by
    intro e heS hop
    by_cases hmem : e ∈ edgesIn G S D ∪ edgesOut G S D
    · rcases Finset.mem_union.mp hmem with hin | hout
      · exact Or.inl (Finset.mem_filter.mp hin).2
      · exact Or.inr (Finset.mem_filter.mp hout).2
    · obtain ⟨h1, h2⟩ := hcut e heS hmem
      rw [h1, h2] at hop
      simp [EdgeState.isOpen] at hop
  refine ⟨fun a haD x => ⟨fun h => ?_, fun ⟨_, h⟩ => connectedIn_mono G (Finset.filter_subset _ _) n₁ n₂ h⟩,
          fun b hbD x => ⟨fun h => ?_, fun ⟨_, h⟩ => connectedIn_mono G (Finset.filter_subset _ _) n₁ n₂ h⟩⟩
  · induction h with
    | refl => exact ⟨haD, Relation.ReflTransGen.refl⟩
    | @tail w z _ hadj ih =>
      obtain ⟨hwD, hconn_in⟩ := ih
      obtain ⟨e, heS, hop, hends⟩ := hadj
      rcases hno_open_cut e heS hop with ⟨huD, hvD⟩ | ⟨huD, hvD⟩
      · have hzD : z ∈ D := by rcases hends with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> assumption
        exact ⟨hzD, hconn_in.tail ⟨e, Finset.mem_filter.mpr ⟨heS, huD, hvD⟩, hop, hends⟩⟩
      · rcases hends with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact absurd hwD huD
        · exact absurd hwD hvD
  · induction h with
    | refl => exact ⟨hbD, Relation.ReflTransGen.refl⟩
    | @tail w z _ hadj ih =>
      obtain ⟨hwD, hconn_out⟩ := ih
      obtain ⟨e, heS, hop, hends⟩ := hadj
      rcases hno_open_cut e heS hop with ⟨huD, hvD⟩ | ⟨huD, hvD⟩
      · rcases hends with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact absurd huD hwD
        · exact absurd hvD hwD
      · have hzD : z ∉ D := by rcases hends with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> assumption
        exact ⟨hzD, hconn_out.tail ⟨e, Finset.mem_filter.mpr ⟨heS, huD, hvD⟩, hop, hends⟩⟩

/-- **Unified open-cluster decomposition (`eq. (B.2)` and Step 4B exploration):**
Summing over `(n₁, n₂)` on `S ⊆ G.interiorEdges U L` where `A₀ ⊆ U \ L` is disconnected from `L`
decomposes over the cluster `D = clusterIn G S A₀ n₁ n₂ ⊆ U \ L` (`A₀ ⊆ D`) into
`Ψ_cluster G S A₀ D` times the decoupled sum on `edgesOut G S D`. -/
lemma cluster_decomp_not_connected (G : EdgeGraph V E) {U L A₀ : Finset V} {S : Finset E}
    (hS : S ⊆ G.interiorEdges U L) (hA₀ : A₀ ⊆ U \ L) (σ σ' : V → Bool)
    (Q : CurrentConfig E → CurrentConfig E → Prop)
    (Q_out : Finset V → CurrentConfig E → CurrentConfig E → Prop)
    (hQ : ∀ D : Finset V, D ⊆ U \ L → A₀ ⊆ D →
      ∀ n₁_in n₂_in n₁_out n₂_out : CurrentConfig E,
        (∀ e ∉ edgesIn G S D, n₁_in e = .closed) →
        (∀ e ∉ edgesIn G S D, n₂_in e = .closed) →
        (∀ e ∉ edgesOut G S D, n₁_out e = .closed) →
        (∀ e ∉ edgesOut G S D, n₂_out e = .closed) →
        (∀ x : V, (∃ a ∈ A₀, G.connectedIn (edgesIn G S D) n₁_in n₂_in a x) ↔ x ∈ D) →
        (Q (mergeOn (edgesIn G S D) n₁_in n₁_out) (mergeOn (edgesIn G S D) n₂_in n₂_out) ↔
         Q_out D n₁_out n₂_out)) :
    let I := U \ L
    (∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
      if validCurr G S I n₁ ∧ validCurr G S I n₂ ∧ ¬ G.setsConnectedIn S n₁ n₂ A₀ L ∧ Q n₁ n₂
      then (G.currWeight S n₁ * extSign G I S n₁ σ) * (G.currWeight S n₂ * extSign G I S n₂ σ')
      else 0) =
    ∑ D ∈ I.powerset.filter (fun D => A₀ ⊆ D),
      Ψ_cluster G S A₀ D *
        (∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
          if validCurr G (edgesOut G S D) I n₁ ∧ validCurr G (edgesOut G S D) I n₂ ∧ Q_out D n₁ n₂
          then (G.currWeight (edgesOut G S D) n₁ * extSign G I (edgesOut G S D) n₁ σ) *
               (G.currWeight (edgesOut G S D) n₂ * extSign G I (edgesOut G S D) n₂ σ')
          else 0) := by
  intro I
  let 𝓓 : Finset (Finset V) := I.powerset.filter fun D => A₀ ⊆ D
  -- Whenever `¬ G.setsConnectedIn S n₁ n₂ A₀ L`, `clusterIn G S A₀ n₁ n₂ ∈ 𝓓`.
  have hcluster_mem : ∀ n₁ n₂ : CurrentConfig E,
      ¬ G.setsConnectedIn S n₁ n₂ A₀ L → clusterIn G S A₀ n₁ n₂ ∈ 𝓓 := by
    intro n₁ n₂ hnot
    simp only [𝓓, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun x hx => ?_, fun a ha => ?_⟩
    · simp only [clusterIn, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨a, ha, hconn⟩ := hx
      have hxU : x ∈ U := by
        rcases Relation.ReflTransGen.cases_tail hconn with rfl | ⟨w, _, hadj⟩
        · exact (Finset.mem_sdiff.mp (hA₀ ha)).1
        · obtain ⟨e, heS, _, hends⟩ := hadj
          have heEi := hS heS
          simp only [EdgeGraph.interiorEdges, Finset.mem_filter, Finset.mem_univ, true_and] at heEi
          rcases hends with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact heEi.2.1
          · exact heEi.1
      have hxL : x ∉ L := fun hxL => hnot ⟨a, ha, x, hxL, hconn⟩
      exact Finset.mem_sdiff.mpr ⟨hxU, hxL⟩
    · simp only [clusterIn, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨a, ha, Relation.ReflTransGen.refl⟩
  -- Partition LHS over `D ∈ 𝓓`.
  have hpart_D : ∀ n₁ n₂ : CurrentConfig E,
      (if validCurr G S I n₁ ∧ validCurr G S I n₂ ∧ ¬ G.setsConnectedIn S n₁ n₂ A₀ L ∧ Q n₁ n₂
       then (G.currWeight S n₁ * extSign G I S n₁ σ) * (G.currWeight S n₂ * extSign G I S n₂ σ')
       else 0) =
      ∑ D ∈ 𝓓,
        if validCurr G S I n₁ ∧ validCurr G S I n₂ ∧ ¬ G.setsConnectedIn S n₁ n₂ A₀ L ∧
           clusterIn G S A₀ n₁ n₂ = D ∧ Q n₁ n₂
        then (G.currWeight S n₁ * extSign G I S n₁ σ) * (G.currWeight S n₂ * extSign G I S n₂ σ')
        else 0 := by
    intro n₁ n₂
    by_cases hcond : validCurr G S I n₁ ∧ validCurr G S I n₂ ∧ ¬ G.setsConnectedIn S n₁ n₂ A₀ L ∧ Q n₁ n₂
    · rcases hcond with ⟨hv1, hv2, hnot, hq⟩
      rw [ite_eq_left ⟨hv1, hv2, hnot, hq⟩]
      rw [Finset.sum_eq_single (clusterIn G S A₀ n₁ n₂)]
      · rw [ite_eq_left ⟨hv1, hv2, hnot, rfl, hq⟩]
      · intro D _ hDne
        split_ifs with hD'
        · exact absurd hD'.2.2.2.1.symm hDne
        · rfl
      · intro hmem; exact absurd (hcluster_mem n₁ n₂ hnot) hmem
    · split_ifs
      rw [Finset.sum_eq_zero]
      intro D _
      split_ifs with hD'
      · exact absurd ⟨hD'.1, hD'.2.1, hD'.2.2.1, hD'.2.2.2.2⟩ hcond
      · rfl
  simp_rw [hpart_D]
  rw [sum_comm_3]
  refine Finset.sum_congr rfl fun D hD => ?_
  simp only [Finset.mem_filter, Finset.mem_powerset] at hD
  rcases hD with ⟨hDI, hA₀D⟩
  let Sin := edgesIn G S D
  let Sout := edgesOut G S D
  have hdisj : Disjoint Sin Sout := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hsub_S : Sin ∪ Sout ⊆ S :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  -- Characterize the condition for a fixed `D ∈ 𝓓`.
  have hchar : ∀ n₁ n₂ : CurrentConfig E,
      (validCurr G S I n₁ ∧ validCurr G S I n₂ ∧ ¬ G.setsConnectedIn S n₁ n₂ A₀ L ∧
       clusterIn G S A₀ n₁ n₂ = D) ↔
      ((∀ e ∉ Sin ∪ Sout, n₁ e = .closed) ∧ (∀ e ∉ Sin ∪ Sout, n₂ e = .closed) ∧
       (∀ x ∈ I, ¬ Odd (G.degOdd S n₁ x)) ∧ (∀ x ∈ I, ¬ Odd (G.degOdd S n₂ x)) ∧
       (∀ x : V, (∃ a ∈ A₀, G.connectedIn Sin n₁ n₂ a x) ↔ x ∈ D)) := by
    intro n₁ n₂
    refine ⟨fun ⟨⟨hs1, hp1⟩, ⟨hs2, hp2⟩, _, hcl⟩ => ?_, fun ⟨hs1, hs2, hp1, hp2, hcl_in⟩ => ?_⟩
    · have hcut_closed : ∀ e, e ∉ Sin ∪ Sout → n₁ e = .closed ∧ n₂ e = .closed := by
        intro e he
        by_cases heS : e ∈ S
        · by_contra hnot_cl
          have hop : (n₁ e).isOpen ∨ (n₂ e).isOpen := by
            cases h1 : n₁ e <;> cases h2 : n₂ e
            · exact absurd ⟨h1, h2⟩ hnot_cl
            all_goals simp [EdgeState.isOpen]
          have hnot_in : ¬ (G.u e ∈ D ∧ G.v e ∈ D) :=
            fun h => he (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heS, h⟩))
          have hnot_out : ¬ (G.u e ∉ D ∧ G.v e ∉ D) :=
            fun h => he (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heS, h⟩))
          by_cases huD : G.u e ∈ D
          · have hvD : G.v e ∉ D := fun hv => hnot_in ⟨huD, hv⟩
            have hu_cl : G.u e ∈ clusterIn G S A₀ n₁ n₂ := hcl.symm ▸ huD
            simp only [clusterIn, Finset.mem_filter, Finset.mem_univ, true_and] at hu_cl
            obtain ⟨a, ha, hconn⟩ := hu_cl
            have hv_cl : G.v e ∈ clusterIn G S A₀ n₁ n₂ := by
              simp only [clusterIn, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨a, ha, hconn.tail ⟨e, heS, hop, Or.inl ⟨rfl, rfl⟩⟩⟩
            exact hvD (hcl ▸ hv_cl)
          · have hvD : G.v e ∈ D := by
              by_contra hv; exact hnot_out ⟨huD, hv⟩
            have hv_cl : G.v e ∈ clusterIn G S A₀ n₁ n₂ := hcl.symm ▸ hvD
            simp only [clusterIn, Finset.mem_filter, Finset.mem_univ, true_and] at hv_cl
            obtain ⟨a, ha, hconn⟩ := hv_cl
            have hu_cl : G.u e ∈ clusterIn G S A₀ n₁ n₂ := by
              simp only [clusterIn, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨a, ha, hconn.tail ⟨e, heS, hop, Or.inr ⟨rfl, rfl⟩⟩⟩
            exact huD (hcl ▸ hu_cl)
        · exact ⟨hs1 e heS, hs2 e heS⟩
      have hstays := (connectedIn_stays_of_no_cut G S D (fun e _ he => hcut_closed e he)).1
      refine ⟨fun e he => (hcut_closed e he).1, fun e he => (hcut_closed e he).2, hp1, hp2, fun x => ?_⟩
      have hxD : x ∈ D ↔ x ∈ clusterIn G S A₀ n₁ n₂ := by rw [hcl]
      rw [hxD]
      simp only [clusterIn, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨a, ha, hc⟩ => ⟨a, ha, connectedIn_mono G (Finset.filter_subset _ _) n₁ n₂ hc⟩,
              fun ⟨a, ha, hc⟩ => ⟨a, ha, ((hstays a (hA₀D ha) x).mp hc).2⟩⟩
    · have hS1 : ∀ e ∉ S, n₁ e = .closed := fun e he => hs1 e (fun h => he (hsub_S h))
      have hS2 : ∀ e ∉ S, n₂ e = .closed := fun e he => hs2 e (fun h => he (hsub_S h))
      have hstays := (connectedIn_stays_of_no_cut G S D (fun e _ he => ⟨hs1 e he, hs2 e he⟩)).1
      have hcl : clusterIn G S A₀ n₁ n₂ = D := by
        ext x
        simp only [clusterIn, Finset.mem_filter, Finset.mem_univ, true_and, ← hcl_in x]
        exact ⟨fun ⟨a, ha, hc⟩ => ⟨a, ha, ((hstays a (hA₀D ha) x).mp hc).2⟩,
               fun ⟨a, ha, hc⟩ => ⟨a, ha, connectedIn_mono G (Finset.filter_subset _ _) n₁ n₂ hc⟩⟩
      have hnot_conn : ¬ G.setsConnectedIn S n₁ n₂ A₀ L := by
        rintro ⟨a, ha, y, hyL, hc⟩
        have hyD : y ∈ D := by
          rw [← hcl]
          simp only [clusterIn, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨a, ha, hc⟩
        exact (Finset.mem_sdiff.mp (hDI hyD)).2 hyL
      exact ⟨⟨hS1, hp1⟩, ⟨hS2, hp2⟩, hnot_conn, hcl⟩
  have hrew_char : ∀ n₁ n₂ : CurrentConfig E,
      (if validCurr G S I n₁ ∧ validCurr G S I n₂ ∧ ¬ G.setsConnectedIn S n₁ n₂ A₀ L ∧
          clusterIn G S A₀ n₁ n₂ = D ∧ Q n₁ n₂
       then (G.currWeight S n₁ * extSign G I S n₁ σ) * (G.currWeight S n₂ * extSign G I S n₂ σ')
       else 0) =
      if ∀ e ∉ Sin ∪ Sout, n₁ e = .closed then
        if ∀ e ∉ Sin ∪ Sout, n₂ e = .closed then
          if (∀ x ∈ I, ¬ Odd (G.degOdd S n₁ x)) ∧ (∀ x ∈ I, ¬ Odd (G.degOdd S n₂ x)) ∧
             (∀ x : V, (∃ a ∈ A₀, G.connectedIn Sin n₁ n₂ a x) ↔ x ∈ D) ∧ Q n₁ n₂
          then (G.currWeight S n₁ * extSign G I S n₁ σ) * (G.currWeight S n₂ * extSign G I S n₂ σ')
          else 0
        else 0
      else 0 := by
    intro n₁ n₂
    have hiff : (validCurr G S I n₁ ∧ validCurr G S I n₂ ∧ ¬ G.setsConnectedIn S n₁ n₂ A₀ L ∧
        clusterIn G S A₀ n₁ n₂ = D ∧ Q n₁ n₂) ↔
        ((∀ e ∉ Sin ∪ Sout, n₁ e = .closed) ∧ (∀ e ∉ Sin ∪ Sout, n₂ e = .closed) ∧
         (∀ x ∈ I, ¬ Odd (G.degOdd S n₁ x)) ∧ (∀ x ∈ I, ¬ Odd (G.degOdd S n₂ x)) ∧
         (∀ x : V, (∃ a ∈ A₀, G.connectedIn Sin n₁ n₂ a x) ↔ x ∈ D) ∧ Q n₁ n₂) := by
      have hc := hchar n₁ n₂
      exact ⟨fun ⟨h1, h2, h3, h4, hq⟩ =>
               let ⟨a1, a2, a3, a4, a5⟩ := hc.mp ⟨h1, h2, h3, h4⟩
               ⟨a1, a2, a3, a4, a5, hq⟩,
             fun ⟨a1, a2, a3, a4, a5, hq⟩ =>
               let ⟨h1, h2, h3, h4⟩ := hc.mpr ⟨a1, a2, a3, a4, a5⟩
               ⟨h1, h2, h3, h4, hq⟩⟩
    rw [if_congr hiff rfl rfl]
    by_cases h1 : ∀ e ∉ Sin ∪ Sout, n₁ e = .closed
    · rw [ite_eq_left h1]
      by_cases h2 : ∀ e ∉ Sin ∪ Sout, n₂ e = .closed
      · rw [ite_eq_left h2]
        exact if_congr ⟨fun h => h.2.2, fun h => ⟨h1, h2, h⟩⟩ rfl rfl
      · rw [ite_eq_right (fun h => h2 h.2.1), ite_eq_right h2]
    · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1]
  simp_rw [hrew_char]
  -- Split `n₂` and `n₁` on `Sin ∪ Sout`.
  have hsplit_single : ∀ (n_in n_out : CurrentConfig E),
      (∀ e ∉ Sin, n_in e = .closed) → (∀ e ∉ Sout, n_out e = .closed) →
      G.currWeight S (mergeOn Sin n_in n_out) = G.currWeight Sin n_in * G.currWeight Sout n_out ∧
      (∀ x ∈ D, G.degOdd S (mergeOn Sin n_in n_out) x = G.degOdd Sin n_in x) ∧
      (∀ x ∉ D, G.degOdd S (mergeOn Sin n_in n_out) x = G.degOdd Sout n_out x) ∧
      (∀ τ_ext : V → Bool, extSign G I S (mergeOn Sin n_in n_out) τ_ext = extSign G I Sout n_out τ_ext) ∧
      ((∀ x ∈ I, ¬ Odd (G.degOdd S (mergeOn Sin n_in n_out) x)) ↔
       (∀ x ∈ D, ¬ Odd (G.degOdd Sin n_in x)) ∧ (∀ x ∈ I, ¬ Odd (G.degOdd Sout n_out x))) := by
    intro n_in n_out hin hout
    let Scut := S \ (Sin ∪ Sout)
    have hSpart : S = (Sin ∪ Sout) ∪ Scut := (Finset.union_sdiff_of_subset hsub_S).symm
    have hd_cut : Disjoint (Sin ∪ Sout) Scut := Finset.disjoint_sdiff
    have hcut_cl : ∀ e ∈ Scut, mergeOn Sin n_in n_out e = .closed := by
      intro e he
      have he_not : e ∉ Sin ∪ Sout := (Finset.mem_sdiff.mp he).2
      have he1 : e ∉ Sin := fun h => he_not (Finset.mem_union_left _ h)
      have he2 : e ∉ Sout := fun h => he_not (Finset.mem_union_right _ h)
      simp [mergeOn, he1, hout e he2]
    have hcw : G.currWeight S (mergeOn Sin n_in n_out) = G.currWeight Sin n_in * G.currWeight Sout n_out := by
      conv_lhs => rw [hSpart]
      rw [G.currWeight_union_disjoint hd_cut, G.currWeight_union_disjoint hdisj]
      have hcw_cut : G.currWeight Scut (mergeOn Sin n_in n_out) = 1 :=
        Finset.prod_eq_one fun e he => by rw [hcut_cl e he]; rfl
      have hcw_in : G.currWeight Sin (mergeOn Sin n_in n_out) = G.currWeight Sin n_in :=
        G.currWeight_congr Sin fun e he => by simp [mergeOn, he]
      have hcw_out : G.currWeight Sout (mergeOn Sin n_in n_out) = G.currWeight Sout n_out :=
        G.currWeight_congr Sout fun e he => by
          have he1 : e ∉ Sin := Finset.disjoint_right.mp hdisj he
          simp [mergeOn, he1]
      rw [hcw_cut, mul_one, hcw_in, hcw_out]
    have hdeg_all : ∀ x : V,
        G.degOdd S (mergeOn Sin n_in n_out) x = G.degOdd Sin n_in x + G.degOdd Sout n_out x := by
      intro x
      unfold EdgeGraph.degOdd
      conv_lhs => rw [hSpart]
      rw [G.degBool_union_disjoint hd_cut, G.degBool_union_disjoint hdisj]
      have hd0 : G.degBool Scut (fun e => (mergeOn Sin n_in n_out e).isOdd) x = 0 := by
        rw [G.degBool_congr Scut (b₂ := fun _ => false) (fun e he => by rw [hcut_cl e he]; rfl)]
        simp [EdgeGraph.degBool]
      have hdin : G.degBool Sin (fun e => (mergeOn Sin n_in n_out e).isOdd) x = G.degBool Sin (fun e => (n_in e).isOdd) x :=
        G.degBool_congr Sin (fun e he => by simp [mergeOn, he]) x
      have hdout : G.degBool Sout (fun e => (mergeOn Sin n_in n_out e).isOdd) x = G.degBool Sout (fun e => (n_out e).isOdd) x :=
        G.degBool_congr Sout (fun e he => by
          have he1 : e ∉ Sin := Finset.disjoint_right.mp hdisj he
          simp [mergeOn, he1]) x
      rw [hd0, add_zero, hdin, hdout]
    have hdeg_out_zero : ∀ x ∈ D, G.degOdd Sout n_out x = 0 := by
      intro x hxD
      unfold EdgeGraph.degOdd EdgeGraph.degBool
      have hf1 : (Sout.filter fun e => (n_out e).isOdd && decide (G.u e = x)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e he
        have hu : G.u e ∉ D := (Finset.mem_filter.mp he).2.1
        have hne : G.u e ≠ x := fun h => hu (h ▸ hxD)
        simp [hne]
      have hf2 : (Sout.filter fun e => (n_out e).isOdd && decide (G.v e = x)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e he
        have hv : G.v e ∉ D := (Finset.mem_filter.mp he).2.2
        have hne : G.v e ≠ x := fun h => hv (h ▸ hxD)
        simp [hne]
      rw [hf1, hf2]; simp
    have hdeg_in_zero : ∀ x ∉ D, G.degOdd Sin n_in x = 0 := by
      intro x hxD
      unfold EdgeGraph.degOdd EdgeGraph.degBool
      have hf1 : (Sin.filter fun e => (n_in e).isOdd && decide (G.u e = x)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e he
        have hu : G.u e ∈ D := (Finset.mem_filter.mp he).2.1
        have hne : G.u e ≠ x := fun h => hxD (h ▸ hu)
        simp [hne]
      have hf2 : (Sin.filter fun e => (n_in e).isOdd && decide (G.v e = x)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e he
        have hv : G.v e ∈ D := (Finset.mem_filter.mp he).2.2
        have hne : G.v e ≠ x := fun h => hxD (h ▸ hv)
        simp [hne]
      rw [hf1, hf2]; simp
    have hdegD : ∀ x ∈ D, G.degOdd S (mergeOn Sin n_in n_out) x = G.degOdd Sin n_in x :=
      fun x hx => by rw [hdeg_all x, hdeg_out_zero x hx, add_zero]
    have hdegDc : ∀ x ∉ D, G.degOdd S (mergeOn Sin n_in n_out) x = G.degOdd Sout n_out x :=
      fun x hx => by rw [hdeg_all x, hdeg_in_zero x hx, zero_add]
    have hext : ∀ τ_ext : V → Bool, extSign G I S (mergeOn Sin n_in n_out) τ_ext = extSign G I Sout n_out τ_ext := by
      intro τ_ext
      refine Finset.prod_congr rfl fun x hx => ?_
      have hxD : x ∉ D := fun h => (Finset.mem_sdiff.mp hx).2 (hDI h)
      rw [hdegDc x hxD]
    have hpar_split : (∀ x ∈ I, ¬ Odd (G.degOdd S (mergeOn Sin n_in n_out) x)) ↔
        (∀ x ∈ D, ¬ Odd (G.degOdd Sin n_in x)) ∧ (∀ x ∈ I, ¬ Odd (G.degOdd Sout n_out x)) := by
      refine ⟨fun h => ⟨fun x hx => ?_, fun x hx => ?_⟩, fun ⟨h1, h2⟩ x hx => ?_⟩
      · rw [← hdegD x hx]; exact h x (hDI hx)
      · by_cases hxD : x ∈ D
        · rw [hdeg_out_zero x hxD]; simp
        · rw [← hdegDc x hxD]; exact h x hx
      · by_cases hxD : x ∈ D
        · rw [hdegD x hxD]; exact h1 x hxD
        · rw [hdegDc x hxD]; exact h2 x hx
    exact ⟨hcw, hdegD, hdegDc, hext, hpar_split⟩
  have hn₂_split : ∀ n₁ : CurrentConfig E,
      (∑ n₂ : CurrentConfig E,
        if ∀ e ∉ Sin ∪ Sout, n₁ e = .closed then
          if ∀ e ∉ Sin ∪ Sout, n₂ e = .closed then
            if (∀ x ∈ I, ¬ Odd (G.degOdd S n₁ x)) ∧ (∀ x ∈ I, ¬ Odd (G.degOdd S n₂ x)) ∧
               (∀ x : V, (∃ a ∈ A₀, G.connectedIn Sin n₁ n₂ a x) ↔ x ∈ D) ∧ Q n₁ n₂
            then (G.currWeight S n₁ * extSign G I S n₁ σ) * (G.currWeight S n₂ * extSign G I S n₂ σ')
            else 0
          else 0
        else 0) =
      if ∀ e ∉ Sin ∪ Sout, n₁ e = .closed then
        ∑ n₂_in : CurrentConfig E, ∑ n₂_out : CurrentConfig E,
          if (∀ e ∉ Sin, n₂_in e = .closed) ∧ (∀ e ∉ Sout, n₂_out e = .closed) then
            if (∀ x ∈ I, ¬ Odd (G.degOdd S n₁ x)) ∧
               (∀ x ∈ I, ¬ Odd (G.degOdd S (mergeOn Sin n₂_in n₂_out) x)) ∧
               (∀ x : V, (∃ a ∈ A₀, G.connectedIn Sin n₁ (mergeOn Sin n₂_in n₂_out) a x) ↔ x ∈ D) ∧
               Q n₁ (mergeOn Sin n₂_in n₂_out)
            then (G.currWeight S n₁ * extSign G I S n₁ σ) *
                 (G.currWeight S (mergeOn Sin n₂_in n₂_out) * extSign G I S (mergeOn Sin n₂_in n₂_out) σ')
            else 0
          else 0
      else 0 := by
    intro n₁
    by_cases h1 : ∀ e ∉ Sin ∪ Sout, n₁ e = .closed
    · simp_rw [ite_eq_left h1]
      exact sum_supported_union_disjoint EdgeState.closed hdisj _
    · simp_rw [ite_eq_right h1]
      exact Finset.sum_const_zero
  simp_rw [hn₂_split]
  rw [sum_supported_union_disjoint EdgeState.closed hdisj]
  -- Expand the 4-fold sum `(n₁_in, n₁_out, n₂_in, n₂_out)` and factor `(n₁_in, n₂_in)` from `(n₁_out, n₂_out)`.
  unfold Ψ_cluster
  dsimp only
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  -- Rearrange LHS `(∑ n₁_in, ∑ n₁_out, ∑ n₂_in, ∑ n₂_out)` to `(∑ n₁_in, ∑ n₂_in, ∑ n₁_out, ∑ n₂_out)`.
  have hpull_1 :
      (∑ n₁_in : CurrentConfig E, ∑ n₁_out : CurrentConfig E,
        if (∀ e ∉ Sin, n₁_in e = .closed) ∧ (∀ e ∉ Sout, n₁_out e = .closed) then
          ∑ n₂_in : CurrentConfig E, ∑ n₂_out : CurrentConfig E,
            if (∀ e ∉ Sin, n₂_in e = .closed) ∧ (∀ e ∉ Sout, n₂_out e = .closed) then
              if (∀ x ∈ I, ¬ Odd (G.degOdd S (mergeOn Sin n₁_in n₁_out) x)) ∧
                 (∀ x ∈ I, ¬ Odd (G.degOdd S (mergeOn Sin n₂_in n₂_out) x)) ∧
                 (∀ x : V, (∃ a ∈ A₀, G.connectedIn Sin (mergeOn Sin n₁_in n₁_out) (mergeOn Sin n₂_in n₂_out) a x) ↔ x ∈ D) ∧
                 Q (mergeOn Sin n₁_in n₁_out) (mergeOn Sin n₂_in n₂_out)
              then (G.currWeight S (mergeOn Sin n₁_in n₁_out) * extSign G I S (mergeOn Sin n₁_in n₁_out) σ) *
                   (G.currWeight S (mergeOn Sin n₂_in n₂_out) * extSign G I S (mergeOn Sin n₂_in n₂_out) σ')
              else 0
            else 0
        else 0) =
      ∑ n₁_in : CurrentConfig E, ∑ n₂_in : CurrentConfig E,
        ∑ n₁_out : CurrentConfig E, ∑ n₂_out : CurrentConfig E,
          if ((∀ e ∉ Sin, n₁_in e = .closed) ∧ (∀ e ∉ Sout, n₁_out e = .closed)) ∧
             ((∀ e ∉ Sin, n₂_in e = .closed) ∧ (∀ e ∉ Sout, n₂_out e = .closed)) then
            if (∀ x ∈ I, ¬ Odd (G.degOdd S (mergeOn Sin n₁_in n₁_out) x)) ∧
               (∀ x ∈ I, ¬ Odd (G.degOdd S (mergeOn Sin n₂_in n₂_out) x)) ∧
               (∀ x : V, (∃ a ∈ A₀, G.connectedIn Sin (mergeOn Sin n₁_in n₁_out) (mergeOn Sin n₂_in n₂_out) a x) ↔ x ∈ D) ∧
               Q (mergeOn Sin n₁_in n₁_out) (mergeOn Sin n₂_in n₂_out)
            then (G.currWeight S (mergeOn Sin n₁_in n₁_out) * extSign G I S (mergeOn Sin n₁_in n₁_out) σ) *
                 (G.currWeight S (mergeOn Sin n₂_in n₂_out) * extSign G I S (mergeOn Sin n₂_in n₂_out) σ')
            else 0
          else 0 := by
    refine Finset.sum_congr rfl fun n₁_in _ => ?_
    have hinner : ∀ n₁_out : CurrentConfig E,
        (if (∀ e ∉ Sin, n₁_in e = .closed) ∧ (∀ e ∉ Sout, n₁_out e = .closed) then
          ∑ n₂_in : CurrentConfig E, ∑ n₂_out : CurrentConfig E,
            if (∀ e ∉ Sin, n₂_in e = .closed) ∧ (∀ e ∉ Sout, n₂_out e = .closed) then
              if (∀ x ∈ I, ¬ Odd (G.degOdd S (mergeOn Sin n₁_in n₁_out) x)) ∧
                 (∀ x ∈ I, ¬ Odd (G.degOdd S (mergeOn Sin n₂_in n₂_out) x)) ∧
                 (∀ x : V, (∃ a ∈ A₀, G.connectedIn Sin (mergeOn Sin n₁_in n₁_out) (mergeOn Sin n₂_in n₂_out) a x) ↔ x ∈ D) ∧
                 Q (mergeOn Sin n₁_in n₁_out) (mergeOn Sin n₂_in n₂_out)
              then (G.currWeight S (mergeOn Sin n₁_in n₁_out) * extSign G I S (mergeOn Sin n₁_in n₁_out) σ) *
                   (G.currWeight S (mergeOn Sin n₂_in n₂_out) * extSign G I S (mergeOn Sin n₂_in n₂_out) σ')
              else 0
            else 0
        else 0) =
        ∑ n₂_in : CurrentConfig E, ∑ n₂_out : CurrentConfig E,
          if ((∀ e ∉ Sin, n₁_in e = .closed) ∧ (∀ e ∉ Sout, n₁_out e = .closed)) ∧
             ((∀ e ∉ Sin, n₂_in e = .closed) ∧ (∀ e ∉ Sout, n₂_out e = .closed)) then
            if (∀ x ∈ I, ¬ Odd (G.degOdd S (mergeOn Sin n₁_in n₁_out) x)) ∧
               (∀ x ∈ I, ¬ Odd (G.degOdd S (mergeOn Sin n₂_in n₂_out) x)) ∧
               (∀ x : V, (∃ a ∈ A₀, G.connectedIn Sin (mergeOn Sin n₁_in n₁_out) (mergeOn Sin n₂_in n₂_out) a x) ↔ x ∈ D) ∧
               Q (mergeOn Sin n₁_in n₁_out) (mergeOn Sin n₂_in n₂_out)
            then (G.currWeight S (mergeOn Sin n₁_in n₁_out) * extSign G I S (mergeOn Sin n₁_in n₁_out) σ) *
                 (G.currWeight S (mergeOn Sin n₂_in n₂_out) * extSign G I S (mergeOn Sin n₂_in n₂_out) σ')
            else 0
          else 0 := by
      intro n₁_out
      by_cases h1 : (∀ e ∉ Sin, n₁_in e = .closed) ∧ (∀ e ∉ Sout, n₁_out e = .closed)
      · rw [ite_eq_left h1]
        exact Finset.sum_congr rfl fun n₂_in _ => Finset.sum_congr rfl fun n₂_out _ =>
          if_congr ⟨fun h2 => ⟨h1, h2⟩, fun h => h.2⟩ rfl rfl
      · rw [ite_eq_right h1]
        exact (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          ite_eq_right fun h => h1 h.1).symm
    simp_rw [hinner]
    exact Finset.sum_comm
  rw [hpull_1]
  refine Finset.sum_congr rfl fun n₁_in _ => Finset.sum_congr rfl fun n₂_in _ =>
    Finset.sum_congr rfl fun n₁_out _ => Finset.sum_congr rfl fun n₂_out _ => ?_
  by_cases h_all_supp :
      ((∀ e ∉ Sin, n₁_in e = .closed) ∧ (∀ e ∉ Sout, n₁_out e = .closed)) ∧
      ((∀ e ∉ Sin, n₂_in e = .closed) ∧ (∀ e ∉ Sout, n₂_out e = .closed))
  · rcases h_all_supp with ⟨⟨h1in, h1out⟩, ⟨h2in, h2out⟩⟩
    rw [ite_eq_left ⟨⟨h1in, h1out⟩, ⟨h2in, h2out⟩⟩]
    obtain ⟨hcw1, _, _, hext1, hpar1⟩ := hsplit_single n₁_in n₁_out h1in h1out
    obtain ⟨hcw2, _, _, hext2, hpar2⟩ := hsplit_single n₂_in n₂_out h2in h2out
    have hconn_in_eq : ∀ a x : V,
        G.connectedIn Sin (mergeOn Sin n₁_in n₁_out) (mergeOn Sin n₂_in n₂_out) a x ↔
        G.connectedIn Sin n₁_in n₂_in a x :=
      connectedIn_congr G Sin (fun e he => by simp [mergeOn, he]) (fun e he => by simp [mergeOn, he])
    rw [hcw1, hcw2, hext1, hext2]
    by_cases hcl_ok : ∀ x : V, (∃ a ∈ A₀, G.connectedIn Sin n₁_in n₂_in a x) ↔ x ∈ D
    · have hQ_eq := hQ D hDI hA₀D n₁_in n₂_in n₁_out n₂_out h1in h2in h1out h2out hcl_ok
      have hcl_m : ∀ x : V,
          (∃ a ∈ A₀, G.connectedIn Sin (mergeOn Sin n₁_in n₁_out) (mergeOn Sin n₂_in n₂_out) a x) ↔ x ∈ D := by
        simp_rw [hconn_in_eq]; exact hcl_ok
      by_cases h_in_par : (∀ x ∈ D, ¬ Odd (G.degOdd Sin n₁_in x)) ∧ (∀ x ∈ D, ¬ Odd (G.degOdd Sin n₂_in x))
      · have hIn_ok : (∀ e ∉ edgesIn G S D, n₁_in e = .closed) ∧
            (∀ e ∉ edgesIn G S D, n₂_in e = .closed) ∧
            (∀ x ∈ D, ¬ Odd (G.degOdd (edgesIn G S D) n₁_in x)) ∧
            (∀ x ∈ D, ¬ Odd (G.degOdd (edgesIn G S D) n₂_in x)) ∧
            (∀ x : V, (∃ a ∈ A₀, G.connectedIn (edgesIn G S D) n₁_in n₂_in a x) ↔ x ∈ D) :=
          ⟨h1in, h2in, h_in_par.1, h_in_par.2, hcl_ok⟩
        by_cases h_out_ok : validCurr G Sout I n₁_out ∧ validCurr G Sout I n₂_out ∧ Q_out D n₁_out n₂_out
        · have hL_ok : (∀ x ∈ I, ¬ Odd (G.degOdd S (mergeOn Sin n₁_in n₁_out) x)) ∧
              (∀ x ∈ I, ¬ Odd (G.degOdd S (mergeOn Sin n₂_in n₂_out) x)) ∧
              (∀ x : V, (∃ a ∈ A₀, G.connectedIn Sin (mergeOn Sin n₁_in n₁_out) (mergeOn Sin n₂_in n₂_out) a x) ↔ x ∈ D) ∧
              Q (mergeOn Sin n₁_in n₁_out) (mergeOn Sin n₂_in n₂_out) :=
            ⟨hpar1.mpr ⟨h_in_par.1, h_out_ok.1.2⟩, hpar2.mpr ⟨h_in_par.2, h_out_ok.2.1.2⟩,
             hcl_m, hQ_eq.mpr h_out_ok.2.2⟩
          rw [ite_eq_left hL_ok, ite_eq_left hIn_ok, ite_eq_left h_out_ok]
          ring
        · have hnL : ¬ ((∀ x ∈ I, ¬ Odd (G.degOdd S (mergeOn Sin n₁_in n₁_out) x)) ∧
              (∀ x ∈ I, ¬ Odd (G.degOdd S (mergeOn Sin n₂_in n₂_out) x)) ∧
              (∀ x : V, (∃ a ∈ A₀, G.connectedIn Sin (mergeOn Sin n₁_in n₁_out) (mergeOn Sin n₂_in n₂_out) a x) ↔ x ∈ D) ∧
              Q (mergeOn Sin n₁_in n₁_out) (mergeOn Sin n₂_in n₂_out)) :=
            fun ⟨hp1, hp2, _, hq⟩ => h_out_ok ⟨⟨h1out, (hpar1.mp hp1).2⟩, ⟨h2out, (hpar2.mp hp2).2⟩, hQ_eq.mp hq⟩
          rw [ite_eq_right hnL, ite_eq_right h_out_ok, mul_zero]
      · have hnL : ¬ ((∀ x ∈ I, ¬ Odd (G.degOdd S (mergeOn Sin n₁_in n₁_out) x)) ∧
            (∀ x ∈ I, ¬ Odd (G.degOdd S (mergeOn Sin n₂_in n₂_out) x)) ∧
            (∀ x : V, (∃ a ∈ A₀, G.connectedIn Sin (mergeOn Sin n₁_in n₁_out) (mergeOn Sin n₂_in n₂_out) a x) ↔ x ∈ D) ∧
            Q (mergeOn Sin n₁_in n₁_out) (mergeOn Sin n₂_in n₂_out)) :=
          fun ⟨hp1, hp2, _, _⟩ => h_in_par ⟨(hpar1.mp hp1).1, (hpar2.mp hp2).1⟩
        have hnIn : ¬ ((∀ e ∉ edgesIn G S D, n₁_in e = .closed) ∧
            (∀ e ∉ edgesIn G S D, n₂_in e = .closed) ∧
            (∀ x ∈ D, ¬ Odd (G.degOdd (edgesIn G S D) n₁_in x)) ∧
            (∀ x ∈ D, ¬ Odd (G.degOdd (edgesIn G S D) n₂_in x)) ∧
            (∀ x : V, (∃ a ∈ A₀, G.connectedIn (edgesIn G S D) n₁_in n₂_in a x) ↔ x ∈ D)) :=
          fun h => h_in_par ⟨h.2.2.1, h.2.2.2.1⟩
        rw [ite_eq_right hnL, ite_eq_right hnIn, zero_mul]
    · have hncl_m : ¬ (∀ x : V, (∃ a ∈ A₀, G.connectedIn Sin (mergeOn Sin n₁_in n₁_out) (mergeOn Sin n₂_in n₂_out) a x) ↔ x ∈ D) := by
        simp_rw [hconn_in_eq]; exact hcl_ok
      rw [ite_eq_right (fun h => hncl_m h.2.2.1), ite_eq_right (fun h => hcl_ok h.2.2.2.2), zero_mul]
  · rw [ite_eq_right h_all_supp]
    by_cases h_in_supp : (∀ e ∉ Sin, n₁_in e = .closed) ∧ (∀ e ∉ Sin, n₂_in e = .closed)
    · have hnot_out : ¬ ((∀ e ∉ Sout, n₁_out e = .closed) ∧ (∀ e ∉ Sout, n₂_out e = .closed)) :=
        fun hout => h_all_supp ⟨⟨h_in_supp.1, hout.1⟩, ⟨h_in_supp.2, hout.2⟩⟩
      rw [ite_eq_right (fun h : validCurr G Sout I n₁_out ∧ validCurr G Sout I n₂_out ∧ _ =>
        hnot_out ⟨h.1.1, h.2.1.1⟩), mul_zero]
    · rw [ite_eq_right (fun h => h_in_supp ⟨h.1, h.2.1⟩), zero_mul]

/-! ### Step 4B, Step 3, and Step 4A: `0 ≤ M_local ≤ P_i * Z_local σ * Z_local σ'` -/

/-- **Step 4B (Exploration + single-vertex switching):**
For any `B ⊆ U \ L` and `S ⊆ G.interiorEdges U L`, `0 ≤ M_local G U L B S σ σ`. -/
lemma M_local_diag_nonneg (G : EdgeGraph V E) (U L : Finset V) (σ : V → Bool) :
    ∀ B : Finset V, B ⊆ U \ L → ∀ S : Finset E, S ⊆ G.interiorEdges U L →
      0 ≤ M_local G U L B S σ σ := by
  intro B
  induction B using Finset.strongInduction with
  | H B ih =>
    intro hBI S hS
    by_cases hBne : B.Nonempty
    · obtain ⟨y, hyB⟩ := hBne
      let B' := B.erase y
      have hBins : B = insert y B' := (Finset.insert_erase hyB).symm
      have hyI : y ∈ U \ L := hBI hyB
      have hB'I : B' ⊆ U \ L := (Finset.erase_subset y B).trans hBI
      have hsplit_ev : ∀ n₁ n₂ : CurrentConfig E,
          G.setsConnectedIn S n₁ n₂ B L ↔
          G.setsConnectedIn S n₁ n₂ {y} L ∨
            (¬ G.setsConnectedIn S n₁ n₂ {y} L ∧ G.setsConnectedIn S n₁ n₂ B' L) := by
        intro n₁ n₂
        have hins_ev : G.setsConnectedIn S n₁ n₂ B L ↔
            G.setsConnectedIn S n₁ n₂ {y} L ∨ G.setsConnectedIn S n₁ n₂ B' L := by
          rw [hBins]
          unfold EdgeGraph.setsConnectedIn
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨a, ha, b, hb, hc⟩ => ha.elim (fun ha_eq => Or.inl ⟨a, ha_eq, b, hb, hc⟩)
                                                    (fun ha' => Or.inr ⟨a, ha', b, hb, hc⟩),
                 fun h => h.elim (fun ⟨a, ha_eq, b, hb, hc⟩ => ⟨a, Or.inl ha_eq, b, hb, hc⟩)
                                 (fun ⟨a, ha', b, hb, hc⟩ => ⟨a, Or.inr ha', b, hb, hc⟩)⟩
        rw [hins_ev]
        exact ⟨fun h => h.elim Or.inl (fun h2 => by
                 by_cases h1 : G.setsConnectedIn S n₁ n₂ {y} L
                 · exact Or.inl h1
                 · exact Or.inr ⟨h1, h2⟩),
               fun h => h.elim Or.inl (fun h2 => Or.inr h2.2)⟩
      have hsplit_sum : M_local G U L B S σ σ =
          M_local G U L {y} S σ σ +
          (∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
            if validCurr G S (U \ L) n₁ ∧ validCurr G S (U \ L) n₂ ∧
               ¬ G.setsConnectedIn S n₁ n₂ {y} L ∧ G.setsConnectedIn S n₁ n₂ B' L
            then (G.currWeight S n₁ * extSign G (U \ L) S n₁ σ) *
                 (G.currWeight S n₂ * extSign G (U \ L) S n₂ σ)
            else 0) := by
        unfold M_local
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n₁ _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n₂ _ => ?_
        have hev := hsplit_ev n₁ n₂
        by_cases hv1 : validCurr G S (U \ L) n₁ <;>
          by_cases hv2 : validCurr G S (U \ L) n₂ <;>
          by_cases h1 : G.setsConnectedIn S n₁ n₂ {y} L <;>
          by_cases h2 : G.setsConnectedIn S n₁ n₂ B' L <;>
          simp [hv1, hv2, hev, h1, h2]
      rw [hsplit_sum]
      refine add_nonneg ?_ ?_
      · rw [M_local_singleton_eq_sq G hS hyI σ]
        exact sq_nonneg _
      · rw [cluster_decomp_not_connected G hS (Finset.singleton_subset_iff.mpr hyI) σ σ
          (fun n₁ n₂ => G.setsConnectedIn S n₁ n₂ B' L)
          (fun D n₁ n₂ => G.setsConnectedIn (edgesOut G S D) n₁ n₂ (B' \ D) L)]
        · refine Finset.sum_nonneg fun D _ => mul_nonneg (Ψ_cluster_nonneg G S {y} D) ?_
          change 0 ≤ M_local G U L (B' \ D) (edgesOut G S D) σ σ
          have hssub : B' \ D ⊂ B :=
            lt_of_le_of_lt Finset.sdiff_subset (Finset.erase_ssubset hyB)
          exact ih (B' \ D) hssub (Finset.sdiff_subset.trans hB'I)
            (edgesOut G S D) ((Finset.filter_subset _ _).trans hS)
        · intro D hDI hyD n₁_in n₂_in n₁_out n₂_out h1in h2in h1out h2out _
          let m₁ := mergeOn (edgesIn G S D) n₁_in n₁_out
          let m₂ := mergeOn (edgesIn G S D) n₂_in n₂_out
          have hcut_cl : ∀ e ∈ S, e ∉ edgesIn G S D ∪ edgesOut G S D → m₁ e = .closed ∧ m₂ e = .closed := by
            intro e _ he
            have he1 : e ∉ edgesIn G S D := fun h => he (Finset.mem_union_left _ h)
            have he2 : e ∉ edgesOut G S D := fun h => he (Finset.mem_union_right _ h)
            exact ⟨by simp [m₁, mergeOn, he1, h1out e he2], by simp [m₂, mergeOn, he1, h2out e he2]⟩
          have ⟨hstays_in, hstays_out⟩ := connectedIn_stays_of_no_cut G S D hcut_cl
          have hconn_out_eq : ∀ b z : V,
              G.connectedIn (edgesOut G S D) m₁ m₂ b z ↔
              G.connectedIn (edgesOut G S D) n₁_out n₂_out b z :=
            connectedIn_congr G (edgesOut G S D)
              (fun e he => by
                have he1 : e ∉ edgesIn G S D := fun h =>
                  (Finset.mem_filter.mp he).2.1 (Finset.mem_filter.mp h).2.1
                simp [m₁, mergeOn, he1])
              (fun e he => by
                have he1 : e ∉ edgesIn G S D := fun h =>
                  (Finset.mem_filter.mp he).2.1 (Finset.mem_filter.mp h).2.1
                simp [m₂, mergeOn, he1])
          refine ⟨fun ⟨b, hbB', z, hzL, hc⟩ => ?_, fun ⟨b, hb, z, hzL, hc⟩ => ?_⟩
          · have hbD : b ∉ D := fun hb_in =>
              (Finset.mem_sdiff.mp (hDI ((hstays_in b hb_in z).mp hc).1)).2 hzL
            exact ⟨b, Finset.mem_sdiff.mpr ⟨hbB', hbD⟩, z, hzL,
              (hconn_out_eq b z).mp ((hstays_out b hbD z).mp hc).2⟩
          · rcases Finset.mem_sdiff.mp hb with ⟨hbB', _⟩
            exact ⟨b, hbB', z, hzL,
              connectedIn_mono G (Finset.filter_subset _ _) m₁ m₂ ((hconn_out_eq b z).mpr hc)⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hBne]
      unfold M_local EdgeGraph.setsConnectedIn
      simp

lemma collapsedConnectProb_eq (G : EdgeGraph V E) (U L B : Finset V) :
    G.collapsedConnectProb U L B =
      M_local G U L B (G.interiorEdges U L) (fun _ => true) (fun _ => true) /
      (Z_local G U L (G.interiorEdges U L) (fun _ => true) ^ 2) := by
  unfold EdgeGraph.collapsedConnectProb M_local Z_local
  dsimp only
  have hext_one : ∀ n : CurrentConfig E,
      extSign G (U \ L) (G.interiorEdges U L) n (fun _ => true) = 1 :=
    fun _ => Finset.prod_eq_one fun _ _ => by simp [spin]
  refine congrArg₂ (· / ·) ?_ ?_
  · refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
    rw [hext_one n₁, hext_one n₂, mul_one, mul_one]
    have hcond_eq :
        ((∀ e ∉ G.interiorEdges U L, n₁ e = .closed ∧ n₂ e = .closed) ∧
         (∀ x ∈ U \ L, ¬ Odd (((G.interiorEdges U L).filter fun e => (n₁ e).isOdd && decide (G.u e = x)).card +
                              ((G.interiorEdges U L).filter fun e => (n₁ e).isOdd && decide (G.v e = x)).card)) ∧
         (∀ x ∈ U \ L, ¬ Odd (((G.interiorEdges U L).filter fun e => (n₂ e).isOdd && decide (G.u e = x)).card +
                              ((G.interiorEdges U L).filter fun e => (n₂ e).isOdd && decide (G.v e = x)).card)) ∧
         G.setsConnectedIn (G.interiorEdges U L) n₁ n₂ B L) ↔
        (validCurr G (G.interiorEdges U L) (U \ L) n₁ ∧
         validCurr G (G.interiorEdges U L) (U \ L) n₂ ∧
         G.setsConnectedIn (G.interiorEdges U L) n₁ n₂ B L) := by
      unfold validCurr EdgeGraph.degOdd EdgeGraph.degBool
      exact ⟨fun ⟨h12, hp1, hp2, hc⟩ => ⟨⟨fun e he => (h12 e he).1, hp1⟩, ⟨fun e he => (h12 e he).2, hp2⟩, hc⟩,
             fun ⟨⟨h1, hp1⟩, ⟨h2, hp2⟩, hc⟩ => ⟨fun e he => ⟨h1 e he, h2 e he⟩, hp1, hp2, hc⟩⟩
    exact if_congr hcond_eq rfl rfl
  · rw [mul_pow, sq ((2 : ℝ) ^ _), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    refine congrArg₂ (· * ·) (congrArg ((2 : ℝ) ^ ·) ?_) rfl
    ring

/-- **Equation `(B.1)` (`meet:bound`) of Lemma B.1:**
`0 ≤ M_i(σ, σ') ≤ P_i * Z_i(σ) * Z_i(σ')` for all boundary spin configurations `σ, σ'`. -/
lemma M_local_bounds (G : EdgeGraph V E) {U L B : Finset V} (hB : B ⊆ U \ L)
    (σ σ' : V → Bool) :
    let Ei := G.interiorEdges U L
    0 ≤ M_local G U L B Ei σ σ' ∧
    M_local G U L B Ei σ σ' ≤
      G.collapsedConnectProb U L B * (Z_local G U L Ei σ * Z_local G U L Ei σ') := by
  intro Ei
  let I := U \ L
  let 𝓓 := I.powerset.filter fun D => B ⊆ D
  have hN_eq : ∀ τ₁ τ₂ : V → Bool,
      N_local G U L B Ei τ₁ τ₂ =
      ∑ D ∈ 𝓓, Ψ_cluster G Ei B D * Z_local G U L (edgesOut G Ei D) τ₁ *
        Z_local G U L (edgesOut G Ei D) τ₂ := by
    intro τ₁ τ₂
    have hcl := cluster_decomp_not_connected G (Finset.Subset.refl Ei) hB τ₁ τ₂
      (fun _ _ => True) (fun _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl)
    simp only [and_true] at hcl
    unfold N_local
    rw [hcl]
    refine Finset.sum_congr rfl fun D _ => ?_
    have hprod : (∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
        if validCurr G (edgesOut G Ei D) I n₁ ∧ validCurr G (edgesOut G Ei D) I n₂
        then (G.currWeight (edgesOut G Ei D) n₁ * extSign G I (edgesOut G Ei D) n₁ τ₁) *
             (G.currWeight (edgesOut G Ei D) n₂ * extSign G I (edgesOut G Ei D) n₂ τ₂)
        else 0) =
        Z_local G U L (edgesOut G Ei D) τ₁ * Z_local G U L (edgesOut G Ei D) τ₂ := by
      unfold Z_local
      simp_rw [G.partFnOn_eq_sum_curr]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n₂ _ => ?_
      by_cases h1 : validCurr G (edgesOut G Ei D) I n₁ <;>
        by_cases h2 : validCurr G (edgesOut G Ei D) I n₂ <;> simp [I, h1, h2]
    rw [hprod, mul_assoc]
  -- Lower bound `0 ≤ M_local G U L B Ei σ σ'` via Cauchy–Schwarz on `N_local` + `M_local_diag_nonneg`.
  have hM_nn : 0 ≤ M_local G U L B Ei σ σ' := by
    have hdiag1 : N_local G U L B Ei σ σ ≤ Z_local G U L Ei σ ^ 2 := by
      have h0 := M_local_diag_nonneg G U L σ B hB Ei (Finset.Subset.refl Ei)
      have hsum := M_local_add_N_local G U L B Ei σ σ
      rw [← sq] at hsum
      linarith
    have hdiag2 : N_local G U L B Ei σ' σ' ≤ Z_local G U L Ei σ' ^ 2 := by
      have h0 := M_local_diag_nonneg G U L σ' B hB Ei (Finset.Subset.refl Ei)
      have hsum := M_local_add_N_local G U L B Ei σ' σ'
      rw [← sq] at hsum
      linarith
    have hN1_nn : 0 ≤ N_local G U L B Ei σ σ := by
      rw [hN_eq σ σ]
      exact Finset.sum_nonneg fun D _ =>
        mul_nonneg (mul_nonneg (Ψ_cluster_nonneg G Ei B D) (Z_local_pos G U L _ σ).le)
          (Z_local_pos G U L _ σ).le
    have hN2_nn : 0 ≤ N_local G U L B Ei σ' σ' := by
      rw [hN_eq σ' σ']
      exact Finset.sum_nonneg fun D _ =>
        mul_nonneg (mul_nonneg (Ψ_cluster_nonneg G Ei B D) (Z_local_pos G U L _ σ').le)
          (Z_local_pos G U L _ σ').le
    have hcs : N_local G U L B Ei σ σ' ^ 2 ≤
        N_local G U L B Ei σ σ * N_local G U L B Ei σ' σ' := by
      rw [hN_eq σ σ', hN_eq σ σ, hN_eq σ' σ']
      simpa only [sq, mul_assoc] using weighted_sq_sum_mul_le 𝓓
        (fun D => Ψ_cluster G Ei B D)
        (fun D => Z_local G U L (edgesOut G Ei D) σ)
        (fun D => Z_local G U L (edgesOut G Ei D) σ')
        (fun D _ => Ψ_cluster_nonneg G Ei B D)
    have hsq_le : N_local G U L B Ei σ σ' ^ 2 ≤ (Z_local G U L Ei σ * Z_local G U L Ei σ') ^ 2 := by
      rw [mul_pow]
      exact hcs.trans (mul_le_mul hdiag1 hdiag2 hN2_nn (sq_nonneg _))
    have hZprod_nn : 0 ≤ Z_local G U L Ei σ * Z_local G U L Ei σ' :=
      mul_nonneg (Z_local_pos G U L Ei σ).le (Z_local_pos G U L Ei σ').le
    have habs : |N_local G U L B Ei σ σ'| ≤ Z_local G U L Ei σ * Z_local G U L Ei σ' := by
      have := sq_le_sq.mp hsq_le
      rwa [abs_of_nonneg hZprod_nn] at this
    have hN_le : N_local G U L B Ei σ σ' ≤ Z_local G U L Ei σ * Z_local G U L Ei σ' :=
      (le_abs_self _).trans habs
    linarith [M_local_add_N_local G U L B Ei σ σ']
  -- Upper bound via `EdgeGraph.partFnOn_ratio_ge_plus` (Step 3).
  refine ⟨hM_nn, ?_⟩
  have hZσ := Z_local_pos G U L Ei σ
  have hZσ' := Z_local_pos G U L Ei σ'
  have hZp := Z_local_pos G U L Ei (fun _ => true)
  have hrat_D : ∀ D ∈ 𝓓, ∀ τ_ext : V → Bool,
      Z_local G U L (edgesOut G Ei D) (fun _ => true) / Z_local G U L Ei (fun _ => true) ≤
      Z_local G U L (edgesOut G Ei D) τ_ext / Z_local G U L Ei τ_ext := by
    intro D _ τ_ext
    unfold Z_local
    have h2ne : (2 : ℝ) ^ (-((U \ L).card : ℤ)) ≠ 0 :=
      (zpow_pos (by norm_num : (0 : ℝ) < 2) _).ne'
    rw [mul_div_mul_left _ _ h2ne, mul_div_mul_left _ _ h2ne]
    have hsdiff : Ei \ (Ei \ edgesOut G Ei D) = edgesOut G Ei D :=
      Finset.sdiff_sdiff_eq_self (Finset.filter_subset _ _)
    have hstep := G.partFnOn_ratio_ge_plus Ei (Ei \ edgesOut G Ei D) Finset.sdiff_subset (U \ L) τ_ext
    rwa [hsdiff] at hstep
  have hN_rat :
      N_local G U L B Ei (fun _ => true) (fun _ => true) / (Z_local G U L Ei (fun _ => true) ^ 2) ≤
      N_local G U L B Ei σ σ' / (Z_local G U L Ei σ * Z_local G U L Ei σ') := by
    rw [sq, hN_eq (fun _ => true) (fun _ => true), hN_eq σ σ', Finset.sum_div, Finset.sum_div]
    refine Finset.sum_le_sum fun D hD => ?_
    have hr1 := hrat_D D hD σ
    have hr2 := hrat_D D hD σ'
    have hr0 : 0 ≤ Z_local G U L (edgesOut G Ei D) (fun _ => true) / Z_local G U L Ei (fun _ => true) :=
      div_nonneg (Z_local_pos G U L _ _).le hZp.le
    have hr1_nn : 0 ≤ Z_local G U L (edgesOut G Ei D) σ / Z_local G U L Ei σ :=
      hr0.trans hr1
    have hmul_r := mul_le_mul hr1 hr2 hr0 hr1_nn
    have hrew_div : ∀ a b c d : ℝ,
        Ψ_cluster G Ei B D * a * b / (c * d) = Ψ_cluster G Ei B D * ((a / c) * (b / d)) :=
      fun a b c d => by ring
    rw [hrew_div, hrew_div]
    exact mul_le_mul_of_nonneg_left hmul_r (Ψ_cluster_nonneg G Ei B D)
  rw [collapsedConnectProb_eq]
  have hsum_p := M_local_add_N_local G U L B Ei (fun _ => true) (fun _ => true)
  rw [← sq] at hsum_p
  have hsum_σ := M_local_add_N_local G U L B Ei σ σ'
  have h1 : M_local G U L B Ei (fun _ => true) (fun _ => true) / (Z_local G U L Ei (fun _ => true) ^ 2) =
      1 - N_local G U L B Ei (fun _ => true) (fun _ => true) / (Z_local G U L Ei (fun _ => true) ^ 2) := by
    have hZ2ne : Z_local G U L Ei (fun _ => true) ^ 2 ≠ 0 := (sq_pos_of_pos hZp).ne'
    rw [← div_self hZ2ne, ← sub_div]
    congr 1; linarith
  have h2 : M_local G U L B Ei σ σ' / (Z_local G U L Ei σ * Z_local G U L Ei σ') =
      1 - N_local G U L B Ei σ σ' / (Z_local G U L Ei σ * Z_local G U L Ei σ') := by
    have hZne : Z_local G U L Ei σ * Z_local G U L Ei σ' ≠ 0 := (mul_pos hZσ hZσ').ne'
    rw [← div_self hZne, ← sub_div]
    congr 1; linarith
  have hM_rat : M_local G U L B Ei σ σ' / (Z_local G U L Ei σ * Z_local G U L Ei σ') ≤
      M_local G U L B Ei (fun _ => true) (fun _ => true) / (Z_local G U L Ei (fun _ => true) ^ 2) := by
    rw [h1, h2]; linarith
  rwa [div_le_iff₀ (mul_pos hZσ hZσ')] at hM_rat

/-! ### Step 1 Helpers: Walk prefix to `L_i` and interior spin averaging -/

lemma EdgeGraph.openAdj_symm (G : EdgeGraph V E) (S : Finset E)
    (n₁ n₂ : CurrentConfig E) {x y : V} (h : G.openAdj S n₁ n₂ x y) :
    G.openAdj S n₁ n₂ y x := by
  obtain ⟨e, he, hop, hends⟩ := h
  exact ⟨e, he, hop, hends.symm⟩

lemma EdgeGraph.connectedIn_symm (G : EdgeGraph V E) (S : Finset E)
    (n₁ n₂ : CurrentConfig E) {x y : V} (h : G.connectedIn S n₁ n₂ x y) :
    G.connectedIn S n₁ n₂ y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hadj ih => exact Relation.ReflTransGen.head (G.openAdj_symm S n₁ n₂ hadj) ih

lemma EdgeGraph.connectedIn_hits_L (G : EdgeGraph V E) {U L : Finset V}
    (hL_bdry : ∀ e : E,
      (G.u e ∈ U ∧ G.v e ∉ U → G.u e ∈ L) ∧
      (G.v e ∈ U ∧ G.u e ∉ U → G.v e ∈ L))
    (n₁ n₂ : CurrentConfig E) {x z : V}
    (hconn : G.connectedIn Finset.univ n₁ n₂ x z) (hx : x ∈ U \ L) (hz : z ∉ U \ L) :
    ∃ y ∈ L, G.connectedIn (G.interiorEdges U L) n₁ n₂ x y := by
  induction hconn using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd hx hz
  | @head a w hadj _ ih =>
    rcases Finset.mem_sdiff.mp hx with ⟨haU, haL⟩
    obtain ⟨e, _, hop, hends⟩ := hadj
    have hwU : w ∈ U := by
      by_contra hwU
      rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact haL ((hL_bdry e).1 ⟨haU, hwU⟩)
      · exact haL ((hL_bdry e).2 ⟨haU, hwU⟩)
    have heEi : e ∈ G.interiorEdges U L := by
      simp only [EdgeGraph.interiorEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨haU, hwU, Or.inl haL⟩
      · exact ⟨hwU, haU, Or.inr haL⟩
    have hadj_in : G.openAdj (G.interiorEdges U L) n₁ n₂ a w := ⟨e, heEi, hop, hends⟩
    by_cases hwL : w ∈ L
    · exact ⟨w, hwL, Relation.ReflTransGen.single hadj_in⟩
    · obtain ⟨y, hyL, hwy⟩ := ih (Finset.mem_sdiff.mpr ⟨hwU, hwL⟩)
      exact ⟨y, hyL, Relation.ReflTransGen.head hadj_in hwy⟩

/-- Spin averaging over an interior vertex subset `I₀ ⊆ V`: if `Φ` does not depend on coordinates
in `I₀`, then `∑ σ, Φ σ * Ψ σ = 2^{-|I₀|} ∑ σ, Φ σ * ∑ τ : I₀ → Bool, Ψ (ext I₀ τ σ)`. -/
lemma sum_mul_avg_on (I₀ : Finset V) (Φ Ψ : (V → Bool) → ℝ)
    (hΦ : ∀ σ₁ σ₂ : V → Bool, (∀ x ∉ I₀, σ₁ x = σ₂ x) → Φ σ₁ = Φ σ₂) :
    (∑ σ : V → Bool, Φ σ * Ψ σ) =
    (2 : ℝ) ^ (-(I₀.card : ℤ)) *
      ∑ σ : V → Bool, Φ σ *
        ∑ τ : I₀ → Bool, Ψ (fun x => if h : x ∈ I₀ then τ ⟨x, h⟩ else σ x) := by
  let swapAt : (I₀ → Bool) → (V → Bool) → (V → Bool) :=
    fun τ σ x => if h : x ∈ I₀ then (σ x == τ ⟨x, h⟩) else σ x
  have hswap_inv : ∀ τ : I₀ → Bool, Function.Involutive (swapAt τ) := by
    intro τ σ; funext x; dsimp [swapAt]
    by_cases hx : x ∈ I₀
    · simp only [hx, dite_true]
      cases σ x <;> cases τ ⟨x, hx⟩ <;> rfl
    · simp [hx]
  have hstep1 : ∀ τ : I₀ → Bool,
      (∑ σ : V → Bool, Φ σ * Ψ σ) = ∑ σ : V → Bool, Φ σ * Ψ (swapAt τ σ) := by
    intro τ
    conv_lhs => rw [← Equiv.sum_comp (hswap_inv τ).toPerm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change Φ (swapAt τ σ) * Ψ (swapAt τ σ) = _
    rw [hΦ (swapAt τ σ) σ (fun x hx => by simp [swapAt, hx])]
  have hstep2 : (2 : ℝ) ^ I₀.card * (∑ σ : V → Bool, Φ σ * Ψ σ) =
      ∑ σ : V → Bool, Φ σ * ∑ τ : I₀ → Bool, Ψ (swapAt τ σ) := by
    have hconst : (∑ τ : I₀ → Bool, ∑ σ : V → Bool, Φ σ * Ψ σ) =
        (2 : ℝ) ^ I₀.card * ∑ σ : V → Bool, Φ σ * Ψ σ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
        Fintype.card_bool, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      push_cast; rfl
    rw [← hconst]
    calc (∑ τ : I₀ → Bool, ∑ σ : V → Bool, Φ σ * Ψ σ)
        = ∑ τ : I₀ → Bool, ∑ σ : V → Bool, Φ σ * Ψ (swapAt τ σ) :=
          Finset.sum_congr rfl fun τ _ => hstep1 τ
      _ = ∑ σ : V → Bool, ∑ τ : I₀ → Bool, Φ σ * Ψ (swapAt τ σ) := Finset.sum_comm
      _ = ∑ σ : V → Bool, Φ σ * ∑ τ : I₀ → Bool, Ψ (swapAt τ σ) :=
          Finset.sum_congr rfl fun σ _ => (Finset.mul_sum _ _ _).symm
  have hstep3 : ∀ σ : V → Bool,
      (∑ τ : I₀ → Bool, Ψ (swapAt τ σ)) =
      ∑ τ : I₀ → Bool, Ψ (fun x => if h : x ∈ I₀ then τ ⟨x, h⟩ else σ x) := by
    intro σ
    let relabel : (I₀ → Bool) → (I₀ → Bool) := fun τ u => σ u.1 == τ u
    have hrel_inv : Function.Involutive relabel := by
      intro τ; funext u; dsimp [relabel]
      cases σ u.1 <;> cases τ u <;> rfl
    rw [← Equiv.sum_comp hrel_inv.toPerm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    change Ψ (swapAt (relabel τ) σ) = _
    congr 1; funext x; dsimp [swapAt, relabel]
    by_cases hx : x ∈ I₀
    · simp only [hx, dite_true]
      cases σ x <;> cases τ ⟨x, hx⟩ <;> rfl
    · simp [hx]
  simp_rw [hstep3] at hstep2
  calc (∑ σ : V → Bool, Φ σ * Ψ σ)
      = ((2 : ℝ) ^ (-(I₀.card : ℤ)) * (2 : ℝ) ^ I₀.card) * (∑ σ : V → Bool, Φ σ * Ψ σ) := by
        rw [zpow_neg_nat_mul_pow, one_mul]
    _ = (2 : ℝ) ^ (-(I₀.card : ℤ)) * ((2 : ℝ) ^ I₀.card * ∑ σ : V → Bool, Φ σ * Ψ σ) := by ring
    _ = _ := by rw [hstep2]

end MeetHelpers

set_option maxHeartbeats 800000 in
/-- **Lemma B.1 (`meet:several`, public v3).**
For disjoint regions `U₁, ..., Uₖ ⊆ V` with boundary layers `Lᵢ ⊆ Uᵢ` (containing all vertices of
`Uᵢ` with edges leaving `Uᵢ`) and interior targets `Bᵢ ⊆ Uᵢ \ Lᵢ`, and source vertices `v₀, vx`
outside `⋃ᵢ (Uᵢ \ Lᵢ)`, the two-current weight that the component `C` of `v₀` in `n₁ + n₂` meets
every `Bᵢ` is at most `∏ᵢ Pᵢ`:
  `W_J(C ∩ Bᵢ ≠ ∅ for all i) ≤ ∏ᵢ Pᵢ`. -/
theorem lemma_B_1_meet_several (G : EdgeGraph V E) {k : ℕ}
    (U L B : Fin k → Finset V)
    (hU_disj : ∀ i j : Fin k, i ≠ j → Disjoint (U i) (U j))
    (_hL_sub : ∀ i : Fin k, L i ⊆ U i)
    (hL_bdry : ∀ (i : Fin k) (e : E),
      (G.u e ∈ U i ∧ G.v e ∉ U i → G.u e ∈ L i) ∧
      (G.v e ∈ U i ∧ G.u e ∉ U i → G.v e ∈ L i))
    (hB_sub : ∀ i : Fin k, B i ⊆ U i \ L i)
    (v₀ vx : V)
    (hv₀ : ∀ i : Fin k, v₀ ∉ U i \ L i)
    (hvx : ∀ i : Fin k, vx ∉ U i \ L i) :
    let A : Finset V := if v₀ = vx then ∅ else {v₀, vx}
    G.twoCurrentEventWeight A
      (fun n₁ n₂ => ∀ i : Fin k, ∃ b ∈ B i, G.connectedIn Finset.univ n₁ n₂ v₀ b) /
    ((2 : ℝ) ^ (-(2 * Fintype.card V : ℤ)) * G.partFnOn Finset.univ Finset.univ (fun _ => true) ^ 2) ≤
    ∏ i : Fin k, G.collapsedConnectProb (U i) (L i) (B i) := by
  open scoped Classical in
  intro A
  let Ei : Fin k → Finset E := fun i => G.interiorEdges (U i) (L i)
  let I : Fin k → Finset V := fun i => U i \ L i
  -- Step 0: Every path from `v₀` to `b ∈ B i` hits `L i` using only edges in `Ei i`.
  have hev_imp : ∀ n₁ n₂ : CurrentConfig E,
      (∀ i : Fin k, ∃ b ∈ B i, G.connectedIn Finset.univ n₁ n₂ v₀ b) →
      (∀ i : Fin k, G.setsConnectedIn (Ei i) n₁ n₂ (B i) (L i)) := by
    intro n₁ n₂ hev i
    obtain ⟨b, hbB, hconn⟩ := hev i
    obtain ⟨y, hyL, hby⟩ := G.connectedIn_hits_L (hL_bdry i) n₁ n₂
      (G.connectedIn_symm Finset.univ n₁ n₂ hconn) (hB_sub i hbB) (hv₀ i)
    exact ⟨b, hbB, y, hyL, hby⟩
  have hden_pos : 0 < (2 : ℝ) ^ (-(2 * Fintype.card V : ℤ)) *
      G.partFnOn Finset.univ Finset.univ (fun _ => true) ^ 2 :=
    mul_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)
      (sq_pos_of_pos (G.partFnOn_pos Finset.univ Finset.univ (fun _ => true)))
  have hmon_ev : G.twoCurrentEventWeight A
      (fun n₁ n₂ => ∀ i : Fin k, ∃ b ∈ B i, G.connectedIn Finset.univ n₁ n₂ v₀ b) ≤
      G.twoCurrentEventWeight A
      (fun n₁ n₂ => ∀ i : Fin k, G.setsConnectedIn (Ei i) n₁ n₂ (B i) (L i)) := by
    unfold EdgeGraph.twoCurrentEventWeight
    refine Finset.sum_le_sum fun n₁ _ => Finset.sum_le_sum fun n₂ _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨h1.1, h1.2.1, hev_imp n₁ n₂ h1.2.2⟩ h2
    · exact mul_nonneg (G.currWeight_nonneg _ n₁) (G.currWeight_nonneg _ n₂)
    · exact le_rfl
  rw [div_le_iff₀ hden_pos]
  refine hmon_ev.trans ?_
  -- Disjointness properties of `Ei i` and `I i`.
  have hEi_disj : ∀ i j : Fin k, i ≠ j → Disjoint (Ei i) (Ei j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro e hi hj
    have hu1 : G.u e ∈ U i := (Finset.mem_filter.mp hi).2.1
    have hu2 : G.u e ∈ U j := (Finset.mem_filter.mp hj).2.1
    exact Finset.disjoint_left.mp (hU_disj i j hij) hu1 hu2
  have hI_disj_U : ∀ i j : Fin k, i ≠ j → Disjoint (I i) (U j) :=
    fun i j hij => (hU_disj i j hij).mono_left Finset.sdiff_subset
  have hedge_of_I : ∀ (i : Fin k) (e : E), (G.u e ∈ I i ∨ G.v e ∈ I i) → e ∈ Ei i := by
    intro i e h
    simp only [Ei, EdgeGraph.interiorEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases h with huI | hvI
    · rcases Finset.mem_sdiff.mp huI with ⟨huU, huL⟩
      have hvU : G.v e ∈ U i := by
        by_contra hvU; exact huL ((hL_bdry i e).1 ⟨huU, hvU⟩)
      exact ⟨huU, hvU, Or.inl huL⟩
    · rcases Finset.mem_sdiff.mp hvI with ⟨hvU, hvL⟩
      have huU : G.u e ∈ U i := by
        by_contra huU; exact hvL ((hL_bdry i e).2 ⟨hvU, huU⟩)
      exact ⟨huU, hvU, Or.inr hvL⟩
  have hA_disj_I : ∀ i : Fin k, Disjoint A (I i) := by
    intro i
    rw [Finset.disjoint_left]
    intro x hxA hxI
    dsimp [A] at hxA
    split_ifs at hxA with hvv
    · exact Finset.notMem_empty x hxA
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hxA
      rcases hxA with rfl | rfl
      · exact hv₀ i hxI
      · exact hvx i hxI
  -- Step 1a: Rewrite `twoCurrentEventWeight` using `hasSources_fourier` and swap sums.
  let edgeFac : E → EdgeState → (V → Bool) → ℝ :=
    fun e s σ => s.weight (G.K e) * (if s.isOdd then G.edgeSpin e σ else 1)
  let E_ext : Finset E := Finset.univ \ Finset.univ.biUnion Ei
  let blockRaw : Fin k → (V → Bool) → (V → Bool) → ℝ := fun i σ σ' =>
    ∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
      if (∀ e ∉ Ei i, n₁ e = .closed) ∧ (∀ e ∉ Ei i, n₂ e = .closed) ∧
         G.setsConnectedIn (Ei i) n₁ n₂ (B i) (L i)
      then (∏ e ∈ Ei i, edgeFac e (n₁ e) σ) * (∏ e ∈ Ei i, edgeFac e (n₂ e) σ')
      else 0
  have hfourier_step :
      G.twoCurrentEventWeight A
        (fun n₁ n₂ => ∀ i : Fin k, G.setsConnectedIn (Ei i) n₁ n₂ (B i) (L i)) =
      (2 : ℝ) ^ (-(2 * Fintype.card V : ℤ)) *
        ∑ σ : V → Bool, ∑ σ' : V → Bool,
          (∏ x ∈ A, spin (σ x)) *
          Real.exp (G.hamOn E_ext σ) * Real.exp (G.hamOn E_ext σ') *
          ∏ i : Fin k, blockRaw i σ σ' := by
    have hstep0 :
        G.twoCurrentEventWeight A
          (fun n₁ n₂ => ∀ i : Fin k, G.setsConnectedIn (Ei i) n₁ n₂ (B i) (L i)) =
        ∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
          (if G.hasSources Finset.univ n₁ A then (1 : ℝ) else 0) *
          (if G.hasSources Finset.univ n₂ ∅ then (1 : ℝ) else 0) *
          (if ∀ i : Fin k, G.setsConnectedIn (Ei i) n₁ n₂ (B i) (L i)
           then G.currWeight Finset.univ n₁ * G.currWeight Finset.univ n₂ else 0) := by
      unfold EdgeGraph.twoCurrentEventWeight
      refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
      by_cases h1 : G.hasSources Finset.univ n₁ A
      · by_cases h2 : G.hasSources Finset.univ n₂ ∅
        · by_cases h3 : ∀ i : Fin k, G.setsConnectedIn (Ei i) n₁ n₂ (B i) (L i)
          · rw [ite_eq_left ⟨h1, h2, h3⟩, ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, one_mul, one_mul]
          · rw [ite_eq_right (fun h => h3 h.2.2), ite_eq_left h1, ite_eq_left h2, ite_eq_right h3, mul_zero]
        · rw [ite_eq_right (fun h => h2 h.2.1), ite_eq_right h2, mul_zero, zero_mul]
      · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1, zero_mul, zero_mul]
    rw [hstep0]
    have hpull_2 : ∀ n₁ n₂ : CurrentConfig E,
        (if G.hasSources Finset.univ n₁ A then (1 : ℝ) else 0) *
        (if G.hasSources Finset.univ n₂ ∅ then (1 : ℝ) else 0) *
        (if ∀ i : Fin k, G.setsConnectedIn (Ei i) n₁ n₂ (B i) (L i)
         then G.currWeight Finset.univ n₁ * G.currWeight Finset.univ n₂ else 0) =
        (2 : ℝ) ^ (-(2 * Fintype.card V : ℤ)) *
          ∑ σ : V → Bool, ∑ σ' : V → Bool,
            (∏ x ∈ A, spin (σ x)) *
              (if ∀ i : Fin k, G.setsConnectedIn (Ei i) n₁ n₂ (B i) (L i)
               then (∏ e : E, edgeFac e (n₁ e) σ) * (∏ e : E, edgeFac e (n₂ e) σ') else 0) := by
      intro n₁ n₂
      rw [G.hasSources_fourier n₁ A, G.hasSources_fourier n₂ ∅]
      simp_rw [Finset.prod_empty, one_mul]
      have hz : (2 : ℝ) ^ (-(Fintype.card V : ℤ)) * (2 : ℝ) ^ (-(Fintype.card V : ℤ)) =
          (2 : ℝ) ^ (-(2 * Fintype.card V : ℤ)) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; ring
      have hprod_ef : ∀ (n : CurrentConfig E) (τ_s : V → Bool),
          G.currWeight Finset.univ n * (∏ e : E, if (n e).isOdd then G.edgeSpin e τ_s else 1) =
          ∏ e : E, edgeFac e (n e) τ_s := by
        intro n τ_s
        unfold EdgeGraph.currWeight
        rw [← Finset.prod_mul_distrib]
      calc _ = ((2 : ℝ) ^ (-(Fintype.card V : ℤ)) * (2 : ℝ) ^ (-(Fintype.card V : ℤ))) *
              ((∑ σ : V → Bool, (∏ x ∈ A, spin (σ x)) * ∏ e : E, (if (n₁ e).isOdd then G.edgeSpin e σ else 1)) *
               (∑ σ' : V → Bool, ∏ e : E, (if (n₂ e).isOdd then G.edgeSpin e σ' else 1)) *
               (if ∀ i : Fin k, G.setsConnectedIn (Ei i) n₁ n₂ (B i) (L i)
                then G.currWeight Finset.univ n₁ * G.currWeight Finset.univ n₂ else 0)) := by ring
        _ = _ := by
          rw [hz]
          congr 1
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ' _ => ?_
          by_cases h3 : ∀ i : Fin k, G.setsConnectedIn (Ei i) n₁ n₂ (B i) (L i)
          · rw [ite_eq_left h3, ite_eq_left h3, ← hprod_ef, ← hprod_ef]
            ring
          · rw [ite_eq_right h3, ite_eq_right h3, mul_zero, mul_zero]
    simp_rw [hpull_2]
    have hpull_c1 : ∀ n₁ : CurrentConfig E,
        (∑ n₂ : CurrentConfig E, (2 : ℝ) ^ (-(2 * Fintype.card V : ℤ)) *
          ∑ σ : V → Bool, ∑ σ' : V → Bool,
            (∏ x ∈ A, spin (σ x)) *
              (if ∀ i : Fin k, G.setsConnectedIn (Ei i) n₁ n₂ (B i) (L i)
               then (∏ e : E, edgeFac e (n₁ e) σ) * (∏ e : E, edgeFac e (n₂ e) σ') else 0)) =
        (2 : ℝ) ^ (-(2 * Fintype.card V : ℤ)) *
          ∑ n₂ : CurrentConfig E, ∑ σ : V → Bool, ∑ σ' : V → Bool,
            (∏ x ∈ A, spin (σ x)) *
              (if ∀ i : Fin k, G.setsConnectedIn (Ei i) n₁ n₂ (B i) (L i)
               then (∏ e : E, edgeFac e (n₁ e) σ) * (∏ e : E, edgeFac e (n₂ e) σ') else 0) :=
      fun _ => (Finset.mul_sum _ _ _).symm
    simp_rw [hpull_c1]
    rw [← Finset.mul_sum]
    congr 1
    -- Swap `(n₁, n₂)` inside `(σ, σ')`.
    rw [sum_comm_22]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun σ' _ => ?_
    simp_rw [← Finset.mul_sum]
    rw [mul_assoc, mul_assoc]
    congr 1
    -- Factor `∑ n₁, ∑ n₂` across `E_ext` and `Ei i` (`i ∈ J_idx`) by induction on `J_idx : Finset (Fin k)`.
    have hblock_ind : ∀ J_idx : Finset (Fin k),
        (∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
          if ∀ i ∈ J_idx, G.setsConnectedIn (Ei i) n₁ n₂ (B i) (L i)
          then (∏ e ∈ Finset.univ \ J_idx.biUnion Ei, edgeFac e (n₁ e) σ) *
               (∏ e ∈ Finset.univ \ J_idx.biUnion Ei, edgeFac e (n₂ e) σ') *
               ∏ i ∈ J_idx, ((∏ e ∈ Ei i, edgeFac e (n₁ e) σ) * (∏ e ∈ Ei i, edgeFac e (n₂ e) σ'))
          else 0) =
        Real.exp (G.hamOn (Finset.univ \ J_idx.biUnion Ei) σ) *
        Real.exp (G.hamOn (Finset.univ \ J_idx.biUnion Ei) σ') *
        ∏ i ∈ J_idx, blockRaw i σ σ' := by
      intro J_idx
      induction J_idx using Finset.induction_on with
      | empty =>
        simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ite_true,
          Finset.biUnion_empty, Finset.sdiff_empty, Finset.prod_empty, mul_one]
        have hexp_1 : ∀ τ_s : V → Bool,
            (∑ n : CurrentConfig E, ∏ e : E, edgeFac e (n e) τ_s) =
            Real.exp (G.hamOn Finset.univ τ_s) := by
          intro τ_s
          rw [← Fintype.prod_sum (fun e s => edgeFac e s τ_s), EdgeGraph.hamOn, Real.exp_sum]
          refine Finset.prod_congr rfl fun e _ => ?_
          dsimp [edgeFac]
          have hbeq : G.edgeSpin e τ_s = spin (τ_s (G.u e) == τ_s (G.v e)) := by
            simp [EdgeGraph.edgeSpin, spin_beq]
          rw [hbeq, EdgeState.sum_spin_eq_exp]
        rw [← hexp_1 σ, ← hexp_1 σ', Finset.sum_mul]
        exact Finset.sum_congr rfl fun n₁ _ => (Finset.mul_sum _ _ _).symm
      | insert i₀ T hi₀ ih =>
        have hdisj_i₀ : Disjoint (Ei i₀) (Finset.univ \ Ei i₀) := Finset.disjoint_sdiff
        have huniv_i₀ : (Finset.univ : Finset E) = Ei i₀ ∪ (Finset.univ \ Ei i₀) :=
          (Finset.union_sdiff_of_subset (Finset.subset_univ _)).symm
        have hsdiff_ins : Finset.univ \ (insert i₀ T).biUnion Ei =
            (Finset.univ \ T.biUnion Ei) \ Ei i₀ := by
          ext e; simp [and_comm]
        have hEi_sub_rem : Ei i₀ ⊆ Finset.univ \ T.biUnion Ei := by
          intro e he
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, not_exists]
          rintro j ⟨hjT, hej⟩
          have hij : i₀ ≠ j := fun h => hi₀ (h ▸ hjT)
          exact Finset.disjoint_left.mp (hEi_disj i₀ j hij) he hej
        have hrem_split : Finset.univ \ T.biUnion Ei =
            Ei i₀ ∪ (Finset.univ \ (insert i₀ T).biUnion Ei) := by
          rw [hsdiff_ins]
          exact (Finset.union_sdiff_of_subset hEi_sub_rem).symm
        have hrem_disj : Disjoint (Ei i₀) (Finset.univ \ (insert i₀ T).biUnion Ei) := by
          rw [hsdiff_ins]; exact Finset.disjoint_sdiff
        have hexp_split : ∀ τ_s : V → Bool,
            Real.exp (G.hamOn (Finset.univ \ T.biUnion Ei) τ_s) =
            Real.exp (G.hamOn (Ei i₀) τ_s) *
              Real.exp (G.hamOn (Finset.univ \ (insert i₀ T).biUnion Ei) τ_s) := by
          intro τ_s
          unfold EdgeGraph.hamOn
          rw [hrem_split, Finset.sum_union hrem_disj, Real.exp_add]
        let restSum : ℝ :=
          ∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
            if (∀ e ∉ Finset.univ \ Ei i₀, n₁ e = .closed) ∧
               (∀ e ∉ Finset.univ \ Ei i₀, n₂ e = .closed) ∧
               (∀ j ∈ T, G.setsConnectedIn (Ei j) n₁ n₂ (B j) (L j))
            then (∏ e ∈ Finset.univ \ (insert i₀ T).biUnion Ei, edgeFac e (n₁ e) σ) *
                 (∏ e ∈ Finset.univ \ (insert i₀ T).biUnion Ei, edgeFac e (n₂ e) σ') *
                 ∏ j ∈ T, ((∏ e ∈ Ei j, edgeFac e (n₁ e) σ) * (∏ e ∈ Ei j, edgeFac e (n₂ e) σ'))
            else 0
        have hfactor_gen : ∀ (P_i₀ : CurrentConfig E → CurrentConfig E → Prop),
            (∀ n₁ n₂ m₁ m₂ : CurrentConfig E,
              (∀ e ∈ Ei i₀, n₁ e = m₁ e) → (∀ e ∈ Ei i₀, n₂ e = m₂ e) →
              (P_i₀ n₁ n₂ ↔ P_i₀ m₁ m₂)) →
            (∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
              if P_i₀ n₁ n₂ ∧ (∀ j ∈ T, G.setsConnectedIn (Ei j) n₁ n₂ (B j) (L j))
              then (∏ e ∈ Finset.univ \ (insert i₀ T).biUnion Ei, edgeFac e (n₁ e) σ) *
                   (∏ e ∈ Finset.univ \ (insert i₀ T).biUnion Ei, edgeFac e (n₂ e) σ') *
                   (((∏ e ∈ Ei i₀, edgeFac e (n₁ e) σ) * (∏ e ∈ Ei i₀, edgeFac e (n₂ e) σ')) *
                    ∏ j ∈ T, ((∏ e ∈ Ei j, edgeFac e (n₁ e) σ) * (∏ e ∈ Ei j, edgeFac e (n₂ e) σ')))
              else 0) =
            (∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
               if (∀ e ∉ Ei i₀, n₁ e = .closed) ∧ (∀ e ∉ Ei i₀, n₂ e = .closed) ∧ P_i₀ n₁ n₂
               then (∏ e ∈ Ei i₀, edgeFac e (n₁ e) σ) * (∏ e ∈ Ei i₀, edgeFac e (n₂ e) σ')
               else 0) * restSum := by
          intro P_i₀ hP
          have hadd_univ : ∀ (F : CurrentConfig E → ℝ),
              (∑ n : CurrentConfig E, F n) =
              ∑ n_in : CurrentConfig E, ∑ n_out : CurrentConfig E,
                if (∀ e ∉ Ei i₀, n_in e = .closed) ∧ (∀ e ∉ Finset.univ \ Ei i₀, n_out e = .closed)
                then F (mergeOn (Ei i₀) n_in n_out) else 0 := by
            intro F
            have htriv : (∑ n : CurrentConfig E, F n) =
                ∑ n : CurrentConfig E, if ∀ e ∉ Ei i₀ ∪ (Finset.univ \ Ei i₀), n e = .closed then F n else 0 := by
              rw [← huniv_i₀]
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [ite_eq_left (fun e he => absurd (Finset.mem_univ e) he)]
            rw [htriv, sum_supported_union_disjoint EdgeState.closed hdisj_i₀]
          rw [hadd_univ]
          have hinner2 : ∀ n₁_in n₁_out : CurrentConfig E,
              (if (∀ e ∉ Ei i₀, n₁_in e = .closed) ∧ (∀ e ∉ Finset.univ \ Ei i₀, n₁_out e = .closed) then
                ∑ n₂ : CurrentConfig E,
                  if P_i₀ (mergeOn (Ei i₀) n₁_in n₁_out) n₂ ∧
                     (∀ j ∈ T, G.setsConnectedIn (Ei j) (mergeOn (Ei i₀) n₁_in n₁_out) n₂ (B j) (L j))
                  then (∏ e ∈ Finset.univ \ (insert i₀ T).biUnion Ei, edgeFac e (mergeOn (Ei i₀) n₁_in n₁_out e) σ) *
                       (∏ e ∈ Finset.univ \ (insert i₀ T).biUnion Ei, edgeFac e (n₂ e) σ') *
                       (((∏ e ∈ Ei i₀, edgeFac e (mergeOn (Ei i₀) n₁_in n₁_out e) σ) * (∏ e ∈ Ei i₀, edgeFac e (n₂ e) σ')) *
                        ∏ j ∈ T, ((∏ e ∈ Ei j, edgeFac e (mergeOn (Ei i₀) n₁_in n₁_out e) σ) * (∏ e ∈ Ei j, edgeFac e (n₂ e) σ')))
                  else 0
              else 0) =
              ∑ n₂_in : CurrentConfig E, ∑ n₂_out : CurrentConfig E,
                if ((∀ e ∉ Ei i₀, n₁_in e = .closed) ∧ (∀ e ∉ Ei i₀, n₂_in e = .closed) ∧ P_i₀ n₁_in n₂_in) ∧
                   ((∀ e ∉ Finset.univ \ Ei i₀, n₁_out e = .closed) ∧
                    (∀ e ∉ Finset.univ \ Ei i₀, n₂_out e = .closed) ∧
                    (∀ j ∈ T, G.setsConnectedIn (Ei j) n₁_out n₂_out (B j) (L j)))
                then ((∏ e ∈ Ei i₀, edgeFac e (n₁_in e) σ) * (∏ e ∈ Ei i₀, edgeFac e (n₂_in e) σ')) *
                     ((∏ e ∈ Finset.univ \ (insert i₀ T).biUnion Ei, edgeFac e (n₁_out e) σ) *
                      (∏ e ∈ Finset.univ \ (insert i₀ T).biUnion Ei, edgeFac e (n₂_out e) σ') *
                      ∏ j ∈ T, ((∏ e ∈ Ei j, edgeFac e (n₁_out e) σ) * (∏ e ∈ Ei j, edgeFac e (n₂_out e) σ')))
                else 0 := by
            intro n₁_in n₁_out
            by_cases h1 : (∀ e ∉ Ei i₀, n₁_in e = .closed) ∧ (∀ e ∉ Finset.univ \ Ei i₀, n₁_out e = .closed)
            · rw [ite_eq_left h1]
              rw [hadd_univ]
              refine Finset.sum_congr rfl fun n₂_in _ => Finset.sum_congr rfl fun n₂_out _ => ?_
              by_cases h2 : (∀ e ∉ Ei i₀, n₂_in e = .closed) ∧ (∀ e ∉ Finset.univ \ Ei i₀, n₂_out e = .closed)
              · rw [ite_eq_left h2]
                have hP_eq : P_i₀ (mergeOn (Ei i₀) n₁_in n₁_out) (mergeOn (Ei i₀) n₂_in n₂_out) ↔
                    P_i₀ n₁_in n₂_in :=
                  hP _ _ _ _ (fun e he => by simp [mergeOn, he]) (fun e he => by simp [mergeOn, he])
                have hT_conn : (∀ j ∈ T, G.setsConnectedIn (Ei j) (mergeOn (Ei i₀) n₁_in n₁_out)
                    (mergeOn (Ei i₀) n₂_in n₂_out) (B j) (L j)) ↔
                    (∀ j ∈ T, G.setsConnectedIn (Ei j) n₁_out n₂_out (B j) (L j)) := by
                  refine forall₂_congr fun j hjT => ?_
                  have hij : i₀ ≠ j := fun h => hi₀ (h ▸ hjT)
                  have hd := hEi_disj i₀ j hij
                  unfold EdgeGraph.setsConnectedIn
                  refine exists_congr fun a => and_congr_right fun _ => exists_congr fun b => and_congr_right fun _ => ?_
                  exact connectedIn_congr G (Ei j)
                    (fun e he => by simp [mergeOn, Finset.disjoint_right.mp hd he])
                    (fun e he => by simp [mergeOn, Finset.disjoint_right.mp hd he]) a b
                have hp_rem : ∀ (n_in n_out : CurrentConfig E) (τ_s : V → Bool),
                    (∏ e ∈ Finset.univ \ (insert i₀ T).biUnion Ei, edgeFac e (mergeOn (Ei i₀) n_in n_out e) τ_s) =
                    ∏ e ∈ Finset.univ \ (insert i₀ T).biUnion Ei, edgeFac e (n_out e) τ_s :=
                  fun _ _ _ => Finset.prod_congr rfl fun e he => by
                    simp [mergeOn, Finset.disjoint_right.mp hrem_disj he]
                have hp_in : ∀ (n_in n_out : CurrentConfig E) (τ_s : V → Bool),
                    (∏ e ∈ Ei i₀, edgeFac e (mergeOn (Ei i₀) n_in n_out e) τ_s) =
                    ∏ e ∈ Ei i₀, edgeFac e (n_in e) τ_s :=
                  fun _ _ _ => Finset.prod_congr rfl fun e he => by simp [mergeOn, he]
                have hp_T : (∏ j ∈ T, ((∏ e ∈ Ei j, edgeFac e (mergeOn (Ei i₀) n₁_in n₁_out e) σ) *
                    (∏ e ∈ Ei j, edgeFac e (mergeOn (Ei i₀) n₂_in n₂_out e) σ'))) =
                    ∏ j ∈ T, ((∏ e ∈ Ei j, edgeFac e (n₁_out e) σ) * (∏ e ∈ Ei j, edgeFac e (n₂_out e) σ')) := by
                  refine Finset.prod_congr rfl fun j hjT => ?_
                  have hij : i₀ ≠ j := fun h => hi₀ (h ▸ hjT)
                  have hd := hEi_disj i₀ j hij
                  congr 1 <;> refine Finset.prod_congr rfl fun e he => by
                    simp [mergeOn, Finset.disjoint_right.mp hd he]
                rw [hp_rem, hp_rem, hp_in, hp_in, hp_T]
                by_cases hA : P_i₀ n₁_in n₂_in ∧ (∀ j ∈ T, G.setsConnectedIn (Ei j) n₁_out n₂_out (B j) (L j))
                · rw [ite_eq_left ⟨hP_eq.mpr hA.1, hT_conn.mpr hA.2⟩,
                    ite_eq_left ⟨⟨h1.1, h2.1, hA.1⟩, ⟨h1.2, h2.2, hA.2⟩⟩]
                  ring
                · rw [ite_eq_right (fun h => hA ⟨hP_eq.mp h.1, hT_conn.mp h.2⟩),
                    ite_eq_right (fun h => hA ⟨h.1.2.2, h.2.2.2⟩)]
              · rw [ite_eq_right h2]
                refine (ite_eq_right ?_).symm
                rintro ⟨⟨_, h2in, _⟩, ⟨_, h2out, _⟩⟩
                exact h2 ⟨h2in, h2out⟩
            · rw [ite_eq_right h1]
              symm
              refine Finset.sum_eq_zero fun n₂_in _ => Finset.sum_eq_zero fun n₂_out _ => ite_eq_right ?_
              rintro ⟨⟨h1in, _⟩, ⟨h1out, _⟩⟩
              exact h1 ⟨h1in, h1out⟩
          simp_rw [hinner2]
          dsimp [restSum]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n₁_in _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n₂_in _ => Finset.sum_congr rfl fun n₁_out _ =>
            Finset.sum_congr rfl fun n₂_out _ => ?_
          by_cases h1 : (∀ e ∉ Ei i₀, n₁_in e = .closed) ∧ (∀ e ∉ Ei i₀, n₂_in e = .closed) ∧ P_i₀ n₁_in n₂_in
          · by_cases h2 : (∀ e ∉ Finset.univ \ Ei i₀, n₁_out e = .closed) ∧
                (∀ e ∉ Finset.univ \ Ei i₀, n₂_out e = .closed) ∧
                (∀ j ∈ T, G.setsConnectedIn (Ei j) n₁_out n₂_out (B j) (L j))
            · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_left h2]
            · rw [ite_eq_right (fun h => h2 h.2), ite_eq_left h1, ite_eq_right h2, mul_zero]
          · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1, zero_mul]
        -- Compute `restSum` by applying `hfactor_gen` with `P_i₀ := fun _ _ => True` and comparing with `ih`.
        have hexp_i₀ : ∀ τ_s : V → Bool,
            (∑ n : CurrentConfig E, if ∀ e ∉ Ei i₀, n e = .closed then
              ∏ e ∈ Ei i₀, edgeFac e (n e) τ_s else 0) =
            Real.exp (G.hamOn (Ei i₀) τ_s) := by
          intro τ_s
          rw [G.exp_hamOn_eq_sum_curr (Ei i₀) τ_s]
          refine Finset.sum_congr rfl fun n _ => ?_
          split_ifs
          · dsimp [edgeFac, EdgeGraph.currWeight]
            rw [Finset.prod_mul_distrib, G.prod_ite_isOdd_edgeSpin]
          · rfl
        have htrue_rhs :
            Real.exp (G.hamOn (Finset.univ \ T.biUnion Ei) σ) *
            Real.exp (G.hamOn (Finset.univ \ T.biUnion Ei) σ') *
            (∏ j ∈ T, blockRaw j σ σ') =
            (Real.exp (G.hamOn (Ei i₀) σ) * Real.exp (G.hamOn (Ei i₀) σ')) * restSum := by
          rw [← ih]
          refine Eq.trans ?_ ((hfactor_gen (fun _ _ => True) (fun _ _ _ _ _ _ => Iff.rfl)).trans ?_)
          · refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
            by_cases hT : ∀ j ∈ T, G.setsConnectedIn (Ei j) n₁ n₂ (B j) (L j)
            · rw [ite_eq_left hT, ite_eq_left ⟨trivial, hT⟩]
              conv_lhs =>
                rw [hrem_split, Finset.prod_union hrem_disj, Finset.prod_union hrem_disj]
              ring
            · rw [ite_eq_right hT, ite_eq_right (fun h => hT h.2)]
          · refine congrArg (· * restSum) ?_
            rw [← hexp_i₀ σ, ← hexp_i₀ σ', Finset.sum_mul]
            refine Finset.sum_congr rfl fun n₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n₂ _ => ?_
            by_cases h1 : ∀ e ∉ Ei i₀, n₁ e = .closed
            · by_cases h2 : ∀ e ∉ Ei i₀, n₂ e = .closed
              · rw [ite_eq_left ⟨h1, h2, trivial⟩, ite_eq_left h1, ite_eq_left h2]
              · rw [ite_eq_right (fun h => h2 h.2.1), ite_eq_right h2, mul_zero]
            · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1, zero_mul]
        rw [hexp_split σ, hexp_split σ'] at htrue_rhs
        have hrest_eq : restSum =
            Real.exp (G.hamOn (Finset.univ \ (insert i₀ T).biUnion Ei) σ) *
            Real.exp (G.hamOn (Finset.univ \ (insert i₀ T).biUnion Ei) σ') *
            ∏ j ∈ T, blockRaw j σ σ' := by
          have hpos_i₀ : (Real.exp (G.hamOn (Ei i₀) σ) * Real.exp (G.hamOn (Ei i₀) σ')) ≠ 0 :=
            (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
          apply mul_left_cancel₀ hpos_i₀
          linarith
        -- Now apply `hfactor_gen` with `P_i₀ := G.setsConnectedIn (Ei i₀) · · (B i₀) (L i₀)`.
        have hins_goal := hfactor_gen
          (fun n₁ n₂ => G.setsConnectedIn (Ei i₀) n₁ n₂ (B i₀) (L i₀))
          (fun n₁ n₂ m₁ m₂ h1 h2 => by
            unfold EdgeGraph.setsConnectedIn
            exact exists_congr fun a => and_congr_right fun _ =>
              exists_congr fun b => and_congr_right fun _ => connectedIn_congr G (Ei i₀) h1 h2 a b)
        have hlhs_ins :
            (∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
              if ∀ i ∈ insert i₀ T, G.setsConnectedIn (Ei i) n₁ n₂ (B i) (L i)
              then (∏ e ∈ Finset.univ \ (insert i₀ T).biUnion Ei, edgeFac e (n₁ e) σ) *
                   (∏ e ∈ Finset.univ \ (insert i₀ T).biUnion Ei, edgeFac e (n₂ e) σ') *
                   ∏ i ∈ insert i₀ T, ((∏ e ∈ Ei i, edgeFac e (n₁ e) σ) * (∏ e ∈ Ei i, edgeFac e (n₂ e) σ'))
              else 0) =
            (∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
              if G.setsConnectedIn (Ei i₀) n₁ n₂ (B i₀) (L i₀) ∧
                 (∀ j ∈ T, G.setsConnectedIn (Ei j) n₁ n₂ (B j) (L j))
              then (∏ e ∈ Finset.univ \ (insert i₀ T).biUnion Ei, edgeFac e (n₁ e) σ) *
                   (∏ e ∈ Finset.univ \ (insert i₀ T).biUnion Ei, edgeFac e (n₂ e) σ') *
                   (((∏ e ∈ Ei i₀, edgeFac e (n₁ e) σ) * (∏ e ∈ Ei i₀, edgeFac e (n₂ e) σ')) *
                    ∏ j ∈ T, ((∏ e ∈ Ei j, edgeFac e (n₁ e) σ) * (∏ e ∈ Ei j, edgeFac e (n₂ e) σ')))
              else 0) := by
          refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
          simp only [Finset.forall_mem_insert, Finset.prod_insert hi₀]
        rw [hlhs_ins, hins_goal, hrest_eq, Finset.prod_insert hi₀]
        dsimp [blockRaw]
        ring
    -- Specialize `hblock_ind` to `J_idx = Finset.univ`.
    rw [← mul_assoc, ← hblock_ind Finset.univ]
    refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
    by_cases hall : ∀ i : Fin k, G.setsConnectedIn (Ei i) n₁ n₂ (B i) (L i)
    · rw [ite_eq_left hall, ite_eq_left (fun i _ => hall i)]
      have hprod_split : ∀ (n : CurrentConfig E) (τ_s : V → Bool),
          (∏ e : E, edgeFac e (n e) τ_s) =
          (∏ e ∈ Finset.univ \ Finset.univ.biUnion Ei, edgeFac e (n e) τ_s) *
            ∏ i : Fin k, ∏ e ∈ Ei i, edgeFac e (n e) τ_s := by
        intro n τ_s
        rw [← Finset.prod_biUnion (fun i _ j _ hij => hEi_disj i j hij),
          Finset.prod_sdiff (Finset.subset_univ _)]
      have hmul_prod :
          (∏ i : Fin k, ((∏ e ∈ Ei i, edgeFac e (n₁ e) σ) * (∏ e ∈ Ei i, edgeFac e (n₂ e) σ'))) =
          (∏ i : Fin k, ∏ e ∈ Ei i, edgeFac e (n₁ e) σ) *
          (∏ i : Fin k, ∏ e ∈ Ei i, edgeFac e (n₂ e) σ') := Finset.prod_mul_distrib
      rw [hprod_split n₁ σ, hprod_split n₂ σ', hmul_prod]
      ring
    · rw [ite_eq_right hall, ite_eq_right (fun h => hall fun i => h i (Finset.mem_univ i))]
  -- Step 1b: Average `blockRaw i σ σ'` over interior spins `I i` (`i : Fin k`) to obtain `M_local`.
  have hblockRaw_avg : ∀ (i : Fin k) (σ σ' : V → Bool),
      (2 : ℝ) ^ (-((I i).card : ℤ)) *
        ((2 : ℝ) ^ (-((I i).card : ℤ)) *
          ∑ τ : ↥(I i) → Bool, ∑ τ' : ↥(I i) → Bool,
            blockRaw i (fun x => if h : x ∈ I i then τ ⟨x, h⟩ else σ x)
                       (fun x => if h : x ∈ I i then τ' ⟨x, h⟩ else σ' x)) =
      M_local G (U i) (L i) (B i) (Ei i) σ σ' := by
    intro i σ σ'
    dsimp only [blockRaw, M_local]
    have hswap_t :
        (∑ τ : ↥(I i) → Bool, ∑ τ' : ↥(I i) → Bool,
          ∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
            if (∀ e ∉ Ei i, n₁ e = .closed) ∧ (∀ e ∉ Ei i, n₂ e = .closed) ∧
               G.setsConnectedIn (Ei i) n₁ n₂ (B i) (L i)
            then (∏ e ∈ Ei i, edgeFac e (n₁ e) (fun x => if h : x ∈ I i then τ ⟨x, h⟩ else σ x)) *
                 (∏ e ∈ Ei i, edgeFac e (n₂ e) (fun x => if h : x ∈ I i then τ' ⟨x, h⟩ else σ' x))
            else 0) =
        ∑ n₁ : CurrentConfig E, ∑ n₂ : CurrentConfig E,
          if (∀ e ∉ Ei i, n₁ e = .closed) ∧ (∀ e ∉ Ei i, n₂ e = .closed) ∧
             G.setsConnectedIn (Ei i) n₁ n₂ (B i) (L i)
          then (∑ τ : ↥(I i) → Bool,
                  ∏ e ∈ Ei i, edgeFac e (n₁ e) (fun x => if h : x ∈ I i then τ ⟨x, h⟩ else σ x)) *
               (∑ τ' : ↥(I i) → Bool,
                  ∏ e ∈ Ei i, edgeFac e (n₂ e) (fun x => if h : x ∈ I i then τ' ⟨x, h⟩ else σ' x))
          else 0 := by
      rw [sum_comm_22]
      refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
      split_ifs
      · rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun τ _ => (Finset.mul_sum _ _ _).symm
      · exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => rfl
    rw [hswap_t, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    have hone_side : ∀ (n : CurrentConfig E) (τ_ext : V → Bool),
        (2 : ℝ) ^ (-((I i).card : ℤ)) *
          (∑ τ : ↥(I i) → Bool,
            ∏ e ∈ Ei i, edgeFac e (n e) (fun x => if h : x ∈ I i then τ ⟨x, h⟩ else τ_ext x)) =
        if ∀ x ∈ I i, ¬ Odd (G.degOdd (Ei i) n x)
        then G.currWeight (Ei i) n * extSign G (I i) (Ei i) n τ_ext
        else 0 := by
      intro n τ_ext
      have hef : ∀ τ : ↥(I i) → Bool,
          (∏ e ∈ Ei i, edgeFac e (n e) (fun x => if h : x ∈ I i then τ ⟨x, h⟩ else τ_ext x)) =
          G.currWeight (Ei i) n *
            ∏ x : V, spin (if h : x ∈ I i then τ ⟨x, h⟩ else τ_ext x) ^ G.degOdd (Ei i) n x := by
        intro τ
        dsimp [edgeFac, EdgeGraph.currWeight]
        rw [Finset.prod_mul_distrib, G.prod_ite_isOdd_edgeSpin]
      simp_rw [hef, ← Finset.mul_sum, sum_spin_pow_on_subset]
      split_ifs with hp
      · change (2 : ℝ) ^ (-((I i).card : ℤ)) * (G.currWeight (Ei i) n * ((2 : ℝ) ^ (I i).card * extSign G (I i) (Ei i) n τ_ext)) = _
        calc (2 : ℝ) ^ (-((I i).card : ℤ)) * (G.currWeight (Ei i) n * ((2 : ℝ) ^ (I i).card * extSign G (I i) (Ei i) n τ_ext))
            = ((2 : ℝ) ^ (-((I i).card : ℤ)) * (2 : ℝ) ^ (I i).card) * (G.currWeight (Ei i) n * extSign G (I i) (Ei i) n τ_ext) := by ring
          _ = G.currWeight (Ei i) n * extSign G (I i) (Ei i) n τ_ext := by rw [zpow_neg_nat_mul_pow, one_mul]
      · simp
    change _ = if validCurr G (Ei i) (I i) n₁ ∧ validCurr G (Ei i) (I i) n₂ ∧
        G.setsConnectedIn (Ei i) n₁ n₂ (B i) (L i)
      then (G.currWeight (Ei i) n₁ * extSign G (I i) (Ei i) n₁ σ) *
           (G.currWeight (Ei i) n₂ * extSign G (I i) (Ei i) n₂ σ')
      else 0
    unfold validCurr
    by_cases h12c : (∀ e ∉ Ei i, n₁ e = .closed) ∧ (∀ e ∉ Ei i, n₂ e = .closed) ∧
        G.setsConnectedIn (Ei i) n₁ n₂ (B i) (L i)
    · rcases h12c with ⟨h1, h2, hc⟩
      rw [ite_eq_left ⟨h1, h2, hc⟩]
      have hreassoc : ∀ a x y : ℝ, a * (a * (x * y)) = (a * x) * (a * y) := fun _ _ _ => by ring
      rw [hreassoc, hone_side n₁ σ, hone_side n₂ σ']
      by_cases hp1 : ∀ x ∈ I i, ¬ Odd (G.degOdd (Ei i) n₁ x)
      · by_cases hp2 : ∀ x ∈ I i, ¬ Odd (G.degOdd (Ei i) n₂ x)
        · rw [ite_eq_left hp1, ite_eq_left hp2, ite_eq_left ⟨⟨h1, hp1⟩, ⟨h2, hp2⟩, hc⟩]
        · rw [ite_eq_right hp2, mul_zero, ite_eq_right (fun h => hp2 h.2.1.2)]
      · rw [ite_eq_right hp1, zero_mul, ite_eq_right (fun h => hp1 h.1.2)]
    · rw [ite_eq_right h12c, mul_zero, mul_zero, ite_eq_right (fun h => h12c ⟨h.1.1, h.2.1.1, h.2.2⟩)]
  -- Independence helpers on `I i₀` for `A`, `E_ext`, `blockRaw j` (`j ≠ i₀`), `M_local j` (`j ≠ i₀`), and `Z_local j`.
  have hA_indep : ∀ (i₀ : Fin k) (σ₁ σ₂ : V → Bool),
      (∀ x ∉ I i₀, σ₁ x = σ₂ x) → (∏ x ∈ A, spin (σ₁ x)) = ∏ x ∈ A, spin (σ₂ x) := by
    intro i₀ σ₁ σ₂ hσ
    refine Finset.prod_congr rfl fun x hxA => ?_
    rw [hσ x (Finset.disjoint_left.mp (hA_disj_I i₀) hxA)]
  have hEext_indep : ∀ (i₀ : Fin k) (σ₁ σ₂ : V → Bool),
      (∀ x ∉ I i₀, σ₁ x = σ₂ x) → G.hamOn E_ext σ₁ = G.hamOn E_ext σ₂ := by
    intro i₀ σ₁ σ₂ hσ
    refine Finset.sum_congr rfl fun e he => ?_
    have he_not_i₀ : e ∉ Ei i₀ := fun hi₀_mem =>
      (Finset.mem_sdiff.mp he).2 (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, hi₀_mem⟩)
    have hu : G.u e ∉ I i₀ := fun h => he_not_i₀ (hedge_of_I i₀ e (Or.inl h))
    have hv : G.v e ∉ I i₀ := fun h => he_not_i₀ (hedge_of_I i₀ e (Or.inr h))
    simp [EdgeGraph.edgeSpin, hσ _ hu, hσ _ hv]
  have hblockRaw_indep : ∀ {i₀ j : Fin k}, j ≠ i₀ → ∀ (σ₁ σ₂ τ₁ τ₂ : V → Bool),
      (∀ x ∉ I i₀, σ₁ x = σ₂ x) → (∀ x ∉ I i₀, τ₁ x = τ₂ x) →
      blockRaw j σ₁ τ₁ = blockRaw j σ₂ τ₂ := by
    intro i₀ j hji σ₁ σ₂ τ₁ τ₂ hσ hτ
    refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
    split_ifs
    · have hef_eq : ∀ (n : CurrentConfig E) (s₁ s₂ : V → Bool),
          (∀ x ∉ I i₀, s₁ x = s₂ x) →
          (∏ e ∈ Ei j, edgeFac e (n e) s₁) = ∏ e ∈ Ei j, edgeFac e (n e) s₂ := by
        intro n s₁ s₂ hs
        refine Finset.prod_congr rfl fun e he => ?_
        have huU : G.u e ∈ U j := (Finset.mem_filter.mp he).2.1
        have hvU : G.v e ∈ U j := (Finset.mem_filter.mp he).2.2.1
        have hu : G.u e ∉ I i₀ := Finset.disjoint_right.mp (hI_disj_U i₀ j hji.symm) huU
        have hv : G.v e ∉ I i₀ := Finset.disjoint_right.mp (hI_disj_U i₀ j hji.symm) hvU
        dsimp [edgeFac, EdgeGraph.edgeSpin]
        rw [hs _ hu, hs _ hv]
      rw [hef_eq n₁ σ₁ σ₂ hσ, hef_eq n₂ τ₁ τ₂ hτ]
    · rfl
  have hextSign_indep : ∀ {i₀ j : Fin k}, j ≠ i₀ → ∀ (n : CurrentConfig E) (σ₁ σ₂ : V → Bool),
      (∀ x ∉ I i₀, σ₁ x = σ₂ x) →
      extSign G (I j) (Ei j) n σ₁ = extSign G (I j) (Ei j) n σ₂ := by
    intro i₀ j hji n σ₁ σ₂ hσ
    refine Finset.prod_congr rfl fun x _ => ?_
    by_cases hx : x ∈ I i₀
    · have hxU : x ∉ U j := Finset.disjoint_left.mp (hI_disj_U i₀ j hji.symm) hx
      have hdeg0 : G.degOdd (Ei j) n x = 0 := by
        unfold EdgeGraph.degOdd EdgeGraph.degBool
        have hf1 : ((Ei j).filter fun e => (n e).isOdd && decide (G.u e = x)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro e he
          have hu : G.u e ∈ U j := (Finset.mem_filter.mp he).2.1
          have hne : G.u e ≠ x := fun h => hxU (h ▸ hu)
          simp [hne]
        have hf2 : ((Ei j).filter fun e => (n e).isOdd && decide (G.v e = x)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro e he
          have hv : G.v e ∈ U j := (Finset.mem_filter.mp he).2.2.1
          have hne : G.v e ≠ x := fun h => hxU (h ▸ hv)
          simp [hne]
        rw [hf1, hf2]; simp
      rw [hdeg0, pow_zero, pow_zero]
    · rw [hσ x hx]
  have hMlocal_indep : ∀ {i₀ j : Fin k}, j ≠ i₀ → ∀ (σ₁ σ₂ τ₁ τ₂ : V → Bool),
      (∀ x ∉ I i₀, σ₁ x = σ₂ x) → (∀ x ∉ I i₀, τ₁ x = τ₂ x) →
      M_local G (U j) (L j) (B j) (Ei j) σ₁ τ₁ = M_local G (U j) (L j) (B j) (Ei j) σ₂ τ₂ := by
    intro i₀ j hji σ₁ σ₂ τ₁ τ₂ hσ hτ
    unfold M_local
    refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
    split_ifs
    · change (G.currWeight (Ei j) n₁ * extSign G (I j) (Ei j) n₁ σ₁) *
          (G.currWeight (Ei j) n₂ * extSign G (I j) (Ei j) n₂ τ₁) = _
      rw [hextSign_indep hji n₁ σ₁ σ₂ hσ, hextSign_indep hji n₂ τ₁ τ₂ hτ]
    · rfl
  -- Induction on `J_idx` replacing `blockRaw i` by `M_local ...` for `i ∈ J_idx`.
  have havg_blocks : ∀ J_idx : Finset (Fin k),
      (∑ σ : V → Bool, ∑ σ' : V → Bool,
        (∏ x ∈ A, spin (σ x)) * Real.exp (G.hamOn E_ext σ) * Real.exp (G.hamOn E_ext σ') *
        (∏ i ∈ J_idx, M_local G (U i) (L i) (B i) (Ei i) σ σ') *
        (∏ i ∈ Finset.univ \ J_idx, blockRaw i σ σ')) =
      ∑ σ : V → Bool, ∑ σ' : V → Bool,
        (∏ x ∈ A, spin (σ x)) * Real.exp (G.hamOn E_ext σ) * Real.exp (G.hamOn E_ext σ') *
        ∏ i : Fin k, blockRaw i σ σ' := by
    intro J_idx
    induction J_idx using Finset.induction_on with
    | empty =>
      simp
    | insert i₀ T hi₀ ih =>
      rw [← ih]
      have hsdiff_T : Finset.univ \ T = insert i₀ (Finset.univ \ insert i₀ T) := by
        ext j; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
        by_cases hj : j = i₀ <;> simp [hj, hi₀]
      have hi₀_not : i₀ ∉ Finset.univ \ insert i₀ T := by simp
      let restFactor : (V → Bool) → (V → Bool) → ℝ := fun σ σ' =>
        (∏ x ∈ A, spin (σ x)) * Real.exp (G.hamOn E_ext σ) * Real.exp (G.hamOn E_ext σ') *
        (∏ i ∈ T, M_local G (U i) (L i) (B i) (Ei i) σ σ') *
        (∏ i ∈ Finset.univ \ insert i₀ T, blockRaw i σ σ')
      have hrest_indep : ∀ σ₁ σ₂ τ₁ τ₂ : V → Bool,
          (∀ x ∉ I i₀, σ₁ x = σ₂ x) → (∀ x ∉ I i₀, τ₁ x = τ₂ x) →
          restFactor σ₁ τ₁ = restFactor σ₂ τ₂ := by
        intro σ₁ σ₂ τ₁ τ₂ hσ hτ
        dsimp [restFactor]
        rw [hA_indep i₀ σ₁ σ₂ hσ, hEext_indep i₀ σ₁ σ₂ hσ, hEext_indep i₀ τ₁ τ₂ hτ]
        refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) ?_
        · refine Finset.prod_congr rfl fun j hjT => ?_
          have hji : j ≠ i₀ := fun h => hi₀ (h ▸ hjT)
          exact hMlocal_indep hji σ₁ σ₂ τ₁ τ₂ hσ hτ
        · refine Finset.prod_congr rfl fun j hj => ?_
          have hji : j ≠ i₀ := fun h => (Finset.mem_sdiff.mp hj).2 (h ▸ Finset.mem_insert_self _ _)
          exact hblockRaw_indep hji σ₁ σ₂ τ₁ τ₂ hσ hτ
      have hrhs_T :
          (∑ σ : V → Bool, ∑ σ' : V → Bool,
            (∏ x ∈ A, spin (σ x)) * Real.exp (G.hamOn E_ext σ) * Real.exp (G.hamOn E_ext σ') *
            (∏ i ∈ T, M_local G (U i) (L i) (B i) (Ei i) σ σ') *
            (∏ i ∈ Finset.univ \ T, blockRaw i σ σ')) =
          ∑ σ : V → Bool, ∑ σ' : V → Bool, restFactor σ σ' * blockRaw i₀ σ σ' := by
        refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun σ' _ => ?_
        rw [hsdiff_T, Finset.prod_insert hi₀_not]
        dsimp [restFactor]; ring
      have hlhs_ins :
          (∑ σ : V → Bool, ∑ σ' : V → Bool,
            (∏ x ∈ A, spin (σ x)) * Real.exp (G.hamOn E_ext σ) * Real.exp (G.hamOn E_ext σ') *
            (∏ i ∈ insert i₀ T, M_local G (U i) (L i) (B i) (Ei i) σ σ') *
            (∏ i ∈ Finset.univ \ insert i₀ T, blockRaw i σ σ')) =
          ∑ σ : V → Bool, ∑ σ' : V → Bool, restFactor σ σ' * M_local G (U i₀) (L i₀) (B i₀) (Ei i₀) σ σ' := by
        refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun σ' _ => ?_
        rw [Finset.prod_insert hi₀]
        dsimp [restFactor]; ring
      rw [hrhs_T, hlhs_ins]
      -- Apply `sum_mul_avg_on` to `σ'` and then to `σ` on `I i₀`!
      have havg_σ' : ∀ σ : V → Bool,
          (∑ σ' : V → Bool, restFactor σ σ' * blockRaw i₀ σ σ') =
          ∑ σ' : V → Bool, restFactor σ σ' *
            ((2 : ℝ) ^ (-((I i₀).card : ℤ)) *
              ∑ τ' : I i₀ → Bool, blockRaw i₀ σ (fun x => if h : x ∈ I i₀ then τ' ⟨x, h⟩ else σ' x)) := by
        intro σ
        rw [sum_mul_avg_on (I i₀) (fun σ' => restFactor σ σ') (fun σ' => blockRaw i₀ σ σ')
          (fun τ₁ τ₂ hτ => hrest_indep σ σ τ₁ τ₂ (fun _ _ => rfl) hτ)]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ' _ => by ring
      symm
      simp_rw [havg_σ']
      rw [Finset.sum_comm]
      have havg_σ : ∀ σ' : V → Bool,
          (∑ σ : V → Bool, restFactor σ σ' *
            ((2 : ℝ) ^ (-((I i₀).card : ℤ)) *
              ∑ τ' : I i₀ → Bool, blockRaw i₀ σ (fun x => if h : x ∈ I i₀ then τ' ⟨x, h⟩ else σ' x))) =
          ∑ σ : V → Bool, restFactor σ σ' * M_local G (U i₀) (L i₀) (B i₀) (Ei i₀) σ σ' := by
        intro σ'
        rw [sum_mul_avg_on (I i₀) (fun σ => restFactor σ σ')
          (fun σ => (2 : ℝ) ^ (-((I i₀).card : ℤ)) *
            ∑ τ' : I i₀ → Bool, blockRaw i₀ σ (fun x => if h : x ∈ I i₀ then τ' ⟨x, h⟩ else σ' x))
          (fun σ₁ σ₂ hσ => hrest_indep σ₁ σ₂ σ' σ' hσ (fun _ _ => rfl))]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← hblockRaw_avg i₀ σ σ']
        have hpull_c :
            (∑ τ : I i₀ → Bool, (2 : ℝ) ^ (-((I i₀).card : ℤ)) *
              ∑ τ' : I i₀ → Bool,
                blockRaw i₀ (fun x => if h : x ∈ I i₀ then τ ⟨x, h⟩ else σ x)
                            (fun x => if h : x ∈ I i₀ then τ' ⟨x, h⟩ else σ' x)) =
            (2 : ℝ) ^ (-((I i₀).card : ℤ)) *
              ∑ τ : I i₀ → Bool, ∑ τ' : I i₀ → Bool,
                blockRaw i₀ (fun x => if h : x ∈ I i₀ then τ ⟨x, h⟩ else σ x)
                            (fun x => if h : x ∈ I i₀ then τ' ⟨x, h⟩ else σ' x) :=
          (Finset.mul_sum _ _ _).symm
        rw [hpull_c]
        ring
      simp_rw [havg_σ]
      exact Finset.sum_comm
  have havg_full := havg_blocks Finset.univ
  simp only [Finset.sdiff_self, Finset.prod_empty, mul_one] at havg_full
  rw [hfourier_step, ← havg_full]
  -- Step 1c: Apply `0 ≤ M_local ≤ P_i * Z_local σ * Z_local σ'` and `∏_{x ∈ A} σ_x ≤ 1`.
  have hA_le_one : ∀ σ : V → Bool, (∏ x ∈ A, spin (σ x)) ≤ 1 := by
    intro σ
    have hsq1 : (∏ x ∈ A, spin (σ x)) ^ 2 = 1 := by
      rw [← Finset.prod_pow]
      exact Finset.prod_eq_one fun x _ => by rw [sq, spin_mul_self]
    have habs1 : |∏ x ∈ A, spin (σ x)| ≤ 1 := by
      have : (∏ x ∈ A, spin (σ x)) ^ 2 ≤ (1 : ℝ) ^ 2 := by rw [hsq1]; norm_num
      have := sq_le_sq.mp this
      rwa [abs_one] at this
    exact (le_abs_self _).trans habs1
  have hP_nn : ∀ i : Fin k, 0 ≤ G.collapsedConnectProb (U i) (L i) (B i) := by
    intro i
    rw [collapsedConnectProb_eq]
    exact div_nonneg (M_local_bounds G (hB_sub i) (fun _ => true) (fun _ => true)).1 (sq_nonneg _)
  have hprod_M_le : ∀ σ σ' : V → Bool,
      0 ≤ ∏ i : Fin k, M_local G (U i) (L i) (B i) (Ei i) σ σ' ∧
      (∏ i : Fin k, M_local G (U i) (L i) (B i) (Ei i) σ σ') ≤
        (∏ i : Fin k, G.collapsedConnectProb (U i) (L i) (B i)) *
        (∏ i : Fin k, Z_local G (U i) (L i) (Ei i) σ) *
        (∏ i : Fin k, Z_local G (U i) (L i) (Ei i) σ') := by
    intro σ σ'
    refine ⟨Finset.prod_nonneg fun i _ => (M_local_bounds G (hB_sub i) σ σ').1, ?_⟩
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => (M_local_bounds G (hB_sub i) σ σ').1) fun i _ => ?_
    rw [mul_assoc]
    exact (M_local_bounds G (hB_sub i) σ σ').2
  -- Un-average `Z_local` back to `G.partFnOn Finset.univ Finset.univ (fun _ => true)`.
  have hZ_unavg :
      (∑ σ : V → Bool, Real.exp (G.hamOn E_ext σ) * ∏ i : Fin k, Z_local G (U i) (L i) (Ei i) σ) =
      G.partFnOn Finset.univ Finset.univ (fun _ => true) := by
    have hZ_indep : ∀ (i₀ j : Fin k) (σ₁ σ₂ : V → Bool),
        (∀ x ∉ I i₀, σ₁ x = σ₂ x) →
        Z_local G (U j) (L j) (Ei j) σ₁ = Z_local G (U j) (L j) (Ei j) σ₂ := by
      intro i₀ j σ₁ σ₂ hσ
      unfold Z_local EdgeGraph.partFnOn
      congr 1
      refine Finset.sum_congr rfl fun τ _ => congrArg Real.exp (Finset.sum_congr rfl fun e he => ?_)
      congr 1
      by_cases hji : j = i₀
      · subst hji
        dsimp [EdgeGraph.edgeSpin]
        congr 1
        · by_cases hu : G.u e ∈ U j \ L j
          · simp [hu]
          · simp [hu, hσ _ hu]
        · by_cases hv : G.v e ∈ U j \ L j
          · simp [hv]
          · simp [hv, hσ _ hv]
      · have huU : G.u e ∈ U j := (Finset.mem_filter.mp he).2.1
        have hvU : G.v e ∈ U j := (Finset.mem_filter.mp he).2.2.1
        have hu : G.u e ∉ I i₀ := Finset.disjoint_right.mp (hI_disj_U i₀ j (Ne.symm hji)) huU
        have hv : G.v e ∉ I i₀ := Finset.disjoint_right.mp (hI_disj_U i₀ j (Ne.symm hji)) hvU
        dsimp [EdgeGraph.edgeSpin]
        congr 1
        · by_cases hu' : G.u e ∈ U j \ L j <;> simp [hu', hσ _ hu]
        · by_cases hv' : G.v e ∈ U j \ L j <;> simp [hv', hσ _ hv]
    have hham_indep : ∀ {i₀ j : Fin k}, j ≠ i₀ → ∀ (σ₁ σ₂ : V → Bool),
        (∀ x ∉ I i₀, σ₁ x = σ₂ x) → G.hamOn (Ei j) σ₁ = G.hamOn (Ei j) σ₂ := by
      intro i₀ j hji σ₁ σ₂ hσ
      refine Finset.sum_congr rfl fun e he => ?_
      have huU : G.u e ∈ U j := (Finset.mem_filter.mp he).2.1
      have hvU : G.v e ∈ U j := (Finset.mem_filter.mp he).2.2.1
      have hu : G.u e ∉ I i₀ := Finset.disjoint_right.mp (hI_disj_U i₀ j (Ne.symm hji)) huU
      have hv : G.v e ∉ I i₀ := Finset.disjoint_right.mp (hI_disj_U i₀ j (Ne.symm hji)) hvU
      simp [EdgeGraph.edgeSpin, hσ _ hu, hσ _ hv]
    have hZ_ind : ∀ J_idx : Finset (Fin k),
        (∑ σ : V → Bool, Real.exp (G.hamOn E_ext σ) *
          (∏ i ∈ J_idx, Z_local G (U i) (L i) (Ei i) σ) *
          (∏ i ∈ Finset.univ \ J_idx, Real.exp (G.hamOn (Ei i) σ))) =
        ∑ σ : V → Bool, Real.exp (G.hamOn E_ext σ) * ∏ i : Fin k, Real.exp (G.hamOn (Ei i) σ) := by
      intro J_idx
      induction J_idx using Finset.induction_on with
      | empty => simp
      | insert i₀ T hi₀ ih =>
        rw [← ih]
        have hsdiff_T : Finset.univ \ T = insert i₀ (Finset.univ \ insert i₀ T) := by
          ext j; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
          by_cases hj : j = i₀ <;> simp [hj, hi₀]
        have hi₀_not : i₀ ∉ Finset.univ \ insert i₀ T := by simp
        let ΦZ : (V → Bool) → ℝ := fun σ =>
          Real.exp (G.hamOn E_ext σ) * (∏ i ∈ T, Z_local G (U i) (L i) (Ei i) σ) *
          (∏ i ∈ Finset.univ \ insert i₀ T, Real.exp (G.hamOn (Ei i) σ))
        have hΦZ_indep : ∀ σ₁ σ₂ : V → Bool, (∀ x ∉ I i₀, σ₁ x = σ₂ x) → ΦZ σ₁ = ΦZ σ₂ := by
          intro σ₁ σ₂ hσ
          dsimp [ΦZ]
          rw [hEext_indep i₀ σ₁ σ₂ hσ]
          refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) ?_
          · exact Finset.prod_congr rfl fun j _ => hZ_indep i₀ j σ₁ σ₂ hσ
          · refine Finset.prod_congr rfl fun j hj => ?_
            have hji : j ≠ i₀ := fun h => (Finset.mem_sdiff.mp hj).2 (h ▸ Finset.mem_insert_self _ _)
            rw [hham_indep hji σ₁ σ₂ hσ]
        have hlhs_Z :
            (∑ σ : V → Bool, Real.exp (G.hamOn E_ext σ) *
              (∏ i ∈ insert i₀ T, Z_local G (U i) (L i) (Ei i) σ) *
              (∏ i ∈ Finset.univ \ insert i₀ T, Real.exp (G.hamOn (Ei i) σ))) =
            ∑ σ : V → Bool, ΦZ σ * Z_local G (U i₀) (L i₀) (Ei i₀) σ := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.prod_insert hi₀]
          dsimp [ΦZ]; ring
        have hrhs_Z :
            (∑ σ : V → Bool, Real.exp (G.hamOn E_ext σ) *
              (∏ i ∈ T, Z_local G (U i) (L i) (Ei i) σ) *
              (∏ i ∈ Finset.univ \ T, Real.exp (G.hamOn (Ei i) σ))) =
            ∑ σ : V → Bool, ΦZ σ * Real.exp (G.hamOn (Ei i₀) σ) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [hsdiff_T, Finset.prod_insert hi₀_not]
          dsimp [ΦZ]; ring
        rw [hlhs_Z, hrhs_Z, sum_mul_avg_on (I i₀) ΦZ (fun σ => Real.exp (G.hamOn (Ei i₀) σ)) hΦZ_indep]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        unfold Z_local EdgeGraph.partFnOn
        dsimp [I]
        ring
    have hZ_full := hZ_ind Finset.univ
    simp only [Finset.sdiff_self, Finset.prod_empty, mul_one] at hZ_full
    rw [hZ_full]
    have hham_univ : ∀ σ : V → Bool,
        Real.exp (G.hamOn E_ext σ) * (∏ i : Fin k, Real.exp (G.hamOn (Ei i) σ)) =
        Real.exp (G.hamOn Finset.univ σ) := by
      intro σ
      rw [← Real.exp_sum, ← Real.exp_add]
      congr 1
      unfold EdgeGraph.hamOn
      rw [← Finset.sum_biUnion (fun i _ j _ hij => hEi_disj i j hij),
        Finset.sum_sdiff (Finset.subset_univ _)]
    simp_rw [hham_univ]
    unfold EdgeGraph.partFnOn
    let eUniv : (↥(Finset.univ : Finset V) → Bool) ≃ (V → Bool) :=
      { toFun := fun τ x => τ ⟨x, Finset.mem_univ x⟩
        invFun := fun σ u => σ u.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp eUniv.symm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    congr 2; funext x; simp [eUniv]
  -- Conclude the inequality.
  have hsum_bound :
      (∑ σ : V → Bool, ∑ σ' : V → Bool,
        (∏ x ∈ A, spin (σ x)) * Real.exp (G.hamOn E_ext σ) * Real.exp (G.hamOn E_ext σ') *
        ∏ i : Fin k, M_local G (U i) (L i) (B i) (Ei i) σ σ') ≤
      (∏ i : Fin k, G.collapsedConnectProb (U i) (L i) (B i)) *
        G.partFnOn Finset.univ Finset.univ (fun _ => true) ^ 2 := by
    calc (∑ σ : V → Bool, ∑ σ' : V → Bool,
            (∏ x ∈ A, spin (σ x)) * Real.exp (G.hamOn E_ext σ) * Real.exp (G.hamOn E_ext σ') *
            ∏ i : Fin k, M_local G (U i) (L i) (B i) (Ei i) σ σ')
        ≤ ∑ σ : V → Bool, ∑ σ' : V → Bool,
            (∏ i : Fin k, G.collapsedConnectProb (U i) (L i) (B i)) *
            (Real.exp (G.hamOn E_ext σ) * ∏ i : Fin k, Z_local G (U i) (L i) (Ei i) σ) *
            (Real.exp (G.hamOn E_ext σ') * ∏ i : Fin k, Z_local G (U i) (L i) (Ei i) σ') := by
          refine Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun σ' _ => ?_
          obtain ⟨hM0, hMle⟩ := hprod_M_le σ σ'
          have hexp_nn : 0 ≤ Real.exp (G.hamOn E_ext σ) * Real.exp (G.hamOn E_ext σ') :=
            mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
          calc (∏ x ∈ A, spin (σ x)) * Real.exp (G.hamOn E_ext σ) * Real.exp (G.hamOn E_ext σ') *
                  (∏ i : Fin k, M_local G (U i) (L i) (B i) (Ei i) σ σ')
              = (∏ x ∈ A, spin (σ x)) *
                ((Real.exp (G.hamOn E_ext σ) * Real.exp (G.hamOn E_ext σ')) *
                 (∏ i : Fin k, M_local G (U i) (L i) (B i) (Ei i) σ σ')) := by ring
            _ ≤ 1 * ((Real.exp (G.hamOn E_ext σ) * Real.exp (G.hamOn E_ext σ')) *
                 (∏ i : Fin k, M_local G (U i) (L i) (B i) (Ei i) σ σ')) :=
                mul_le_mul_of_nonneg_right (hA_le_one σ) (mul_nonneg hexp_nn hM0)
            _ ≤ 1 * ((Real.exp (G.hamOn E_ext σ) * Real.exp (G.hamOn E_ext σ')) *
                 ((∏ i : Fin k, G.collapsedConnectProb (U i) (L i) (B i)) *
                  (∏ i : Fin k, Z_local G (U i) (L i) (Ei i) σ) *
                  (∏ i : Fin k, Z_local G (U i) (L i) (Ei i) σ'))) := by
                rw [one_mul, one_mul]
                exact mul_le_mul_of_nonneg_left hMle hexp_nn
            _ = _ := by ring
      _ = (∏ i : Fin k, G.collapsedConnectProb (U i) (L i) (B i)) *
            (∑ σ : V → Bool, Real.exp (G.hamOn E_ext σ) * ∏ i : Fin k, Z_local G (U i) (L i) (Ei i) σ) *
            (∑ σ' : V → Bool, Real.exp (G.hamOn E_ext σ') * ∏ i : Fin k, Z_local G (U i) (L i) (Ei i) σ') := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
      _ = (∏ i : Fin k, G.collapsedConnectProb (U i) (L i) (B i)) *
            G.partFnOn Finset.univ Finset.univ (fun _ => true) ^ 2 := by
          rw [hZ_unavg, sq, mul_assoc]
  calc (2 : ℝ) ^ (-(2 * Fintype.card V : ℤ)) *
        (∑ σ : V → Bool, ∑ σ' : V → Bool,
          (∏ x ∈ A, spin (σ x)) * Real.exp (G.hamOn E_ext σ) * Real.exp (G.hamOn E_ext σ') *
          ∏ i : Fin k, M_local G (U i) (L i) (B i) (Ei i) σ σ')
      ≤ (2 : ℝ) ^ (-(2 * Fintype.card V : ℤ)) *
        ((∏ i : Fin k, G.collapsedConnectProb (U i) (L i) (B i)) *
          G.partFnOn Finset.univ Finset.univ (fun _ => true) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_bound (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le
    _ = (∏ i : Fin k, G.collapsedConnectProb (U i) (L i) (B i)) *
        ((2 : ℝ) ^ (-(2 * Fintype.card V : ℤ)) *
          G.partFnOn Finset.univ Finset.univ (fun _ => true) ^ 2) := by ring

end GraphTheory

end IsingOrderedGap.RandomCurrentMeet
