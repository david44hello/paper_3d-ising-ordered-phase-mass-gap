-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_ShellInterpolation

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped BigOperators ENNReal

namespace IsingOrderedGap.AppBTiltPropB7

/-- The copy of a lattice cube in the enlarged box contains precisely
the ordinary sites of the cube, with no terminal. -/
theorem terminal_box_image (M : ℕ) (A : Finset Site) :
    (Finset.univ.filter fun v : OneGhostV M => ∃ w ∈ A, oneGhostEmb M w = some v) =
      (Finset.univ.filter fun v : cube M => v.1 ∈ A).image
        (fun v => (Sum.inl (boxSiteEquiv M v) : OneGhostV M)) := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨w, hw, he⟩
    by_cases h : w ∈ cube M
    · exact ⟨⟨w,h⟩, hw, Option.some.inj ((oneGhostEmb_of_mem h).symm.trans he)⟩
    · simp [oneGhostEmb, h] at he
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.1, hw, oneGhostEmb_of_mem w.2⟩

set_option maxHeartbeats 850000 in
/-- One application of lattice screening, integrated with the terminal
fixed first to one sign and then to the other. The clearance is measured
in the actual finite plus box. No exterior graph estimate is required. -/
theorem terminal_shell_step {β' C K : ℝ} {L b M : ℕ} {y : Site}
    (hβ : 0 ≤ β') (h : Site → ℝ) (hn : ∀ x, 0 ≤ h x)
    (hsub : closedCube y (L * b + 1) ⊆ cube M)
    (hz : ∀ w ∈ closedCube y (L * b), h w = 0)
    (hbase : LatticeShellAt β' L b C) :
    let F := tiltOneGhostGraph hβ M h hn
    let g := oneGhostExtField β' M
    let s := oneGhostS M
    let B := fun d : ℕ => Finset.univ.filter fun v : OneGhostV M =>
      ∃ w ∈ closedCube y d, oneGhostEmb M w = some v
    let Z := fun σ : OneGhostV M → Bool =>
      (√(criticalA b))⁻¹ * (((B b).card : ℝ)⁻¹ * ∑ v ∈ B b, spin (σ v))
    terminalDefect F g s K (B b) ≤
      (L : ℝ) ^ (-(10 : ℝ)) * terminalDefect F g s K (B (L * b)) +
        (Real.exp (6 * K) * C) * gibbsCov F.J g (fun σ => spin (σ s)) Z := by
  intro F g s B Z
  let G : FiniteGraph (cube M) :=
    ⟨fun u v => coupling β' u.1 v.1, fun u v => coupling_symm' _ _ _,
      fun u v => coupling_nonneg' hβ _ _, fun u => coupling_self' _ _⟩
  let f := fun v : cube M => h v.1
  let g₀ := fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1
  let gt := fun (t : ℝ) (v : cube M) => g₀ v + t * f v
  let A := fun d : ℕ => Finset.univ.filter fun v : cube M => v.1 ∈ closedCube y d
  let Z₀ := fun σ : cube M → Bool =>
    (√(criticalA b))⁻¹ * (((A b).card : ℝ)⁻¹ * ∑ v ∈ A b, spin (σ v))
  have hint := integrated_shell G g₀ f (A b) (A (L * b)) Z₀ ((L : ℝ) ^ (-(10 : ℝ))) C
    (fun t hlo hhi => hbase M y G f t rfl hsub (fun v => hn v.1)
      (fun v hv => hz v.1 hv) hlo hhi)
  let ι := fun v : cube M => (Sum.inl (boxSiteEquiv M v) : OneGhostV M)
  have hι : Function.Injective ι := fun _ _ e => (boxSiteEquiv M).injective (Sum.inl.inj e)
  have hB (d : ℕ) : B d = (A d).image ι := terminal_box_image M (closedCube y d)
  have hpin (d : ℕ) (a c : Bool) :
      F.condMeanFieldOnConst g {s} c (fun σ => if ∀ v ∈ B d, σ v = a then (1 : ℝ) else 0) =
        gibbsMean G.J (gt (spin c)) (fun σ => if ∀ v ∈ A d, σ v = a then (1 : ℝ) else 0) := by
    refine Eq.trans ?_ (tiltOneGhostGraph_condMean_eq hβ M h hn c
      (fun σ => if ∀ v ∈ A d, σ v = a then (1 : ℝ) else 0))
    refine congrArg (F.condMeanFieldOnConst g {s} c) (funext fun σ => ?_)
    simp only [hB, Finset.forall_mem_image, ι]
  have hZ (c : Bool) : F.condMeanFieldOnConst g {s} c Z = gibbsMean G.J (gt (spin c)) Z₀ := by
    refine Eq.trans ?_ (tiltOneGhostGraph_condMean_eq hβ M h hn c Z₀)
    refine congrArg (F.condMeanFieldOnConst g {s} c) (funext fun σ => ?_)
    dsimp only [Z, Z₀]
    rw [hB, Finset.card_image_of_injective _ hι, Finset.sum_image hι.injOn]
  let q := gibbsMean F.J g (fun σ => if σ s = true then 1 else 0)
  let Q := 4 * q * (1 - q)
  obtain ⟨_, _, hQ, hcov⟩ := cov_single_spin_eq_half_Q_delta F g s
  have hfactor : 0 ≤ (1 / 2 : ℝ) * Q * Real.exp (6 * K) :=
    mul_nonneg (mul_nonneg (by norm_num) hQ.le) (Real.exp_pos _).le
  rw [hcov Z, hZ, hZ]
  unfold terminalDefect
  simp only [hpin, spin, ↓reduceIte, Bool.false_eq_true]
  dsimp only [gt]
  have hm := mul_le_mul_of_nonneg_left hint hfactor
  dsimp only [Q, q] at hm
  linear_combination hm

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Adapted from the conditional shell comparison in AppB_TiltPropB7.lean.
/-- The two conditional pin masses have log difference at most `2 * C_sep`.
Their relative weights give the mean spin at `s` under the pin on `S`. -/
theorem homog_J3_pin_mass
    {F : FiniteGraph V} (g_ext : V → ℝ) {ι : Site → Option V} {β' C_sep : ℝ}
    {z : Site} {R : ℕ} {B_lat : Finset Site} {s : V}
    (hβ' : 0 ≤ β') (hR : 2 ≤ R) (hHom : IsHomogeneousInCube F ι β' z R)
    (hC_sep : 0 ≤ C_sep) (hB_sub : B_lat ⊆ openCube z (R - 1))
    (hg0 : ∀ x ∈ closedCube z (R - 1), ∀ v : V, ι x = some v → g_ext v = 0)
    (hs_out : ∀ x ∈ closedCube z (R - 1), ι x ≠ some s)
    (hsep : ∀ (J_lat : Site → Site → ℝ), IsCoupling 0 β' J_lat →
      ∀ (g_lat : Site → ℝ) (τ : Site → Bool),
        |logOdds (couplingLaw J_lat (closedCube z (R - 1)) g_lat : Measure _)
          B_lat (closedCube z (R - 1) \ openCube z (R - 1)) τ| ≤ C_sep)
    (S : Finset V) (hS : ∀ v ∈ S, ∃ x ∈ B_lat, ι x = some v) (b : Bool) :
    let pin := fun (σ : V → Bool) => if ∀ v ∈ S, σ v = b then (1 : ℝ) else 0
    let p := fun c : Bool => F.condMeanFieldOnConst g_ext {s} c pin
    let q := gibbsMean F.J g_ext (fun σ => if σ s = true then 1 else 0)
    0 < p true ∧ 0 < p false ∧
    |Real.log (p true) - Real.log (p false)| ≤ 2 * C_sep ∧
    F.condMeanFieldOnConst g_ext S b (fun σ => spin (σ s)) =
      (q * p true - (1 - q) * p false) / (q * p true + (1 - q) * p false) := by
  intro pin p q
  have hnps : ¬ inSiteSet ι (closedCube z (R - 1)) s := by rintro ⟨x, hx, hιx⟩; exact hs_out x hx hιx
  let ws : {v : V // ¬ inSiteSet ι (closedCube z (R - 1)) v} := ⟨s, hnps⟩
  have hpin_nn : ∀ σ, 0 ≤ pin σ := fun σ => by dsimp [pin]; split_ifs <;> norm_num
  have hpin_dep : ∀ σ₁ σ₂ : V → Bool,
      (∀ x ∈ B_lat, ∀ v : V, ι x = some v → σ₁ v = σ₂ v) → pin σ₁ = pin σ₂ := by
    intro σ₁ σ₂ hEq; dsimp [pin]
    have hiff : (∀ v ∈ S, σ₁ v = b) ↔ (∀ v ∈ S, σ₂ v = b) :=
      forall₂_congr fun v hv => by
        obtain ⟨x, hxB, hιx⟩ := hS v hv
        rw [hEq x hxB v hιx]
    by_cases h1 : ∀ v ∈ S, σ₂ v = b <;> simp [h1, hiff]
  obtain ⟨E₀, hE₀_nn, hsand⟩ := homog_J3_eta_sandwich g_ext hβ' hR hHom (isSubgraph_refl F)
    hC_sep hB_sub hg0 hsep pin hpin_nn hpin_dep
  let join := (Equiv.piEquivPiSubtypeProd (inSiteSet ι (closedCube z (R - 1))) (fun _ => Bool)).symm
  let W_η : ({v : V // ¬ inSiteSet ι (closedCube z (R - 1)) v} → Bool) → ℝ := fun η =>
    outerWeight (inSiteSet ι (closedCube z (R - 1))) F.J g_ext η *
      partitionFn (fun u w : {v : V // inSiteSet ι (closedCube z (R - 1)) v} => F.J u.1 w.1)
        (inducedField (inSiteSet ι (closedCube z (R - 1))) F.J g_ext η)
  let m_η : ({v : V // ¬ inSiteSet ι (closedCube z (R - 1)) v} → Bool) → ℝ := fun η =>
    gibbsMean (fun u w : {v : V // inSiteSet ι (closedCube z (R - 1)) v} => F.J u.1 w.1)
      (inducedField (inSiteSet ι (closedCube z (R - 1))) F.J g_ext η)
      (fun ξ => pin (join (ξ, η)))
  have hW_pos : ∀ η, 0 < W_η η := fun η => mul_pos (Real.exp_pos _) (partitionFn_pos _ _)
  have hsplit_any : ∀ (G_out : ({v : V // ¬ inSiteSet ι (closedCube z (R - 1)) v} → Bool) → ℝ),
      (∑ σ : V → Bool, weight F.J g_ext σ * (pin σ * G_out (fun v => σ v.1))) =
      ∑ η, W_η η * m_η η * G_out η := by
    intro G_out
    have hsum : (∑ σ : V → Bool, weight F.J g_ext σ * (pin σ * G_out (fun v => σ v.1))) =
        ∑ η, outerWeight (inSiteSet ι (closedCube z (R - 1))) F.J g_ext η * (G_out η *
          ∑ ξ, weight (fun u w : {v : V // inSiteSet ι (closedCube z (R - 1)) v} => F.J u.1 w.1)
            (inducedField (inSiteSet ι (closedCube z (R - 1))) F.J g_ext η) ξ * pin (join (ξ, η))) := by
      rw [← Equiv.sum_comp join, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun η _ => ?_
      have hin : ∀ ξ (u : {v // inSiteSet ι (closedCube z (R - 1)) v}), join (ξ, η) u.1 = ξ u := fun ξ u => by
        simp [join, Equiv.piEquivPiSubtypeProd, u.2]
      have hout : ∀ ξ (w : {v // ¬ inSiteSet ι (closedCube z (R - 1)) v}), join (ξ, η) w.1 = η w := fun ξ w => by
        simp [join, Equiv.piEquivPiSubtypeProd, w.2]
      have hw : ∀ ξ, weight F.J g_ext (join (ξ, η)) =
          outerWeight (inSiteSet ι (closedCube z (R - 1))) F.J g_ext η *
            weight (fun u w : {v : V // inSiteSet ι (closedCube z (R - 1)) v} => F.J u.1 w.1)
              (inducedField (inSiteSet ι (closedCube z (R - 1))) F.J g_ext η) ξ := by
        intro ξ
        have hq := quadratic_split (inSiteSet ι (closedCube z (R - 1))) F.J F.symm g_ext
          (fun v => spin (join (ξ, η) v))
        simp only [hin, hout] at hq
        rw [weight, interaction, hq, Real.exp_add, mul_comm]; rfl
      simp only [hw, hout, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ξ _ => by ring
    rw [hsum]
    refine Finset.sum_congr rfl fun η _ => ?_
    dsimp [W_η, m_η]
    unfold gibbsMean
    have hZin := (partitionFn_pos (fun u w : {v : V // inSiteSet ι (closedCube z (R - 1)) v} => F.J u.1 w.1)
      (inducedField (inSiteSet ι (closedCube z (R - 1))) F.J g_ext η)).ne'
    field_simp [hZin]
  have hsplit_one : ∀ (G_out : ({v : V // ¬ inSiteSet ι (closedCube z (R - 1)) v} → Bool) → ℝ),
      (∑ σ : V → Bool, weight F.J g_ext σ * G_out (fun v => σ v.1)) =
      ∑ η, W_η η * G_out η := by
    intro G_out
    have h1 := sum_weight_split (inSiteSet ι (closedCube z (R - 1))) F.J F.symm g_ext (fun _ => 1) G_out
    simp only [one_mul, mul_one] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun η _ => ?_
    dsimp [W_η, partitionFn]; ring
  -- W c is the total weight with spin c at s. N c also imposes the pin.
  let W := fun c : Bool => ∑ σ : V → Bool, if σ s = c then weight F.J g_ext σ else 0
  let N := fun c : Bool => ∑ σ : V → Bool, if σ s = c then weight F.J g_ext σ * pin σ else 0
  have hW : ∀ c, 0 < W c := fun c =>
    Finset.sum_pos' (fun σ _ => by
      split_ifs
      · exact (weight_pos _ _ _).le
      · exact le_rfl)
      ⟨fun _ => c, Finset.mem_univ _, by simp [weight_pos]⟩
  have hp_eq (c : Bool) : p c = N c / W c := by
    dsimp only [p, FiniteGraph.condMeanFieldOnConst]
    simp only [Finset.mem_singleton, forall_eq]
    rfl
  have hN_sand (c : Bool) :
      Real.exp (-C_sep) * E₀ * W c ≤ N c ∧ N c ≤ Real.exp C_sep * E₀ * W c := by
    have hN_split := hsplit_any (fun η => if η ws = c then 1 else 0)
    have hW_split := hsplit_one (fun η => if η ws = c then 1 else 0)
    simp only [ws, mul_ite, mul_one, mul_zero] at hN_split hW_split
    dsimp only [N, W]
    rw [hN_split, hW_split, Finset.mul_sum, Finset.mul_sum]
    constructor
    · refine Finset.sum_le_sum fun η _ => ?_
      split_ifs
      · rw [mul_comm _ (W_η η)]
        exact mul_le_mul_of_nonneg_left (hsand η).1 (hW_pos η).le
      · simp
    · refine Finset.sum_le_sum fun η _ => ?_
      split_ifs
      · rw [mul_comm _ (W_η η)]
        exact mul_le_mul_of_nonneg_left (hsand η).2 (hW_pos η).le
      · simp
  -- The constant b configuration gives positive mass on one side of the sandwich.
  have hE₀_pos : 0 < E₀ := by
    have hNb : 0 < N b :=
      Finset.sum_pos' (fun σ _ => by
        split_ifs
        · exact mul_nonneg (weight_pos _ _ _).le (hpin_nn σ)
        · exact le_rfl)
        ⟨fun _ => b, Finset.mem_univ _, by simp [pin, weight_pos]⟩
    by_contra h
    have hzero := le_antisymm (not_lt.mp h) hE₀_nn
    have hu := (hN_sand b).2
    rw [hzero, mul_zero, zero_mul] at hu
    exact hNb.not_ge hu
  have hp_sand (c : Bool) : Real.exp (-C_sep) * E₀ ≤ p c ∧ p c ≤ Real.exp C_sep * E₀ := by
    rw [hp_eq, le_div_iff₀ (hW c), div_le_iff₀ (hW c)]
    exact hN_sand c
  have hp_pos (c : Bool) : 0 < p c :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) hE₀_pos) (hp_sand c).1
  refine ⟨hp_pos true, hp_pos false, ?_, ?_⟩
  · have hlog (c : Bool) : -C_sep + Real.log E₀ ≤ Real.log (p c) ∧
        Real.log (p c) ≤ C_sep + Real.log E₀ := by
      have hl := Real.log_le_log (mul_pos (Real.exp_pos _) hE₀_pos) (hp_sand c).1
      have hu := Real.log_le_log (hp_pos c) (hp_sand c).2
      rw [Real.log_mul (Real.exp_pos _).ne' hE₀_pos.ne', Real.log_exp] at hl hu
      exact ⟨hl, hu⟩
    rw [abs_le]
    constructor <;> linarith only [(hlog true).1, (hlog true).2, (hlog false).1, (hlog false).2]
  · let Z := partitionFn F.J g_ext
    have hZ_pos : 0 < Z := partitionFn_pos _ _
    have hZ_eq : W true + W false = Z := by
      dsimp only [W, Z, partitionFn]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun σ _ => by cases σ s <;> simp
    have hq_W : q = W true / Z := by
      simp only [q, gibbsMean, W, Z, mul_ite, mul_one, mul_zero]
    have h1q_W : 1 - q = W false / Z := by
      rw [hq_W]
      field_simp [hZ_pos.ne']
      linarith only [hZ_eq]
    have hplus : q * p true = N true / Z := by
      rw [hq_W, hp_eq, mul_comm, div_mul_div_cancel₀ (hW true).ne']
    have hminus : (1 - q) * p false = N false / Z := by
      rw [h1q_W, hp_eq, mul_comm, div_mul_div_cancel₀ (hW false).ne']
    rw [hplus, hminus, ← sub_div, ← add_div, div_div_div_cancel_right₀ hZ_pos.ne']
    unfold FiniteGraph.condMeanFieldOnConst
    dsimp only [N, pin]
    congr 1
    · rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      cases σ s <;> simp [spin, mul_ite]
      split_ifs <;> simp
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      cases σ s <;> simp [mul_ite]

/-- At the first and last scales, the separated-set estimate converts between
terminal oscillations and the log ratios used in the iteration. -/
theorem terminal_defect_bounds
    {F : FiniteGraph V} (g_ext : V → ℝ) {ι : Site → Option V} {β' C_sep : ℝ}
    {z : Site} {R : ℕ} {B_lat : Finset Site} {s : V}
    (hβ' : 0 ≤ β') (hR : 2 ≤ R) (hHom : IsHomogeneousInCube F ι β' z R)
    (hC_sep : 0 ≤ C_sep) (hB_sub : B_lat ⊆ openCube z (R - 1))
    (hg0 : ∀ x ∈ closedCube z (R - 1), ∀ v : V, ι x = some v → g_ext v = 0)
    (hs_out : ∀ x ∈ closedCube z (R - 1), ι x ≠ some s)
    (hsep : ∀ (J_lat : Site → Site → ℝ), IsCoupling 0 β' J_lat →
      ∀ (g_lat : Site → ℝ) (τ : Site → Bool),
        |logOdds (couplingLaw J_lat (closedCube z (R - 1)) g_lat : Measure _)
          B_lat (closedCube z (R - 1) \ openCube z (R - 1)) τ| ≤ C_sep)
    (S : Finset V) (hS : ∀ v ∈ S, ∃ x ∈ B_lat, ι x = some v) :
    let q := gibbsMean F.J g_ext (fun σ => if σ s = true then 1 else 0)
    let Q := 4 * q * (1 - q)
    F.condMeanFieldOnConst g_ext S true (fun σ => spin (σ s)) -
        F.condMeanFieldOnConst g_ext S false (fun σ => spin (σ s)) ≤
      terminalDefect F g_ext s C_sep S ∧
    terminalDefect F g_ext s C_sep S ≤ Real.exp (8 * C_sep) * Q := by
  intro q Q
  obtain ⟨hq, h1, hQ, _⟩ := cov_single_spin_eq_half_Q_delta F g_ext s
  have hm := homog_J3_pin_mass g_ext hβ' hR hHom hC_sep hB_sub hg0 hs_out hsep S hS
  obtain ⟨hx, hy, hxy, hp⟩ := hm true
  obtain ⟨hu, hv, huv, hn⟩ := hm false
  constructor
  · have hd : 0 ≤ F.condMeanFieldOnConst g_ext S true (fun σ => spin (σ s)) -
        F.condMeanFieldOnConst g_ext S false (fun σ => spin (σ s)) :=
      sub_nonneg.mpr (isIncreasing_condMeanSet_spin F g_ext S s
        (fun _ => false) (fun _ => true) (by simp))
    rw [hp, hn] at hd ⊢
    exact terminal_osc_le hq h1 hC_sep hx hy hu hv hxy huv hd
  · unfold terminalDefect
    have hle := sub_le_sub (le_trans (le_abs_self _) hxy) (abs_le.mp huv).1
    have hfac : 0 ≤ (1 / 2 : ℝ) * Q * Real.exp (6 * C_sep) :=
      mul_nonneg (mul_nonneg (by norm_num) hQ.le) (Real.exp_pos _).le
    refine (mul_le_mul_of_nonneg_left hle hfac).trans ?_
    rw [show (8 : ℝ) * C_sep = 6 * C_sep + 2 * C_sep by ring, Real.exp_add]
    have hc : 2 * C_sep ≤ Real.exp (2 * C_sep) := by linarith [Real.add_one_le_exp (2 * C_sep)]
    calc
      _ = Real.exp (6 * C_sep) * (2 * C_sep) * Q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le) hQ.le

end IsingOrderedGap.AppBTiltPropB7
