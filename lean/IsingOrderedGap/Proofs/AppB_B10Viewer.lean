-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_CapacityChain
public import IsingOrderedGap.Proofs.AppB_B10Stack
public import IsingOrderedGap.Proofs.AppB_B10Range

/-!
# Appendix B.2 — viewers in the single-current transfer

LowTemp, Lemma 3.20, uses two different radii about a viewer. The smaller
one controls excursions to the discarded target, and the larger one lets
Ordered, Theorem A.1(3), see all of the retained target.
-/

@[expose] public section

open scoped Classical
open IsingOrderedGap.AppBFull IsingOrderedGap.RandomCurrentMeet

namespace IsingOrderedGap.AppBB10
noncomputable section
namespace Stack

variable {M k K : ℕ} (s : Stack M k K)

/-- Two independent sourceless currents with the normalization of `jointWeight`. -/
def vacuumHit (z : Site) (T : Finset Site) : ℝ :=
  let G := boxEdgeGraph s.β M
  G.twoCurrentEventWeight ∅ (fun n m =>
      ∃ v w : cube M, v.val = z ∧ w.val ∈ T ∧ G.connectedIn Finset.univ n m v w) /
    ((2 : ℝ) ^ (-(2 * Fintype.card (cube M) : ℤ)) *
      G.partFnOn Finset.univ Finset.univ (fun _ => true) ^ 2)

/-- LowTemp 3497–3506, the vacant cut and restoration inequality, on
components of positive mass. There is no restriction on the second current. -/
def ConditionalHit : Prop :=
  ∀ D ∈ (cube M).powerset, 0 < s.P D → ∀ z ∈ cube M,
    (∑ C ∈ (cube M).powerset, if z ∈ C then s.joint D C else 0) / s.P D ≤
      s.vacuumHit z D

private lemma joint_le_hit (hhit : s.ConditionalHit)
    {D : Finset Site} (hD : D ∈ (cube M).powerset) {z : Site} (hz : z ∈ cube M) :
    (∑ C ∈ (cube M).powerset, if z ∈ C then s.joint D C else 0) ≤
      s.P D * s.vacuumHit z D := by
  have hP : 0 ≤ s.P D := singleCurrentCompWeight_nonneg _ _ _ _ _
  rcases hP.eq_or_lt with h | h
  · rw [← h, zero_mul]
    refine le_trans (b := ∑ C ∈ (cube M).powerset, s.joint D C) ?_
      ((jointWeight_sum_right _ _ _ _ _).le.trans h.ge)
    refine Finset.sum_le_sum fun C _ => ?_
    split
    · exact le_rfl
    · exact jointWeight_nonneg _ _ _ _ _ _
  · rw [mul_comm]
    exact (div_le_iff₀ h).mp (hhit D hD h z hz)

private lemma indicator_union {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    {x : ℝ} (hx : 0 ≤ x) (h : P → Q ∨ R) :
    (if P then x else 0) ≤ (if Q then x else 0) + (if R then x else 0) := by
  by_cases hp : P
  · rw [ite_eq_left hp]
    rcases h hp with hq | hr
    · rw [ite_eq_left hq]
      exact le_add_of_nonneg_right (ite_nonneg hx le_rfl)
    · rw [ite_eq_left hr]
      exact le_add_of_nonneg_left (ite_nonneg hx le_rfl)
  · rw [ite_eq_right hp]
    exact add_nonneg (ite_nonneg hx le_rfl) (ite_nonneg hx le_rfl)

private lemma event_union {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (G : EdgeGraph V E) (P Q R : CurrentConfig E → CurrentConfig E → Prop)
    (Z : ℝ) (hZ : 0 ≤ Z) (h : ∀ n m, P n m → Q n m ∨ R n m) :
    G.twoCurrentEventWeight ∅ P / Z ≤
      G.twoCurrentEventWeight ∅ Q / Z + G.twoCurrentEventWeight ∅ R / Z := by
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hZ
  unfold EdgeGraph.twoCurrentEventWeight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  refine indicator_union (mul_nonneg (G.currWeight_nonneg _ n) (G.currWeight_nonneg _ m)) ?_
  rintro ⟨hn, hm, hp⟩
  exact (h n m hp).imp (fun hq => ⟨hn, hm, hq⟩) (fun hr => ⟨hn, hm, hr⟩)

/-- A union bound at the level of individual current pairs. -/
lemma vacuumHit_le_add {D T S : Finset Site} (z : Site) (h : D ⊆ T ∪ S) :
    s.vacuumHit z D ≤ s.vacuumHit z T + s.vacuumHit z S := by
  unfold vacuumHit
  dsimp only
  refine event_union _ _ _ _ _ (mul_nonneg (by positivity) (sq_nonneg _)) ?_
  rintro n m ⟨v, w, hv, hw, hc⟩
  rcases Finset.mem_union.mp (h hw) with ht | ht
  · exact Or.inl ⟨v, w, hv, ht, hc⟩
  · exact Or.inr ⟨v, w, hv, ht, hc⟩

/-- Energy in the finite box, with the same convention as `lowAt`. -/
def probEnergy (π : Site → ℝ) : ℝ :=
  s.F.pairMeasure (fun w => π w.val) (fun w => π w.val)

def ProbOn (T : Finset Site) (π : Site → ℝ) : Prop :=
  (∀ z, 0 ≤ π z) ∧ (∀ z, z ∉ T → π z = 0) ∧ (∑ z ∈ T, π z = 1)

/-- Ordered, Appendix A, with its zero convention for an empty target. -/
def Equilibrium (T : Finset Site) (cap : ℝ) (μ : Site → ℝ) : Prop :=
  (T = ∅ ∧ cap = 0 ∧ μ = 0) ∨
    ∃ π, ProbOn T π ∧ (∀ π', ProbOn T π' → s.probEnergy π ≤ s.probEnergy π') ∧
      cap = (s.probEnergy π)⁻¹ ∧ μ = fun z => cap * π z

/-- The potential at vertices of the box, extended by zero elsewhere. -/
def potential (μ : Site → ℝ) (z : Site) : ℝ :=
  if hz : z ∈ cube M then ∑ w : cube M, s.F.pair ⟨z, hz⟩ w * μ w.val else 0

/-- Ordered (2.4), coincident marks in this free box. The exit event
is a connection to the vertices of the box outside the closed cube. -/
def OrderedExcursion (N : ℕ) (C : ℝ) : Prop :=
  ∀ z ∈ cube M, ∀ d : ℕ, 1 ≤ d → d ≤ N / 2 →
    s.vacuumHit z (cube M \ closedCube z d) ≤ C * ordA d

/-- Ordered A.1(3), in the units of Ordered, on every admissible translate.
The target truncation in the first inequality is still relative to the viewer.
The second inequality uses the energy of the entire test set. -/
def OrderedPotential (N : ℕ) (C c₀ : ℝ) : Prop :=
  0 < c₀ ∧ ∀ y, AdmissibleAt s.β N M y →
    ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ N / 1000 →
    ∀ T : Finset Site, T ⊆ closedCube y (N / 1000) →
    ∀ cap μ, s.Equilibrium T cap μ →
    ∀ E : Finset Site, E ⊆ closedCube y (N / 1000) →
      (∑ z ∈ E.filter (fun z => s.potential μ z < c₀),
        s.vacuumHit z (T ∩ closedCube z ℓ)) ≤ C * ordB ℓ * cap ∧
      ((E.filter (fun z => c₀ ≤ s.potential μ z)).card : ℝ) ≤
        C * Real.sqrt (s.energy E * cap)

private lemma exists_minimizer (T : Finset Site) (hT : T.Nonempty) :
    ∃ π, ProbOn T π ∧ ∀ π', ProbOn T π' → s.probEnergy π ≤ s.probEnergy π' := by
  let box := Set.univ.pi fun z : Site => Set.Icc (0 : ℝ) (if z ∈ T then 1 else 0)
  let simplex := box ∩ {π : Site → ℝ | ∑ z ∈ T, π z = 1}
  have hmem (π : Site → ℝ) : π ∈ simplex ↔ ProbOn T π := by
    constructor
    · rintro ⟨hb, hsum⟩
      refine ⟨fun z => (hb z (Set.mem_univ _)).1, fun z hz => ?_, hsum⟩
      have h := hb z (Set.mem_univ _)
      exact le_antisymm (by simpa only [ite_eq_right hz] using h.2) h.1
    · rintro ⟨hn, hs, ht⟩
      refine ⟨fun z _ => ⟨hn z, ?_⟩, ht⟩
      by_cases hz : z ∈ T
      · rw [ite_eq_left hz, ← ht]
        exact Finset.single_le_sum (fun w _ => hn w) hz
      · rw [ite_eq_right hz, hs z hz]
  have hcomp : IsCompact simplex := by
    refine (isCompact_univ_pi fun _ : Site => isCompact_Icc).inter_right ?_
    exact isClosed_singleton.preimage (continuous_finsetSum _ fun z _ => continuous_apply z)
  obtain ⟨w, hw⟩ := hT
  have hne : simplex.Nonempty := by
    refine ⟨fun z => if z = w then 1 else 0, (hmem _).mpr ⟨?_, ?_, ?_⟩⟩
    · intro z
      exact ite_nonneg zero_le_one le_rfl
    · intro z hz
      exact ite_eq_right (fun he : z = w => hz (he.symm ▸ hw))
    · simp [hw]
  have hcont : Continuous s.probEnergy :=
    continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ =>
      ((continuous_apply u.val).mul (continuous_apply v.val)).mul continuous_const
  obtain ⟨π, hπ, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  exact ⟨π, (hmem _).mp hπ, fun π' hπ' => hmin ((hmem _).mpr hπ')⟩

lemma equilibrium_of_lowAt {R : ℕ} {ε : ℝ} {D : Finset Site} {j : Band k K}
    (hA : 0 < criticalA (s.radius j)) (he : 0 < ε) (hlow : s.lowAt R ε D j) :
    ∃ cap μ, s.Equilibrium (s.localSet R D j) cap μ ∧
      0 ≤ cap ∧ cap ≤ ε / criticalA (s.radius j) := by
  rcases (s.localSet R D j).eq_empty_or_nonempty with ht | ht
  · exact ⟨0, 0, Or.inl ⟨ht, rfl, rfl⟩, le_rfl, by positivity⟩
  obtain ⟨π, hπ, hmin⟩ := s.exists_minimizer _ ht
  have hE : criticalA (s.radius j) / ε ≤ s.probEnergy π := hlow π hπ.1 hπ.2.1 hπ.2.2
  have hpos := div_pos hA he
  refine ⟨_, _, Or.inr ⟨π, hπ, hmin, rfl, rfl⟩, (inv_pos.mpr (hpos.trans_le hE)).le, ?_⟩
  simpa only [one_div, inv_div] using one_div_le_one_div_of_le hpos hE

/-! ### Geometry and choice of constants -/

private lemma cube_move {y z w : Site} {d r m : ℕ} (hz : z ∈ closedCube y r)
    (hw : w ∈ closedCube z d) (h : r + d ≤ m) : w ∈ closedCube y m := by
  simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hz hw ⊢
  intro i
  specialize hz i
  specialize hw i
  omega

private lemma cube_reverse {y z : Site} {r : ℕ} (hz : z ∈ closedCube y r) :
    y ∈ closedCube z r := by
  simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hz ⊢
  intro i
  specialize hz i
  omega

private lemma cube_mono {y : Site} {r m : ℕ} (h : r ≤ m) :
    closedCube y r ⊆ closedCube y m := by
  intro z hz
  simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hz ⊢
  intro i
  specialize hz i
  omega

private lemma band_card_le {y : Site} {v : ℕ} (hv : 1 ≤ v)
    {S : Finset Site} (hS : S ⊆ bandSet y v) :
    (S.card : ℝ) ≤ 2197 * (v : ℝ) ^ 3 := by
  have hsub : S ⊆ closedCube y (6 * v) := fun _ hz => (Finset.mem_sdiff.mp (hS hz)).1
  have hcard (r : ℕ) : (closedCube y r).card = (2 * r + 1) ^ 3 := by
    unfold closedCube
    rw [Fintype.card_piFinset]
    have h (i : Fin 3) : (Finset.Icc (y i - (r : ℤ)) (y i + (r : ℤ))).card =
        2 * r + 1 := by rw [Int.card_Icc]; omega
    simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hm : S.card ≤ (13 * v) ^ 3 := by
    refine (Finset.card_le_card hsub).trans ?_
    rw [hcard]
    exact Nat.pow_le_pow_left (by omega) _
  have hr := Nat.cast_le (α := ℝ) |>.mpr hm
  push_cast at hr
  exact hr.trans_eq (by ring)

/-- Split the allowed expected low-viewer count equally between the
excursion and the local target. `c` is the lower critical ratio constant. -/
structure ViewerBudget (R : ℕ) (ε a H C c : ℝ) : Prop where
  radius : 7 ≤ R
  pos : 0 < ε
  volume : 0 < a
  far : 32 * 2197 * 27 * C ≤ ((R - 6 : ℕ) : ℝ) * (a * c)
  localCost : ε * (32 * 729 * C * ((R + 20 : ℕ) : ℝ) ^ 3) ≤ a * c ^ 2
  high : 4 * C ^ 2 * H * ε ≤ a

theorem exists_viewerBudget {a H C c : ℝ}
    (ha : 0 < a) (hH : 0 < H) (hC : 0 < C) (hc : 0 < c) :
    ∃ R : ℕ, ∃ ε : ℝ, 3000 ≤ R ∧ ViewerBudget R ε a H C c := by
  obtain ⟨d, hmax⟩ := exists_nat_gt (max 3000 (32 * 2197 * 27 * C / (a * c)))
  have hd : 32 * 2197 * 27 * C / (a * c) < (d : ℝ) := (max_lt_iff.mp hmax).2
  have hdmin : 3000 < d := by exact_mod_cast (max_lt_iff.mp hmax).1
  have hd0 : 0 < (d : ℝ) := lt_trans (by positivity) hd
  have hd1 : 0 < d := Nat.cast_pos.mp hd0
  let R := d + 6
  let L := 32 * 729 * C * ((R + 20 : ℕ) : ℝ) ^ 3
  have hL : 0 < L := by unfold L; positivity
  let ε := min (a * c ^ 2 / L) (a / (4 * C ^ 2 * H))
  refine ⟨R, ε, by unfold R; omega, ?_, ?_, ha, ?_, ?_, ?_⟩
  · unfold R
    omega
  · unfold ε
    positivity
  · simpa only [R, Nat.add_sub_cancel] using ((div_lt_iff₀ (mul_pos ha hc)).mp hd).le
  · exact (le_div_iff₀ hL).mp (min_le_left _ _)
  · rw [mul_comm _ ε]
    exact (le_div_iff₀ (by positivity : 0 < 4 * C ^ 2 * H)).mp (min_le_right _ _)

/-- Only the linear part of the lower ratio bound is needed. -/
private lemma critical_multiple {p c : ℝ} (hp : 1 < p) (hc : 0 < c)
    (hA : ∀ r : ℕ, 0 < criticalA r)
    (hratio : ∀ u v : ℕ, 1 ≤ u → u ≤ v →
      c * ((v : ℝ) / (u : ℝ)) ^ p ≤ criticalA u / criticalA v)
    (v t : ℕ) (hv : 1 ≤ v) (ht : 1 ≤ t) :
    c * (t : ℝ) * criticalA (t * v) ≤ criticalA v := by
  have hv' : 0 < (v : ℝ) := Nat.cast_pos.mpr hv
  have ht' : 1 ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
  have hr := hratio v (t * v) hv (Nat.le_mul_of_pos_left v ht)
  rw [Nat.cast_mul, mul_div_cancel_right₀ _ hv'.ne'] at hr
  have hpow : (t : ℝ) ≤ (t : ℝ) ^ p := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht' hp.le
  exact (le_div_iff₀ (hA _)).mp ((mul_le_mul_of_nonneg_left hpow hc.le).trans hr)

private lemma far_cost {R v : ℕ} {ε a H C c : ℝ} (h : ViewerBudget R ε a H C c)
    (hA : ∀ r : ℕ, 0 < criticalA r) (hC : 0 < C) (hv : 1 ≤ v)
    (hdecay : ∀ t : ℕ, 1 ≤ t → c * (t : ℝ) * criticalA (t * v) ≤ criticalA v)
    {y : Site} {S : Finset Site} (hS : S ⊆ bandSet y v) :
    (S.card : ℝ) * (C * ordA ((R - 6) * v)) ≤ a * ((v : ℝ) ^ 3 * criticalA v) / 32 := by
  let t := R - 6
  have ht : 1 ≤ t := Nat.sub_pos_of_lt h.radius
  have hd : 1 ≤ t * v := Nat.mul_pos ht hv
  have ha := h.volume
  have hAd := hA (t * v)
  obtain ⟨hl, hu⟩ := ordA_bounds hd hAd
  have ho : 0 < ordA (t * v) := lt_of_lt_of_le (by positivity) hl
  calc
    _ ≤ (2197 * (v : ℝ) ^ 3) * (C * (27 * criticalA (t * v))) :=
      mul_le_mul (band_card_le hv hS) (mul_le_mul_of_nonneg_left hu hC.le)
        (mul_nonneg hC.le ho.le) (by positivity)
    _ = (32 * 2197 * 27 * C) * ((v : ℝ) ^ 3 * criticalA (t * v)) / 32 := by ring
    _ ≤ ((t : ℝ) * (a * c)) * ((v : ℝ) ^ 3 * criticalA (t * v)) / 32 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h.far (by positivity))
        (by norm_num)
    _ = a * ((v : ℝ) ^ 3 * (c * (t : ℝ) * criticalA (t * v))) / 32 := by ring
    _ ≤ _ := by
      have := hdecay t ht
      gcongr

private lemma local_cost {R v : ℕ} {ε a H C c cap : ℝ} (h : ViewerBudget R ε a H C c)
    (hA : ∀ r : ℕ, 0 < criticalA r) (hc : 0 < c) (hC : 0 < C) (hv : 1 ≤ v)
    (hdecay : ∀ t : ℕ, 1 ≤ t → c * (t : ℝ) * criticalA (t * v) ≤ criticalA v)
    (hcap : 0 ≤ cap) (hce : cap ≤ ε / criticalA v) :
    C * ordB ((R + 20) * v) * cap ≤ a * ((v : ℝ) ^ 3 * criticalA v) / 32 := by
  let t := R + 20
  have ht : 1 ≤ t := by unfold t; omega
  have hm : 1 ≤ t * v := Nat.mul_pos ht hv
  have hAv := hA v
  have hAm := hA (t * v)
  have hε := h.pos
  have ham : criticalA (t * v) ≤ criticalA v / c := by
    apply (le_div_iff₀ hc).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hc.le (Nat.one_le_cast.mpr ht)) hAm.le).trans (hdecay _ ht)
  calc
    _ ≤ C * (729 * (((t * v : ℕ) : ℝ) ^ 3 * criticalA (t * v) ^ 2)) * (ε / criticalA v) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (ordB_bounds hm hAm).2 hC.le)
        hce hcap (by positivity)
    _ ≤ C * (729 * (((t * v : ℕ) : ℝ) ^ 3 * (criticalA v / c) ^ 2)) * (ε / criticalA v) := by
      gcongr
    _ = (ε * (32 * 729 * C * (t : ℝ) ^ 3)) *
        (((v : ℝ) ^ 3 * criticalA v) / (32 * c ^ 2)) := by
      rw [Nat.cast_mul]
      field_simp
    _ ≤ (a * c ^ 2) * (((v : ℝ) ^ 3 * criticalA v) / (32 * c ^ 2)) :=
      mul_le_mul_of_nonneg_right h.localCost (by positivity)
    _ = _ := by field_simp

private lemma energy_nonnegative (S : Finset Site) : 0 ≤ s.energy S := by
  unfold energy
  dsimp only
  unfold FiniteGraph.pairMeasure
  refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ => ?_
  refine mul_nonneg (mul_nonneg (ite_nonneg zero_le_one le_rfl)
    (ite_nonneg zero_le_one le_rfl)) ?_
  unfold FiniteGraph.pair FiniteGraph.expect
  have heq : (fun σ : cube M → Bool => spin (σ u) * spin (σ w)) =
      spinProd (Pi.single u 1 + Pi.single w 1) := by
    funext σ
    rw [spinProd_add, spinProd_single, spinProd_single]
  rw [heq]
  exact gibbsMean_spinProd_nonneg s.F.J s.F.nonneg _ (fun _ => le_rfl) _

/-! ### Transfer for a single viewer and a full band -/

/-- A hit close to the viewer is inside the retained target. The entire
retained target lies in the larger cube used in the potential inequality. -/
private lemma target_cover {R v : ℕ} {D : Finset Site} {z y : Site}
    (hD : D ⊆ cube M) (hz : z ∈ closedCube y (6 * v)) (hR : 7 ≤ R) :
    D ⊆ ((D ∩ closedCube y (R * v)) ∩ closedCube z ((R + 20) * v)) ∪
      (cube M \ closedCube z ((R - 6) * v)) := by
  have he : 6 * v + (R - 6) * v ≤ R * v := by
    rw [← Nat.add_mul, Nat.add_sub_of_le (show 6 ≤ R by omega)]
  have hi : 6 * v + R * v ≤ (R + 20) * v := by
    rw [Nat.add_mul]
    omega
  intro w hw
  apply Finset.mem_union.mpr
  by_cases hnear : w ∈ closedCube z ((R - 6) * v)
  · have hy := cube_move hz hnear he
    exact Or.inl (Finset.mem_inter.mpr
      ⟨Finset.mem_inter.mpr ⟨hw, hy⟩, cube_move (cube_reverse hz) hy hi⟩)
  · exact Or.inr (Finset.mem_sdiff.mpr ⟨hD hw, hnear⟩)

private lemma joint_viewer {N R : ℕ} {C : ℝ} (hhit : s.ConditionalHit)
    (hexc : s.OrderedExcursion N C) {D : Finset Site} (hD : D ∈ (cube M).powerset)
    {j : Band k K} (hv : 1 ≤ s.radius j) (hR : 7 ≤ R)
    (hrange : (R + 20) * s.radius j ≤ N / 1000)
    {z : Site} (hz : z ∈ s.band j) (hzM : z ∈ cube M) :
    (∑ C' ∈ (cube M).powerset, if z ∈ C' then s.joint D C' else 0) ≤
      s.P D * (s.vacuumHit z
        (s.localSet R D j ∩ closedCube z ((R + 20) * s.radius j)) +
        C * ordA ((R - 6) * s.radius j)) := by
  have hd : 1 ≤ (R - 6) * s.radius j := Nat.mul_pos (Nat.sub_pos_of_lt hR) hv
  have hdn : (R - 6) * s.radius j ≤ N / 2 := by
    refine (Nat.mul_le_mul_right _ (show R - 6 ≤ R + 20 by omega)).trans ?_
    omega
  have hz' : z ∈ closedCube (s.y j.1) (6 * s.radius j) := (Finset.mem_sdiff.mp hz).1
  apply (s.joint_le_hit hhit hD hzM).trans
  apply mul_le_mul_of_nonneg_left _ (singleCurrentCompWeight_nonneg _ _ _ _ _)
  exact (s.vacuumHit_le_add z (target_cover (Finset.mem_powerset.mp hD) hz' hR)).trans
    (add_le_add le_rfl (hexc z hzM _ hd hdn))

private lemma high_viewers {E S : Finset Site} (hS : S ⊆ E) {cap C c₀ : ℝ}
    {μ : Site → ℝ} (hcap : 0 ≤ cap)
    (h : ((S.filter (fun z => c₀ ≤ s.potential μ z)).card : ℝ) ≤
      C * Real.sqrt (s.energy S * cap)) :
    ((S ∩ E.filter (fun z => c₀ ≤ s.potential μ z)).card : ℝ) ^ 2 ≤
      C ^ 2 * s.energy S * cap := by
  have heq : S ∩ E.filter (fun z => c₀ ≤ s.potential μ z) =
      S.filter (fun z => c₀ ≤ s.potential μ z) := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun hz => ⟨hz.1, hz.2.2⟩, fun hz => ⟨hz.1, hS hz.1, hz.2⟩⟩
  rw [heq]
  refine (pow_le_pow_left₀ (by positivity) h 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (s.energy_nonnegative S) hcap), mul_assoc]

/-- The viewer premise of `Stack.transfer`, obtained from the single-site
restoration comparison and the two estimates of Ordered. This applies to
all first-current components, including those that miss the local cube. -/
theorem viewerTest_of_ordered {N R : ℕ} {a ε H C c c₀ p : ℝ}
    (hρ : 1 ≤ s.ρ) (hA : ∀ r : ℕ, 0 < criticalA r)
    (hp : 1 < p) (hc : 0 < c) (hC : 0 < C)
    (hratio : ∀ u v : ℕ, 1 ≤ u → u ≤ v →
      c * ((v : ℝ) / (u : ℝ)) ^ p ≤ criticalA u / criticalA v)
    (hbudget : ViewerBudget R ε a H C c)
    (hadm : ∀ i, AdmissibleAt s.β N M (s.y i))
    (hrange : ∀ j, (R + 20) * s.radius j ≤ N / 1000)
    (hhit : s.ConditionalHit) (hexc : s.OrderedExcursion N C)
    (hpot : s.OrderedPotential N C c₀) :
    ∀ D ∈ (cube M).powerset, ∀ j, s.lowAt R ε D j → s.ViewerTest j D a ε H := by
  intro D hD j hlow
  let v := s.radius j
  let y := s.y j.1
  let T := s.localSet R D j
  let m := (R + 20) * v
  have hv : 1 ≤ v := Nat.mul_pos (by positivity) hρ
  have hm : 1 ≤ m := Nat.mul_pos (by omega) hv
  have hscale : ∀ t : ℕ, 1 ≤ t → c * (t : ℝ) * criticalA (t * v) ≤ criticalA v :=
    fun t ht => critical_multiple hp hc hA hratio v t hv ht
  have hbulk : s.band j ⊆ closedCube y (N / 1000) := by
    have h6 : 6 * v ≤ N / 1000 :=
      (Nat.mul_le_mul_right v (show 6 ≤ R + 20 by omega)).trans (hrange j)
    exact fun _ hz => cube_mono h6 (Finset.mem_sdiff.mp hz).1
  have ht : T ⊆ closedCube y (N / 1000) := by
    have hR : R * v ≤ N / 1000 :=
      (Nat.mul_le_mul_right v (show R ≤ R + 20 by omega)).trans (hrange j)
    exact fun _ hz => cube_mono hR (Finset.mem_inter.mp hz).2
  have hbox : s.band j ⊆ cube M :=
    hbulk.trans ((cube_mono (show N / 1000 ≤ 2 * N by omega)).trans (hadm j.1).1)
  obtain ⟨cap, μ, heq, hcap, hce⟩ := s.equilibrium_of_lowAt (hA _) hbudget.pos hlow
  have hbounds := hpot.2 y (hadm j.1) m hm (hrange j) T ht cap μ heq
  let high := (s.band j).filter (fun z => c₀ ≤ s.potential μ z)
  let q := fun z => s.vacuumHit z (T ∩ closedCube z m)
  let b := C * ordA ((R - 6) * v)
  refine ⟨high, q, b, cap, C, hcap, hce, hbudget.high, ?_, ?_, ?_⟩
  · intro S hS
    exact s.high_viewers hS hcap (hbounds S (hS.trans hbulk)).2
  · intro z hz
    have hz' := (Finset.mem_sdiff.mp hz).1
    exact s.joint_viewer hhit hexc hD hv hbudget.radius (hrange j) hz' (hbox hz')
  · have hlowset : s.band j \ high = (s.band j).filter (fun z => s.potential μ z < c₀) := by
      ext z
      simp only [high, Finset.mem_sdiff, Finset.mem_filter, not_and, not_le]
      exact ⟨fun h => ⟨h.1, h.2 h.1⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩
    have hlocal : (∑ z ∈ s.band j \ high, q z) ≤ a * s.U j / 32 := by
      rw [hlowset]
      exact (hbounds _ hbulk).1.trans (local_cost hbudget hA hc hC hv hscale hcap hce)
    have hfar : ((s.band j \ high).card : ℝ) * b ≤ a * s.U j / 32 :=
      far_cost hbudget hA hC hv hscale (y := y) (fun _ hz => (Finset.mem_sdiff.mp hz).1)
    exact (add_le_add hlocal hfar).trans_eq (by ring)

/-- The scale choices precede the choice of box, coupling, marks and
number of bands. The window supplies both bulk inclusion and admissibility. -/
theorem exists_viewer_parameters {Δ E a H C : ℝ} (h : CriticalTheoryInputs Δ E)
    (ha : 0 < a) (hH : 0 < H) (hC : 0 < C) :
    ∃ (R : ℕ) (ε : ℝ), 3000 ≤ R ∧ 0 < ε ∧
      ∀ {M k K N r : ℕ} {η c₀ : ℝ} {s : Stack M k K},
        s.Window N r R η → s.ConditionalHit → s.OrderedExcursion N C →
        s.OrderedPotential N C c₀ →
        ∀ D ∈ (cube M).powerset, ∀ j, s.lowAt R ε D j → s.ViewerTest j D a ε H := by
  obtain ⟨p, hp, hp'⟩ := exists_between (show 1 < 2 * Δ by linarith only [h.delta_gt])
  obtain ⟨q, hq, hq'⟩ := exists_between (show 2 * Δ < 3 / 2 by linarith only [h.delta_lt])
  obtain ⟨c, _, hc, _, _, hratio⟩ := h.critical_pair_bounds p q hp hp' hq hq'
  obtain ⟨R, ε, hR, hb⟩ := exists_viewerBudget ha hH hC hc
  refine ⟨R, ε, hR, hb.pos, ?_⟩
  intro M k K N r η c₀ s hw hhit hexc hpot
  refine s.viewerTest_of_ordered hw.mark_pos h.criticalA_pos hp hc hC
    (fun u v hu huv => (hratio u v hu huv).1) hb hw.adm ?_ hhit hexc hpot
  intro j
  have hfit := hw.fit j
  have hbulk := hw.bulk
  refine (Nat.mul_le_mul_right (s.radius j) (show R + 20 ≤ R + 500 by omega)).trans ?_
  omega

end Stack
end
end IsingOrderedGap.AppBB10
