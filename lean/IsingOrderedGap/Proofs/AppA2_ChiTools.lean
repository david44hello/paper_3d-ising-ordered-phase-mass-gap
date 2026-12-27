-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.AppA2_OrderPropA14

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators ENNReal

namespace IsingOrderedGap

namespace AppA2OrderPropA14

lemma continuous_and_bounded_of_dependsOn_finset (S : Finset Site)
    (F : (Site → Bool) → ℝ)
    (hdep : ∀ τ₁ τ₂ : Site → Bool, (∀ x ∈ S, τ₁ x = τ₂ x) → F τ₁ = F τ₂) :
    Continuous F ∧ ∃ M_F : ℝ, 0 ≤ M_F ∧ ∀ σ : Site → Bool, |F σ| ≤ M_F := by
  have hcont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro σ
    have hopen : IsOpen {τ : Site → Bool | ∀ x ∈ S, τ x = σ x} := by
      have hEq : {τ : Site → Bool | ∀ x ∈ S, τ x = σ x} =
          ⋂ x ∈ S, (fun τ : Site → Bool => τ x) ⁻¹' {σ x} := by ext τ; simp
      rw [hEq]
      exact isOpen_biInter_finset fun x _ => (isOpen_discrete {σ x}).preimage (continuous_apply x)
    have hmem : σ ∈ {τ : Site → Bool | ∀ x ∈ S, τ x = σ x} := fun _ _ => rfl
    have hconst : (fun _ : Site → Bool => F σ) =ᶠ[𝓝 σ] F :=
      Filter.eventually_of_mem (hopen.mem_nhds hmem) fun τ hτ => (hdep τ σ hτ).symm
    exact continuousAt_const.congr hconst
  let M_F : ℝ := ∑ α : S → Bool, |F (extend S α)|
  refine ⟨hcont, M_F, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun σ => ?_⟩
  let α₀ : S → Bool := fun x => σ x.1
  rw [hdep σ (extend S α₀) fun x hx => by simp [extend, hx, α₀]]
  exact Finset.single_le_sum (f := fun α : S → Bool => |F (extend S α)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ α₀)

lemma closedCube_neighbours_subset (z : Site) (u : ℕ) {x : Site}
    (hx : x ∈ closedCube z u) :
    neighbours x ⊆ closedCube z (u + 1) := by
  intro y hy
  have hadj := (AppA1Local261GProof.mem_neighbours_iff_adjacent x y).mp hy
  exact AppA1Local261GProof.adjacent_mem_closedCube_of_pred (by omega) (by simpa using hx) hadj

lemma supDist_triangle (x y z : Site) :
    supDist x z ≤ supDist x y + supDist y z := by
  unfold supDist supNorm
  refine Finset.sup_le fun i _ => ?_
  have h1 : ((x - y) i).natAbs ≤ supDist x y :=
    Finset.le_sup (f := fun j : Fin 3 => ((x - y) j).natAbs) (Finset.mem_univ i)
  have h2 : ((y - z) i).natAbs ≤ supDist y z :=
    Finset.le_sup (f := fun j : Fin 3 => ((y - z) j).natAbs) (Finset.mem_univ i)
  have heq : (x - z) i = (x - y) i + (y - z) i := by simp
  rw [heq]
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add h1 h2)


lemma supDist_symm (x y : Site) : supDist x y = supDist y x := by
  unfold supDist supNorm
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_)
  · have : (x - y) i = -((y - x) i) := by simp
    rw [this, Int.natAbs_neg]
    exact Finset.le_sup (f := fun j : Fin 3 => ((y - x) j).natAbs) (Finset.mem_univ i)
  · have : (y - x) i = -((x - y) i) := by simp
    rw [this, Int.natAbs_neg]
    exact Finset.le_sup (f := fun j : Fin 3 => ((x - y) j).natAbs) (Finset.mem_univ i)

/-! ### 6. Shared Helpers for Propositions A.13 (`order:chi`) and A.14 (`order:cut`) -/

/-- Four-variable AM-GM inequality `x * y * z * w ≤ (1 / 4) * (x ^ 4 + y ^ 4 + z ^ 4 + w ^ 4)`
(used for the `(4, 4, 4, 4)` Hölder step in Proposition A.13). -/
private lemma mul_four_le_quarter_sum_pow_four (x y z w : ℝ) :
    x * y * z * w ≤ (1 / 4 : ℝ) * (x ^ 4 + y ^ 4 + z ^ 4 + w ^ 4) := by
  have h1 : 2 * (x * y) ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (x - y)]
  have h2 : 2 * (z * w) ≤ z ^ 2 + w ^ 2 := by nlinarith [sq_nonneg (z - w)]
  have h3 : 2 * ((x * y) * (z * w)) ≤ (x * y) ^ 2 + (z * w) ^ 2 := by
    nlinarith [sq_nonneg (x * y - z * w)]
  have h4 : 2 * (x * y) ^ 2 ≤ x ^ 4 + y ^ 4 := by nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]
  have h5 : 2 * (z * w) ^ 2 ≤ z ^ 4 + w ^ 4 := by nlinarith [sq_nonneg (z ^ 2 - w ^ 2)]
  linarith

/-- Normalized 4-factor expectation bound via 4-term AM-GM: for `N₁, N₂, N₃, N₄ > 0` and any
values `a, b, c, d : ℝ`,
`|a * b * c * d| ≤ (N₁ * N₂ * N₃ * N₄) * (1 / 4) * (a^4 / N₁^4 + b^4 / N₂^4 + c^4 / N₃^4 + d^4 / N₄^4)`. -/
lemma abs_mul_four_le_normalized {N₁ N₂ N₃ N₄ : ℝ}
    (h1 : 0 < N₁) (h2 : 0 < N₂) (h3 : 0 < N₃) (h4 : 0 < N₄) (a b c d : ℝ) :
    |a * b * c * d| ≤
      (N₁ * N₂ * N₃ * N₄) * (1 / 4 : ℝ) *
        (a ^ 4 / N₁ ^ 4 + b ^ 4 / N₂ ^ 4 + c ^ 4 / N₃ ^ 4 + d ^ 4 / N₄ ^ 4) := by
  have habs : |a * b * c * d| = |a| * |b| * |c| * |d| := by
    rw [abs_mul, abs_mul, abs_mul]
  have hprod : |a| * |b| * |c| * |d| =
      (N₁ * N₂ * N₃ * N₄) * ((|a| / N₁) * (|b| / N₂) * (|c| / N₃) * (|d| / N₄)) := by
    field_simp [h1.ne', h2.ne', h3.ne', h4.ne']
  have hpow4_abs : ∀ u : ℝ, |u| ^ 4 = u ^ 4 := fun u => by
    have : |u| ^ 4 = (|u| ^ 2) ^ 2 := by ring
    rw [this, sq_abs]; ring
  rw [habs, hprod]
  refine (mul_le_mul_of_nonneg_left
    (mul_four_le_quarter_sum_pow_four (|a| / N₁) (|b| / N₂) (|c| / N₃) (|d| / N₄))
    (by positivity)).trans_eq ?_
  simp only [div_pow, hpow4_abs]
  ring

/-- Center `(2 * r + 1) • k` of unit cube `k : Site` in the disjoint `(2 * r + 1)`-spaced lattice partition. -/
def unitCubeCenter (r : ℕ) (k : Site) : Site :=
  fun d => (2 * (r : ℤ) + 1) * k d

/-- Unit cube `closedCube ((2 * r + 1) • k) r` in the disjoint lattice partition. -/
def unitCubeCell (r : ℕ) (k : Site) : Finset Site :=
  closedCube (unitCubeCenter r k) r

lemma unitCubeCell_partition (r R : ℕ) :
    (∀ k : Site, (unitCubeCell r k).card = (2 * r + 1) ^ 3) ∧
    (∀ k₁ k₂ : Site, k₁ ≠ k₂ → Disjoint (unitCubeCell r k₁) (unitCubeCell r k₂)) ∧
    (let M_g : ℕ := R / (2 * r + 1) + 1
     closedCube 0 R ⊆ (cube M_g).biUnion (unitCubeCell r)) := by
  refine ⟨fun k => card_closedCube_eq _ r, ?_, ?_⟩
  · intro k₁ k₂ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
    have hex : ∃ d : Fin 3, k₁ d ≠ k₂ d := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨d, hd⟩ := hex
    simp only [unitCubeCell, closedCube, Fintype.mem_piFinset, Finset.mem_Icc,
      unitCubeCenter] at hx₁ hx₂
    have h1 := hx₁ d
    have h2 := hx₂ d
    rcases lt_or_gt_of_ne hd with hlt | hgt
    · have hle : k₁ d + 1 ≤ k₂ d := hlt
      have hm := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℤ) ≤ 2 * (r : ℤ) + 1)
      linarith
    · have hle : k₂ d + 1 ≤ k₁ d := hgt
      have hm := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℤ) ≤ 2 * (r : ℤ) + 1)
      linarith
  · intro M_g a ha
    simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at ha
    let m_z : ℤ := 2 * (r : ℤ) + 1
    have hm_pos : 0 < m_z := by dsimp [m_z]; omega
    let k : Site := fun d => (a d + (r : ℤ)) / m_z
    have hdiv_R : (R : ℤ) < m_z * (M_g : ℤ) := by
      have h1 : R < (2 * r + 1) * M_g := by
        dsimp [M_g]
        have := Nat.div_add_mod R (2 * r + 1)
        have := Nat.mod_lt R (by omega : 0 < 2 * r + 1)
        nlinarith
      have h2 : ((R : ℕ) : ℤ) < (((2 * r + 1) * M_g : ℕ) : ℤ) := Int.ofNat_lt.mpr h1
      push_cast at h2
      dsimp [m_z]; linarith
    have hk_in : k ∈ cube M_g := by
      simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc]
      intro d
      have had := ha d
      simp only [Pi.zero_apply, zero_sub, zero_add] at had
      have hrz : (0 : ℤ) ≤ r := Int.natCast_nonneg _
      have hediv := Int.mul_ediv_add_emod (a d + (r : ℤ)) m_z
      have hmod0 := Int.emod_nonneg (a d + (r : ℤ)) hm_pos.ne'
      have hmod1 := Int.emod_lt_of_pos (a d + (r : ℤ)) hm_pos
      dsimp [k]
      constructor
      · have hlb : -(m_z * ((M_g : ℤ) + 1)) < m_z * ((a d + (r : ℤ)) / m_z) := by
          dsimp [m_z] at hediv hmod0 hmod1 hdiv_R ⊢; linarith
        have hlt : -((M_g : ℤ) + 1) < (a d + (r : ℤ)) / m_z := by
          by_contra hge; push Not at hge
          have hm := mul_le_mul_of_nonneg_left hge hm_pos.le
          linarith
        omega
      · have hub : m_z * ((a d + (r : ℤ)) / m_z) < m_z * ((M_g : ℤ) + 1) := by
          dsimp [m_z] at hediv hmod0 hmod1 hdiv_R ⊢; linarith
        have hlt : (a d + (r : ℤ)) / m_z < (M_g : ℤ) + 1 := by
          by_contra hge; push Not at hge
          have hm := mul_le_mul_of_nonneg_left hge hm_pos.le
          linarith
        omega
    have ha_cell : a ∈ unitCubeCell r k := by
      simp only [unitCubeCell, closedCube, Fintype.mem_piFinset, Finset.mem_Icc,
        unitCubeCenter, k]
      intro d
      have hediv := Int.mul_ediv_add_emod (a d + (r : ℤ)) m_z
      have hmod0 := Int.emod_nonneg (a d + (r : ℤ)) hm_pos.ne'
      have hmod1 := Int.emod_lt_of_pos (a d + (r : ℤ)) hm_pos
      dsimp [m_z] at hediv hmod0 hmod1 ⊢
      omega
    exact Finset.mem_biUnion.mpr ⟨k, hk_in, ha_cell⟩

/-- PairDeleted symmetry `F.pairDeleted D u w = F.pairDeleted D w u`. -/
private lemma pairDeleted_comm {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (D : Finset V) (u w : V) :
    F.pairDeleted D u w = F.pairDeleted D w u := by
  unfold FiniteGraph.pairDeleted
  by_cases hD : u ∈ D ∨ w ∈ D
  · have hD' : w ∈ D ∨ u ∈ D := hD.symm
    simp [hD, hD']
  · have hD' : ¬ (w ∈ D ∨ u ∈ D) := fun h => hD h.symm
    simp only [hD, hD', ↓reduceIte]
    unfold FiniteGraph.pair FiniteGraph.expect
    congr 1; funext σ; exact mul_comm _ _

/-- For distinct vertices `u ≠ w`, `(F.deleteVertices D).pair u w = F.pairDeleted D u w`
(when `u ∈ D` or `w ∈ D`, that vertex is isolated with zero external field, so the pair mean is `0`). -/
lemma deleteVertices_pair_eq_pairDeleted_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (D : Finset V) {u w : V} (hne : u ≠ w) :
    (F.deleteVertices D).pair u w = F.pairDeleted D u w := by
  unfold FiniteGraph.pairDeleted
  by_cases hD : u ∈ D ∨ w ∈ D
  · simp only [hD, ↓reduceIte]
    let J' := F.deleteVertices D
    have hiso : ∀ (v₀ : V), v₀ ∈ D → ∀ q : V, J'.J v₀ q = 0 ∧ J'.J q v₀ = 0 := by
      intro v₀ hv₀ q
      simp [J', FiniteGraph.deleteVertices, hv₀]
    -- Pick the isolated endpoint `v₀ ∈ {u, w} ∩ D` and flip `σ v₀`:
    have hzero_of_mem : ∀ (v₀ v₁ : V), v₀ ∈ D → v₀ ≠ v₁ →
        ∑ σ : V → Bool, weight J'.J (fun _ => 0) σ * (spin (σ v₀) * spin (σ v₁)) = 0 := by
      intro v₀ v₁ hv₀ hne01
      let flip0 : (V → Bool) → (V → Bool) := fun σ q => if q = v₀ then !σ q else σ q
      have hinv : Function.Involutive flip0 := fun σ => by
        funext q; dsimp [flip0]; split_ifs <;> simp
      have hw_eq : ∀ σ : V → Bool, weight J'.J (fun _ => 0) (flip0 σ) = weight J'.J (fun _ => 0) σ := by
        intro σ
        rw [weight, weight]
        congr 1; unfold interaction
        simp only [zero_mul, Finset.sum_const_zero, add_zero]
        congr 1
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        by_cases ha : a = v₀
        · subst ha; simp only [(hiso a hv₀ b).1, zero_mul]
        · by_cases hb : b = v₀
          · subst hb; simp only [(hiso b hv₀ a).2, zero_mul]
          · dsimp [flip0]; rw [if_neg ha, if_neg hb]
      have hsum_neg :
          (∑ σ : V → Bool, weight J'.J (fun _ => 0) σ * (spin (σ v₀) * spin (σ v₁))) =
          -(∑ σ : V → Bool, weight J'.J (fun _ => 0) σ * (spin (σ v₀) * spin (σ v₁))) := by
        conv_lhs => rw [← Equiv.sum_comp hinv.toPerm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun σ _ => ?_
        change weight J'.J (fun _ => 0) (flip0 σ) * (spin (flip0 σ v₀) * spin (flip0 σ v₁)) = _
        rw [hw_eq σ]
        dsimp [flip0]
        rw [if_pos rfl, if_neg hne01.symm, spin_not]
        ring
      linarith
    unfold FiniteGraph.pair FiniteGraph.expect gibbsMean
    refine div_eq_zero_iff.mpr (Or.inl ?_)
    rcases hD with hu | hw
    · exact hzero_of_mem u w hu hne
    · have hcomm : (∑ σ : V → Bool, weight J'.J (fun _ => 0) σ * (spin (σ u) * spin (σ w))) =
          ∑ σ : V → Bool, weight J'.J (fun _ => 0) σ * (spin (σ w) * spin (σ u)) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [hcomm]
      exact hzero_of_mem w u hw hne.symm
  · simp [hD]

set_option maxHeartbeats 650000 in
/-- **Infinite-volume plus-state 4th-moment bound (via `plusBoxGhostGraph` + Newman/GHS 4th moment):**
For any finite set `S : Finset Site` and nonnegative weights `φ : Site → ℝ` on `S`,
`plusExpect β ((∑ x ∈ S, φ x * σ_x)^4) ≤ 48 * exp(1/2) * (plusExpect β ((∑ x ∈ S, φ x * σ_x)^2))^2`
and `plusExpect β ((∑ x ∈ S, φ x * σ_x)^2) = (∑ x ∈ S, φ x)^2 * spontMag β ^ 2 + ∑ x ∈ S, ∑ y ∈ S, φ x * φ y * truncPair β x y`. -/
lemma plusState_fourth_moment_le_sq_second {β : ℝ} (hβ : 0 ≤ β)
    (hplus : Tendsto (fun n : ℕ => plusBoxLaw β (cube n) 0) atTop (𝓝 (plusState β)))
    (htrans : ∀ z : Site,
      (plusState β : Measure (Site → Bool)).map (fun σ y => σ (y + z)) =
        (plusState β : Measure (Site → Bool)))
    (S : Finset Site) (φ : Site → ℝ) (hφ : ∀ x ∈ S, 0 ≤ φ x) :
    let X : (Site → Bool) → ℝ := fun σ => ∑ x ∈ S, φ x * spin (σ x)
    plusExpect β (fun σ => X σ ^ 2) =
      (∑ x ∈ S, φ x) ^ 2 * spontMag β ^ 2 +
        ∑ x ∈ S, ∑ y ∈ S, φ x * φ y * truncPair β x y ∧
    plusExpect β (fun σ => X σ ^ 4) ≤
      48 * Real.exp (1 / 2 : ℝ) * (plusExpect β (fun σ => X σ ^ 2)) ^ 2 := by
  intro X
  have hcube_eq : ∀ m : ℕ, cube m = closedCube 0 m := fun m => by unfold cube closedCube; simp
  have hX_cont : Continuous X :=
    continuous_finset_sum S fun x _ => continuous_const.mul (continuous_spin_at x)
  let M_X : ℝ := ∑ x ∈ S, |φ x|
  have hX_bdd : ∀ σ : Site → Bool, |X σ| ≤ M_X := fun σ => by
    dsimp [X, M_X]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [abs_mul, abs_spin_eq_one, mul_one]
  have ht2 : Tendsto (fun n : ℕ => plusBoxExpect β (cube n) (fun σ => X σ ^ 2))
      atTop (𝓝 (plusExpect β (fun σ => X σ ^ 2))) := by
    have ht := tendsto_integral_of_bounded (F := fun σ => X σ ^ 2) hplus (hX_cont.pow 2)
      (fun σ => by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hX_bdd σ) 2)
    simp_rw [integral_plusBoxLaw_eq] at ht
    exact ht
  have ht4 : Tendsto (fun n : ℕ => plusBoxExpect β (cube n) (fun σ => X σ ^ 4))
      atTop (𝓝 (plusExpect β (fun σ => X σ ^ 4))) := by
    have ht := tendsto_integral_of_bounded (F := fun σ => X σ ^ 4) hplus (hX_cont.pow 4)
      (fun σ => by
        have h4 : |X σ ^ 4| = |X σ| ^ 4 := abs_pow (X σ) 4
        rw [h4]
        exact pow_le_pow_left₀ (abs_nonneg _) (hX_bdd σ) 4)
    simp_rw [integral_plusBoxLaw_eq] at ht
    exact ht
  -- 1. Second-moment identity via finite-box expansion + `tendsto_nhds_unique`:
  have hmom2_eq :
      plusExpect β (fun σ => X σ ^ 2) =
      (∑ x ∈ S, φ x) ^ 2 * spontMag β ^ 2 +
        ∑ x ∈ S, ∑ y ∈ S, φ x * φ y * truncPair β x y := by
    have hbox_sq : ∀ n : ℕ,
        plusBoxExpect β (cube n) (fun σ => X σ ^ 2) =
        ∑ x ∈ S, ∑ y ∈ S, (φ x * φ y) *
          plusBoxExpect β (cube n) (fun σ => spin (σ x) * spin (σ y)) := by
      intro n
      unfold plusBoxExpect boxExpect
      have hpt : (fun ξ : cube n → Bool => X (extend (cube n) ξ) ^ 2) =
          (fun ξ => ∑ x ∈ S, ∑ y ∈ S, (φ x * φ y) *
            (spin (extend (cube n) ξ x) * spin (extend (cube n) ξ y))) := by
        funext ξ; dsimp [X]; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [hpt, gibbsMean_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [gibbsMean_sum]
      exact Finset.sum_congr rfl fun y _ => gibbsMean_const_mul _ _ _ _
    have ht_rhs : Tendsto
        (fun n : ℕ => ∑ x ∈ S, ∑ y ∈ S, (φ x * φ y) *
          plusBoxExpect β (cube n) (fun σ => spin (σ x) * spin (σ y)))
        atTop
        (𝓝 (∑ x ∈ S, ∑ y ∈ S, (φ x * φ y) * plusPair β x y)) := by
      refine tendsto_finset_sum S fun x _ => tendsto_finset_sum S fun y _ => ?_
      have ht_xy := tendsto_integral_of_bounded (F := fun σ => spin (σ x) * spin (σ y)) hplus
        ((continuous_spin_at x).mul (continuous_spin_at y))
        (fun σ => by rw [abs_mul, abs_spin_eq_one, abs_spin_eq_one, mul_one])
      simp_rw [integral_plusBoxLaw_eq] at ht_xy
      exact ht_xy.const_mul (φ x * φ y)
    simp_rw [← hbox_sq] at ht_rhs
    rw [tendsto_nhds_unique ht2 ht_rhs]
    have hpair_split : ∀ x y : Site,
        (φ x * φ y) * plusPair β x y =
        (φ x * φ y) * spontMag β ^ 2 + φ x * φ y * truncPair β x y := fun x y => by
      unfold truncPair; ring
    simp_rw [hpair_split, Finset.sum_add_distrib, ← Finset.sum_mul]
    congr 2
    rw [sq, Finset.sum_mul]
    exact (Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _).symm
  -- 2. Fourth-moment inequality via `plusBoxGhostGraph` for `n ≥ S.sup supNorm + 1`:
  refine ⟨hmom2_eq, ?_⟩
  refine le_of_tendsto_of_tendsto ht4
    ((ht2.pow 2).const_mul (48 * Real.exp (1 / 2 : ℝ))) ?_
  filter_upwards [Filter.eventually_ge_atTop (S.sup supNorm + 1)] with n hn
  have hS_sub : S ⊆ cube n := by
    rw [hcube_eq]
    intro x hx
    refine (mem_closedCube_iff_supDist 0 x n).mpr ?_
    have h1 : supNorm x ≤ S.sup supNorm := Finset.le_sup hx
    have hd : supDist x 0 = supNorm x := by simp [supDist]
    omega
  set Λ := cube n
  let F := plusBoxGhostGraph β hβ Λ
  obtain ⟨hF_exp, _, _, _⟩ := plusBoxGhostGraph_properties β hβ Λ
  let φ_F : Option Λ → ℝ := fun o =>
    match o with
    | none => 0
    | some u => if u.1 ∈ S then φ u.1 else 0
  have hφ_F_nn : ∀ o : Option Λ, 0 ≤ φ_F o := fun o => by
    cases o with
    | none => exact le_rfl
    | some u =>
      dsimp [φ_F]
      split_ifs with hu
      · exact hφ u.1 hu
      · exact le_rfl
  have hX_ghost : ∀ σ : Option Λ → Bool,
      X (extend Λ (fun u => σ (some u) == σ none)) =
        linearSpin φ_F σ * spin (σ none) := by
    intro σ
    unfold linearSpin
    rw [Fintype.sum_option]
    dsimp [φ_F]
    rw [zero_mul, zero_add, Finset.sum_mul]
    have hspin_beq : ∀ a b : Bool, spin a * spin b = spin (a == b) := by
      intro a b; cases a <;> cases b <;> norm_num [spin]
    have h1 : (∑ u ∈ Λ.attach, (if u.1 ∈ S then φ u.1 else 0) * spin (σ (some u)) * spin (σ none)) =
        ∑ u ∈ Λ.attach.filter (fun u => u.1 ∈ S), φ u.1 * spin (σ (some u) == σ none) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs with hu
      · rw [mul_assoc, hspin_beq]
      · simp
    rw [h1]
    dsimp [X]
    symm
    refine Finset.sum_bij (fun u _ => u.1) (fun u hu => (Finset.mem_filter.mp hu).2)
      (fun u₁ _ u₂ _ h => Subtype.ext h) ?_ ?_
    · intro x hx
      exact ⟨⟨x, hS_sub hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hx⟩, rfl⟩
    · intro u _
      simp [extend, u.2]
  have hbox2_eq : plusBoxExpect β Λ (fun τ => X τ ^ 2) = secondMoment F.J φ_F := by
    unfold plusBoxExpect boxExpect secondMoment
    rw [← hF_exp (fun ξ => X (extend Λ ξ) ^ 2)]
    unfold FiniteGraph.expect
    congr 1; funext σ
    rw [hX_ghost σ, mul_pow]
    have hs2 : spin (σ none) ^ 2 = 1 := by cases σ none <;> norm_num [spin]
    rw [hs2, mul_one]
  have hbox4_eq : plusBoxExpect β Λ (fun τ => X τ ^ 4) =
      gibbsMean F.J (fun _ => 0) (fun σ => linearSpin φ_F σ ^ 4) := by
    unfold plusBoxExpect boxExpect
    rw [← hF_exp (fun ξ => X (extend Λ ξ) ^ 4)]
    unfold FiniteGraph.expect
    congr 1; funext σ
    rw [hX_ghost σ, mul_pow]
    have hs4 : spin (σ none) ^ 4 = 1 := by cases σ none <;> norm_num [spin]
    rw [hs4, mul_one]
  rw [hbox2_eq, hbox4_eq]
  exact fourth_moment_linearSpin_le_sq_secondMoment F.J F.symm F.diag F.nonneg φ_F hφ_F_nn

/-- Infinite-volume plus-state 3-spin covariance `H_a(x, y) = Cov^+_β(σ_a, σ_x σ_y)`. -/
noncomputable def H_cov (β : ℝ) (a x y : Site) : ℝ :=
  ProbabilityTheory.covariance (fun σ : Site → Bool => spin (σ a))
    (fun σ : Site → Bool => spin (σ x) * spin (σ y)) (plusState β : Measure (Site → Bool))

set_option maxHeartbeats 750000 in
lemma H_cov_properties {β : ℝ} (hβ : 0 ≤ β)
    (hplus : Tendsto (fun n : ℕ => plusBoxLaw β (cube n) 0) atTop (𝓝 (plusState β)))
    (htrans : ∀ z : Site,
      (plusState β : Measure (Site → Bool)).map (fun σ y => σ (y + z)) =
        (plusState β : Measure (Site → Bool))) :
    (∀ a x y : Site,
      H_cov β a x y =
        plusExpect β (fun σ => spin (σ a) * (spin (σ x) * spin (σ y))) -
          spontMag β * plusPair β x y) ∧
    (∀ a x y : Site,
      Tendsto
        (fun n : ℕ =>
          plusBoxExpect β (cube n) (fun σ => spin (σ a) * (spin (σ x) * spin (σ y))) -
            plusBoxExpect β (cube n) (fun σ => spin (σ a)) *
              plusBoxExpect β (cube n) (fun σ => spin (σ x) * spin (σ y)))
        atTop (𝓝 (H_cov β a x y))) ∧
    (∀ a x y z : Site, H_cov β (a + z) (x + z) (y + z) = H_cov β a x y) ∧
    ((∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V),
        Nonempty (RandomCurrentModel F)) →
      ∀ a x y : Site, H_cov β a x y ≤ (plusPair β a x + plusPair β a y) * spontMag β) := by
  have hcube_eq : ∀ m : ℕ, cube m = closedCube 0 m := fun m => by unfold cube closedCube; simp
  have heq_sub : ∀ a x y : Site,
      H_cov β a x y =
        plusExpect β (fun σ => spin (σ a) * (spin (σ x) * spin (σ y))) -
          spontMag β * plusPair β x y := by
    intro a x y
    unfold H_cov
    have hmem1 : MemLp (fun σ : Site → Bool => spin (σ a)) 2 (plusState β : Measure _) :=
      MemLp.of_bound (continuous_spin_at a).aestronglyMeasurable 1
        (Eventually.of_forall fun σ => by rw [Real.norm_eq_abs, abs_spin_eq_one])
    have hmem2 : MemLp (fun σ : Site → Bool => spin (σ x) * spin (σ y)) 2 (plusState β : Measure _) :=
      MemLp.of_bound ((continuous_spin_at x).mul (continuous_spin_at y)).aestronglyMeasurable 1
        (Eventually.of_forall fun σ => by
          rw [Real.norm_eq_abs, abs_mul, abs_spin_eq_one, abs_spin_eq_one, mul_one])
    rw [ProbabilityTheory.covariance_eq_sub hmem1 hmem2]
    simp only [Pi.mul_apply]
    have hspin := plusExpect_spin_eq_spontMag htrans a
    unfold plusExpect at hspin
    rw [hspin]
    rfl
  have ht_cov3 : ∀ a x y : Site,
      Tendsto
        (fun n : ℕ =>
          plusBoxExpect β (cube n) (fun σ => spin (σ a) * (spin (σ x) * spin (σ y))) -
            plusBoxExpect β (cube n) (fun σ => spin (σ a)) *
              plusBoxExpect β (cube n) (fun σ => spin (σ x) * spin (σ y)))
        atTop (𝓝 (H_cov β a x y)) := by
    intro a x y
    rw [heq_sub a x y]
    have ht1 := tendsto_integral_of_bounded
      (F := fun σ : Site → Bool => spin (σ a) * (spin (σ x) * spin (σ y))) hplus
      ((continuous_spin_at a).mul ((continuous_spin_at x).mul (continuous_spin_at y)))
      (fun σ => by
        rw [abs_mul, abs_mul, abs_spin_eq_one, abs_spin_eq_one, abs_spin_eq_one, mul_one, mul_one])
    have ht2 := tendsto_integral_of_bounded (F := fun σ : Site → Bool => spin (σ a)) hplus
      (continuous_spin_at a) (fun σ => by rw [abs_spin_eq_one])
    have ht3 := tendsto_integral_of_bounded
      (F := fun σ : Site → Bool => spin (σ x) * spin (σ y)) hplus
      ((continuous_spin_at x).mul (continuous_spin_at y))
      (fun σ => by rw [abs_mul, abs_spin_eq_one, abs_spin_eq_one, mul_one])
    simp_rw [integral_plusBoxLaw_eq] at ht1 ht2 ht3
    have hspin := plusExpect_spin_eq_spontMag htrans a
    unfold plusExpect at hspin
    rw [hspin] at ht2
    exact ht1.sub (ht2.mul ht3)
  have htr : ∀ a x y z : Site, H_cov β (a + z) (x + z) (y + z) = H_cov β a x y := by
    intro a x y z
    rw [heq_sub (a + z) (x + z) (y + z), heq_sub a x y]
    have hmeas_z : Measurable (fun (σ : Site → Bool) (q : Site) => σ (q + z)) :=
      measurable_pi_lambda fun q => measurable_pi_apply (q + z)
    have hint_eq : ∀ G : (Site → Bool) → ℝ, Continuous G →
        plusExpect β (fun σ => G (fun q => σ (q + z))) = plusExpect β G := by
      intro G hGc
      unfold plusExpect
      have hm := MeasureTheory.integral_map (μ := (plusState β : Measure (Site → Bool))) hmeas_z.aemeasurable hGc.aestronglyMeasurable
      rw [htrans z] at hm
      exact hm.symm
    have h1 := hint_eq (fun σ => spin (σ a) * (spin (σ x) * spin (σ y)))
      ((continuous_spin_at a).mul ((continuous_spin_at x).mul (continuous_spin_at y)))
    have h2 := hint_eq (fun σ => spin (σ x) * spin (σ y))
      ((continuous_spin_at x).mul (continuous_spin_at y))
    dsimp only at h1 h2
    unfold plusPair
    rw [h1, h2]
  refine ⟨heq_sub, ht_cov3, htr, ?_⟩
  intro hex_rc a x y
  have ht_ax := tendsto_integral_of_bounded
    (F := fun σ : Site → Bool => spin (σ a) * spin (σ x)) hplus
    ((continuous_spin_at a).mul (continuous_spin_at x))
    (fun σ => by rw [abs_mul, abs_spin_eq_one, abs_spin_eq_one, mul_one])
  have ht_ay := tendsto_integral_of_bounded
    (F := fun σ : Site → Bool => spin (σ a) * spin (σ y)) hplus
    ((continuous_spin_at a).mul (continuous_spin_at y))
    (fun σ => by rw [abs_mul, abs_spin_eq_one, abs_spin_eq_one, mul_one])
  have ht_mx := tendsto_integral_of_bounded (F := fun σ : Site → Bool => spin (σ x)) hplus
    (continuous_spin_at x) (fun σ => by rw [abs_spin_eq_one])
  have ht_my := tendsto_integral_of_bounded (F := fun σ : Site → Bool => spin (σ y)) hplus
    (continuous_spin_at y) (fun σ => by rw [abs_spin_eq_one])
  simp_rw [integral_plusBoxLaw_eq] at ht_ax ht_ay ht_mx ht_my
  have hmx := plusExpect_spin_eq_spontMag htrans x
  have hmy := plusExpect_spin_eq_spontMag htrans y
  unfold plusExpect at hmx hmy
  rw [hmx] at ht_mx
  rw [hmy] at ht_my
  have ht_rhs : Tendsto
      (fun n : ℕ =>
        plusBoxExpect β (cube n) (fun σ => spin (σ a) * spin (σ x)) *
          plusBoxExpect β (cube n) (fun σ => spin (σ y)) +
        plusBoxExpect β (cube n) (fun σ => spin (σ a) * spin (σ y)) *
          plusBoxExpect β (cube n) (fun σ => spin (σ x)))
      atTop (𝓝 ((plusPair β a x + plusPair β a y) * spontMag β)) := by
    have hsum := (ht_ax.mul ht_my).add (ht_ay.mul ht_mx)
    rw [add_mul]
    exact hsum
  refine le_of_tendsto_of_tendsto (ht_cov3 a x y) ht_rhs ?_
  let N_min : ℕ := max (supNorm a) (max (supNorm x) (supNorm y)) + 1
  filter_upwards [Filter.eventually_ge_atTop N_min] with n hn
  have hmem_n : ∀ q : Site, supNorm q < n → q ∈ cube n := fun q hq => by
    rw [hcube_eq]
    refine (mem_closedCube_iff_supDist 0 q n).mpr ?_
    have hd : supDist q 0 = supNorm q := by simp [supDist]
    omega
  have ha_n : a ∈ cube n := hmem_n a (by dsimp [N_min] at hn; omega)
  have hx_n : x ∈ cube n := hmem_n x (by dsimp [N_min] at hn; omega)
  have hy_n : y ∈ cube n := hmem_n y (by dsimp [N_min] at hn; omega)
  set Λ := cube n
  let F := plusBoxGhostGraph β hβ Λ
  obtain ⟨hF_exp, hF_p1, hF_p2, _⟩ := plusBoxGhostGraph_properties β hβ Λ
  let rc : RandomCurrentModel F := Classical.choice (hex_rc F)
  let va : Option Λ := some ⟨a, ha_n⟩
  let vx : Option Λ := some ⟨x, hx_n⟩
  let vy : Option Λ := some ⟨y, hy_n⟩
  let g : Option Λ := none
  have hspin_beq : ∀ b₁ b₂ : Bool, spin (b₁ == b₂) = spin b₁ * spin b₂ := by
    intro b₁ b₂; cases b₁ <;> cases b₂ <;> norm_num [spin]
  have hcov_eq :
      F.cov (fun σ => spin (σ va) * spin (σ g)) (fun σ => spin (σ vx) * spin (σ vy)) =
      plusBoxExpect β Λ (fun τ => spin (τ a) * (spin (τ x) * spin (τ y))) -
        plusBoxExpect β Λ (fun τ => spin (τ a)) *
          plusBoxExpect β Λ (fun τ => spin (τ x) * spin (τ y)) := by
    unfold FiniteGraph.cov gibbsCov
    have h3 : gibbsMean F.J (fun _ => 0)
        (fun σ => (spin (σ va) * spin (σ g)) * (spin (σ vx) * spin (σ vy))) =
        plusBoxExpect β Λ (fun τ => spin (τ a) * (spin (τ x) * spin (τ y))) := by
      have h1 := hF_exp (fun ξ => spin (ξ ⟨a, ha_n⟩) * (spin (ξ ⟨x, hx_n⟩) * spin (ξ ⟨y, hy_n⟩)))
      unfold FiniteGraph.expect at h1
      have hpt : (fun σ : Option Λ → Bool =>
          spin (σ va == σ g) * (spin (σ vx == σ g) * spin (σ vy == σ g))) =
          (fun σ => (spin (σ va) * spin (σ g)) * (spin (σ vx) * spin (σ vy))) := by
        funext σ
        simp only [hspin_beq]
        have hsq : spin (σ g) * spin (σ g) = 1 := spin_mul_self (σ g)
        calc (spin (σ va) * spin (σ g)) * ((spin (σ vx) * spin (σ g)) * (spin (σ vy) * spin (σ g)))
            = (spin (σ va) * spin (σ g)) * (spin (σ vx) * spin (σ vy)) * (spin (σ g) * spin (σ g)) := by ring
          _ = (spin (σ va) * spin (σ g)) * (spin (σ vx) * spin (σ vy)) := by rw [hsq, mul_one]
      dsimp only at h1
      rw [hpt] at h1
      rw [h1]
      unfold plusBoxExpect boxExpect
      congr 1; funext ξ; simp [extend, ha_n, hx_n, hy_n]
    have h1_m : gibbsMean F.J (fun _ => 0) (fun σ => spin (σ va) * spin (σ g)) =
        plusBoxExpect β Λ (fun τ => spin (τ a)) := hF_p1 ⟨a, ha_n⟩
    have h2_m : gibbsMean F.J (fun _ => 0) (fun σ => spin (σ vx) * spin (σ vy)) =
        plusBoxExpect β Λ (fun τ => spin (τ x) * spin (τ y)) := hF_p2 ⟨x, hx_n⟩ ⟨y, hy_n⟩
    dsimp only
    rw [h3, h1_m, h2_m]
  rw [← hcov_eq, rc.switching_cov va g vx vy]
  have hp_del_le : ∀ (D : Finset (Option Λ)) (u : Option Λ),
      F.pairDeleted D g u ≤ F.pair u g := by
    intro D u
    unfold FiniteGraph.pairDeleted
    by_cases hD : g ∈ D ∨ u ∈ D
    · simp only [hD, ↓reduceIte]
      have hsp : (spinProd (Pi.single u 1 + Pi.single g 1) : (Option Λ → Bool) → ℝ) =
          (fun σ => spin (σ u) * spin (σ g)) := by
        funext σ; rw [spinProd_add, spinProd_single, spinProd_single]
      unfold FiniteGraph.pair FiniteGraph.expect
      rw [← hsp]
      exact gibbsMean_spinProd_nonneg F.J F.nonneg (fun _ => 0) (fun _ => le_rfl) _
    · simp only [hD, ↓reduceIte]
      have hJF : (F.deleteVertices D).IsSubgraph F := fun q₁ q₂ => by
        dsimp [FiniteGraph.deleteVertices]; split_ifs; exact F.nonneg q₁ q₂; exact le_rfl
      have hcomm : (F.deleteVertices D).pair g u = (F.deleteVertices D).pair u g := by
        unfold FiniteGraph.pair FiniteGraph.expect
        congr 1; funext σ; exact mul_comm _ _
      rw [hcomm]
      have hsp : (spinProd (Pi.single u 1 + Pi.single g 1) : (Option Λ → Bool) → ℝ) =
          (fun σ => spin (σ u) * spin (σ g)) := by
        funext σ; rw [spinProd_add, spinProd_single, spinProd_single]
      unfold FiniteGraph.pair FiniteGraph.expect
      rw [← hsp]
      exact gibbsMean_spinProd_mono (F.deleteVertices D).J F.J (F.deleteVertices D).nonneg hJF
        (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl) _
  have hb1 : (∑ D : Finset (Option Λ), rc.compWeight va vx D * F.pairDeleted D g vy) ≤
      plusBoxExpect β Λ (fun τ => spin (τ a) * spin (τ x)) *
        plusBoxExpect β Λ (fun τ => spin (τ y)) := by
    calc ∑ D : Finset (Option Λ), rc.compWeight va vx D * F.pairDeleted D g vy
        ≤ ∑ D : Finset (Option Λ), rc.compWeight va vx D * F.pair vy g :=
          Finset.sum_le_sum fun D _ =>
            mul_le_mul_of_nonneg_left (hp_del_le D vy) (rc.compWeight_nonneg va vx D)
      _ = (∑ D : Finset (Option Λ), rc.compWeight va vx D) * F.pair vy g :=
          (Finset.sum_mul _ _ _).symm
      _ = F.pair va vx * F.pair vy g := by rw [rc.compWeight_sum_eq_pair]
      _ = _ := by rw [hF_p2 ⟨a, ha_n⟩ ⟨x, hx_n⟩, hF_p1 ⟨y, hy_n⟩]
  have hb2 : (∑ D : Finset (Option Λ), rc.compWeight va vy D * F.pairDeleted D g vx) ≤
      plusBoxExpect β Λ (fun τ => spin (τ a) * spin (τ y)) *
        plusBoxExpect β Λ (fun τ => spin (τ x)) := by
    calc ∑ D : Finset (Option Λ), rc.compWeight va vy D * F.pairDeleted D g vx
        ≤ ∑ D : Finset (Option Λ), rc.compWeight va vy D * F.pair vx g :=
          Finset.sum_le_sum fun D _ =>
            mul_le_mul_of_nonneg_left (hp_del_le D vx) (rc.compWeight_nonneg va vy D)
      _ = (∑ D : Finset (Option Λ), rc.compWeight va vy D) * F.pair vx g :=
          (Finset.sum_mul _ _ _).symm
      _ = F.pair va vy * F.pair vx g := by rw [rc.compWeight_sum_eq_pair]
      _ = _ := by rw [hF_p2 ⟨a, ha_n⟩ ⟨y, hy_n⟩, hF_p1 ⟨x, hx_n⟩]
  exact add_le_add hb1 hb2

/-- Packing bound for `s`-separated points in `closedCube c R`:
`(G'.card : ℝ) * (s : ℝ) ^ 3 ≤ ((2 * (R + s) + 1 : ℕ) : ℝ) ^ 3`. -/
lemma sep_grid_card_in_cube_le {G : Finset Site} {s R : ℕ} (hs : 1 ≤ s) (c : Site)
    (hsep : ∀ w₁ ∈ G, ∀ w₂ ∈ G, w₁ ≠ w₂ → s ≤ supDist w₁ w₂)
    (hsub : G ⊆ closedCube c R) :
    (G.card : ℝ) * (s : ℝ) ^ 3 ≤ ((2 * (R + s) + 1 : ℕ) : ℝ) ^ 3 := by
  let box_s (w : Site) : Finset Site :=
    Fintype.piFinset fun d : Fin 3 => Finset.Ico (w d) (w d + (s : ℤ))
  have hbox_card' : ∀ w : Site, (box_s w).card = s ^ 3 := fun w => by
    simp [box_s, Fintype.card_piFinset, Int.card_Ico]
  have hpw : Set.PairwiseDisjoint (G : Set Site) box_s := by
    intro w₁ hw₁ w₂ hw₂ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
    have hd_ge := hsep w₁ hw₁ w₂ hw₂ hne
    have hex_d : ∃ d : Fin 3, s ≤ ((w₁ - w₂) d).natAbs := by
      by_contra hall; push Not at hall
      have hlt : supDist w₁ w₂ < s := by
        unfold supDist supNorm
        exact (Finset.sup_lt_iff (by omega : 0 < s)).mpr fun d _ => hall d
      omega
    obtain ⟨d, hd⟩ := hex_d
    simp only [box_s, Fintype.mem_piFinset, Finset.mem_Ico] at hx₁ hx₂
    have h1 := hx₁ d
    have h2 := hx₂ d
    have hdiff : (w₁ - w₂) d = w₁ d - w₂ d := rfl
    rw [hdiff] at hd
    omega
  have hbi_sub : G.biUnion box_s ⊆ closedCube c (R + s) := by
    intro x hx
    obtain ⟨w, hw, hxw⟩ := Finset.mem_biUnion.mp hx
    have hwc := hsub hw
    simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hwc ⊢
    simp only [box_s, Fintype.mem_piFinset, Finset.mem_Ico] at hxw
    intro d
    have h1 := hwc d
    have h2 := hxw d
    push_cast; omega
  have hnat : G.card * s ^ 3 ≤ (2 * (R + s) + 1) ^ 3 := by
    calc G.card * s ^ 3
        = (G.biUnion box_s).card := by
          rw [Finset.card_biUnion hpw, Finset.sum_congr rfl fun w _ => hbox_card' w,
            Finset.sum_const, smul_eq_mul]
      _ ≤ (closedCube c (R + s)).card := Finset.card_le_card hbi_sub
      _ = (2 * (R + s) + 1) ^ 3 := card_closedCube_eq c (R + s)
  exact_mod_cast hnat

/-- Lower bound `(bandSet w s).card ≥ s ^ 3` (in fact `≥ 144 * s ^ 3`) for `1 ≤ s`. -/
lemma card_bandSet_ge (w : Site) {s : ℕ} (hs : 1 ≤ s) :
    s ^ 3 ≤ (bandSet w s).card := by
  let subBox : Finset Site :=
    Fintype.piFinset fun d : Fin 3 =>
      if d = 0 then Finset.Ico (w 0 + 2 * (s : ℤ)) (w 0 + 3 * (s : ℤ))
      else Finset.Ico (w d) (w d + (s : ℤ))
  have hsub : subBox ⊆ bandSet w s := by
    intro y hy
    simp only [subBox, Fintype.mem_piFinset] at hy
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc]
      intro d
      have hd := hy d
      by_cases h0 : d = 0
      · subst h0; simp only [↓reduceIte, Finset.mem_Ico] at hd; push_cast; omega
      · simp only [h0, ↓reduceIte, Finset.mem_Ico] at hd; push_cast; omega
    · intro hopen
      simp only [openCube, Fintype.mem_piFinset, Finset.mem_Ioo] at hopen
      have h0 := hopen 0
      have hy0 := hy 0
      simp only [↓reduceIte, Finset.mem_Ico] at hy0
      push_cast at h0
      omega
  have hbij : ∀ a : ℤ, (Finset.Ico a (a + (s : ℤ))).card = s := fun a => by
    simp [Int.card_Ico]
  have hcard : subBox.card = s ^ 3 := by
    dsimp [subBox]
    rw [Fintype.card_piFinset]
    have hpt : ∀ d : Fin 3,
        (if d = 0 then Finset.Ico (w 0 + 2 * (s : ℤ)) (w 0 + 3 * (s : ℤ))
         else Finset.Ico (w d) (w d + (s : ℤ))).card = s := by
      intro d
      split_ifs with h0
      · have heq : w 0 + 3 * (s : ℤ) = (w 0 + 2 * (s : ℤ)) + (s : ℤ) := by ring
        rw [heq]; exact hbij _
      · exact hbij _
    simp_rw [hpt]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  exact Finset.card_le_card hsub

/-- Coordinatewise lattice walk `stepCoord a b w k` moving from `a` to `b` in steps `≤ w`. -/
def stepCoord (a b : ℤ) (w k : ℕ) : ℤ :=
  if a ≤ b then min b (a + ((k * w : ℕ) : ℤ))
  else max b (a - ((k * w : ℕ) : ℤ))

lemma stepCoord_props (x v : Site) {w n : ℕ}
    (hdist : supDist v x ≤ n * w) :
    let p : ℕ → Site := fun k d => stepCoord (x d) (v d) w k
    p 0 = x ∧
    p n = v ∧
    (∀ k : ℕ, supDist (p k) (p (k + 1)) ≤ w) ∧
    (∀ k : ℕ, supNorm (p k) ≤ max (supNorm x) (supNorm v)) := by
  intro p
  have hcoord_dist : ∀ d : Fin 3, |v d - x d| ≤ ((n * w : ℕ) : ℤ) := by
    intro d
    have h1 : ((v - x) d).natAbs ≤ n * w :=
      (Finset.le_sup (f := fun i : Fin 3 => ((v - x) i).natAbs) (Finset.mem_univ d)).trans hdist
    have h2 : (((v - x) d).natAbs : ℤ) ≤ ((n * w : ℕ) : ℤ) := Int.ofNat_le.mpr h1
    rwa [Int.natCast_natAbs] at h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext d; dsimp [p, stepCoord]; split_ifs <;> omega
  · funext d; dsimp [p, stepCoord]
    have hd := abs_le.mp (hcoord_dist d)
    split_ifs <;> omega
  · intro k
    unfold supDist supNorm
    refine Finset.sup_le fun d _ => ?_
    have hdiff : |(p k d - p (k + 1) d)| ≤ (w : ℤ) := by
      simp only [p, stepCoord, Nat.succ_mul, Nat.cast_add,
        show (k + 1) * w = k * w + w from Nat.succ_mul k w]
      split_ifs <;> (rw [abs_le]; constructor <;> omega)
    have h1 : (((p k - p (k + 1)) d).natAbs : ℤ) ≤ (w : ℤ) := by
      rw [Int.natCast_natAbs]; exact hdiff
    exact Int.ofNat_le.mp h1
  · intro k
    unfold supNorm
    refine Finset.sup_le fun d _ => ?_
    have hx_le : (x d).natAbs ≤ supNorm x :=
      Finset.le_sup (f := fun i : Fin 3 => (x i).natAbs) (Finset.mem_univ d)
    have hv_le : (v d).natAbs ≤ supNorm v :=
      Finset.le_sup (f := fun i : Fin 3 => (v i).natAbs) (Finset.mem_univ d)
    have hx_abs : |x d| ≤ ((max (supNorm x) (supNorm v) : ℕ) : ℤ) := by
      rw [← Int.natCast_natAbs]; exact Int.ofNat_le.mpr (hx_le.trans (le_max_left _ _))
    have hv_abs : |v d| ≤ ((max (supNorm x) (supNorm v) : ℕ) : ℤ) := by
      rw [← Int.natCast_natAbs]; exact Int.ofNat_le.mpr (hv_le.trans (le_max_right _ _))
    have hpk_abs : |p k d| ≤ ((max (supNorm x) (supNorm v) : ℕ) : ℤ) := by
      have hkw : (0 : ℤ) ≤ ((k * w : ℕ) : ℤ) := Int.natCast_nonneg _
      simp only [p, stepCoord]
      rw [abs_le] at hx_abs hv_abs ⊢
      split_ifs <;> constructor <;> omega
    rw [← Int.natCast_natAbs] at hpk_abs
    exact Int.ofNat_le.mp hpk_abs

end AppA2OrderPropA14
end IsingOrderedGap
