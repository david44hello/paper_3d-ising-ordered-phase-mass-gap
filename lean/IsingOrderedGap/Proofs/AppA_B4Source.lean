-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_B4Confined
public import IsingOrderedGap.Proofs.AppA_A3DSS
public import IsingOrderedGap.Proofs.AppA_LossMatrix
import all IsingOrderedGap.Proofs.AppA_A3BandCut

/-! # Appendix A.1, B4. Single-spin source bounds for the visit estimate

The near source and lattice marks in the outer shell have a free cube
around them. For arbitrary exterior vertices we use the row in Lemma A.4.
-/

@[expose] public section

open scoped Classical
open Filter Topology Finset

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppAFull

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def pin (F : FiniteGraph V) (S : Finset V) (i : V) : ℝ :=
  F.condMeanOnConst S true (fun σ => spin (σ i))

def N₀ (ι : Site → Option V) (z : Site) (m₀ : ℕ) : Finset V :=
  embeddedFinset ι (closedCube z (2 * m₀))

def O₀ (ι : Site → Option V) (z : Site) (r : ℕ) : Finset V :=
  univ \ embeddedFinset ι (closedCube z (r / 20))

lemma pin_nonneg (F : FiniteGraph V) (S : Finset V) (i : V) : 0 ≤ pin F S i :=
  fg_condMeanOnConst_nonneg F S i

lemma pin_le_one (F : FiniteGraph V) (S : Finset V) (i : V) : pin F S i ≤ 1 := by
  have hpos : 0 < ∑ σ : V → Bool, if ∀ v ∈ S, σ v = true then weight F.J 0 σ else 0 :=
    sum_pos' (fun σ _ => by split; exact (weight_pos _ _ _).le; exact le_rfl)
      ⟨fun _ => true, mem_univ _, by simp [weight_pos]⟩
  unfold pin FiniteGraph.condMeanOnConst
  rw [div_le_iff₀ hpos, one_mul]
  refine sum_le_sum fun σ _ => ?_
  split
  · apply mul_le_of_le_one_right (weight_pos _ _ _).le
    change spin (σ i) ≤ 1
    cases σ i <;> norm_num [spin]
  · exact le_rfl

/-- The all-plus specialization of the induced-field conditional mean. -/
lemma pin_eq_gibbsMean (F : FiniteGraph V) (S : Finset V) (i : V) (hi : i ∉ S) :
    pin F S i =
      gibbsMean (fun u w : {v : V // v ∉ S} => F.J u.1 w.1)
        (inducedField (fun v => v ∉ S) F.J 0 (fun _ => true))
        (fun ξ => spin (ξ ⟨i, hi⟩)) := by
  let p (v : V) := v ∉ S
  let η : {v // ¬ p v} → Bool := fun _ => true
  let G := fun τ : {v // ¬ p v} → Bool => if τ = η then (1 : ℝ) else 0
  have hG (σ : V → Bool) : G (fun v => σ v.val) =
      if ∀ v ∈ S, σ v = true then (1 : ℝ) else 0 := by
    have he : (fun v : {v // ¬ p v} => σ v.val) = η ↔ ∀ v ∈ S, σ v = true :=
      ⟨fun h v hv => congrFun h ⟨v,not_not.mpr hv⟩,
        fun h => funext fun v => h v.1 (Decidable.of_not_not v.2)⟩
    simp only [G, he]
  have h₁ := sum_weight_split p F.J F.symm 0 (fun ξ => spin (ξ ⟨i,hi⟩)) G
  have h₂ := sum_weight_split p F.J F.symm 0 (fun _ => 1) G
  simp only [hG, G, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul] at h₁ h₂
  unfold pin FiniteGraph.condMeanOnConst
  rw [h₁, h₂, sum_eq_single η (fun τ _ hτ => ite_eq_right hτ) (by simp), ite_eq_left rfl,
    sum_eq_single η (fun τ _ hτ => ite_eq_right hτ) (by simp), ite_eq_left rfl,
    mul_div_mul_left _ _ (show outerWeight p F.J 0 η ≠ 0 from (Real.exp_pos _).ne')]
  rfl

private lemma source_self_cube (z : Site) (d : ℕ) : z ∈ closedCube z d := by
  simp [closedCube, Fintype.mem_piFinset]

private lemma source_local_pin {F : FiniteGraph V} {ι : Site → Option V} {β : ℝ}
    {z x : Site} {R d : ℕ} {i : V} {P : Finset V}
    (hf : IsHomogeneousInCube F ι β z R) (hi : ι x = some i)
    (hspace : supDist x z + d < R)
    (hclear : ∀ y ∈ closedCube x d, ∀ v, ι y = some v → v ∉ P) :
    pin F P i ≤ boxMean β (closedCube x d) (boundaryField β (closedCube x d) (fun _ => 1)) x := by
  refine fg_condMeanOnConst_le_boxMean_plus F F ι β z R (by omega) hf (fun _ _ => le_rfl)
    _ ?_ x (source_self_cube x d) i hi P hclear
  intro y hy
  have := (mem_closedCube_iff_supDist _ _ _).mp hy
  have := supDist_triangle_bc y x z
  exact (mem_closedCube_iff_supDist _ _ _).mpr (by omega)

private lemma source_sqrt_ratio {p C : ℝ} (hp : 0 ≤ p) (hC : 0 < C)
    (hA : ∀ n, 0 < criticalA n)
    (hratio : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
      criticalA a / criticalA b ≤ C * ((b : ℝ) / a) ^ p)
    {r : ℕ} (hr : 20 ≤ r) :
    √(criticalA (r / 10)) ≤ √(C * (20 : ℝ) ^ p) * √(criticalA r) := by
  have hd : 1 ≤ r / 10 := by omega
  have hdiv : (r : ℝ) / ((r / 10 : ℕ) : ℝ) ≤ 20 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hd : (0 : ℝ) < (r / 10 : ℕ))]
    exact_mod_cast (by omega : r ≤ 20 * (r / 10))
  rw [← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt ((div_le_iff₀ (hA r)).mp
    ((hratio _ _ hd (Nat.div_le_self _ _)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hdiv hp) hC.le)))

/-- The two local estimates for the inner family, with one constant.
The second source is in the shell between Q_{r/4} and Q_{2r}. -/
theorem source_pin_bounds {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) :
    ∃ cstar C : ℝ, 0 < cstar ∧ 1 ≤ C ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V) (ι : Site → Option V)
          (z : Site) (C₂ r : ℕ),
          60 ≤ C₂ → 20 ≤ r → ((C₂ * r : ℕ) : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ) →
          IsHomogeneousInCube F ι β z (C₂ * r) →
          (∀ m₀ : ℕ, 1 ≤ m₀ → 200 * m₀ ≤ r →
            ∀ k, Within ι z m₀ k →
              pin F (univ \ N₀ ι z m₀) k ≤ C * √(criticalA m₀)) ∧
          (∀ l, Within ι z (2 * r) l → ¬ Within ι z (r / 4) l →
              pin F (univ \ O₀ ι z r) l ≤ C * √(criticalA r)) := by
  let p := (1 + 2 * Δ) / 2
  let q := (2 * Δ + 3 / 2) / 2
  obtain ⟨_, A, _, hA, _, hrat⟩ := h.critical.critical_pair_bounds p q
    (by dsimp [p]; linarith [h.critical.delta_gt])
    (by dsimp [p]; linarith [h.critical.delta_gt])
    (by dsimp [q]; linarith [h.critical.delta_lt])
    (by dsimp [q]; linarith [h.critical.delta_lt])
  obtain ⟨cstar, _, B, hc, _, hB, hev⟩ := h.upstream.local_est.exists_cstar
  let C := max 1 (max B (B * √(A * (20 : ℝ) ^ q)))
  refine ⟨cstar, C, hc, le_max_left _ _, ?_⟩
  filter_upwards [hev] with β hloc
  intro V _ _ F ι z C₂ r hC₂ hr hscale hf
  have h60 := Nat.mul_le_mul_right r hC₂
  have hplus (x : Site) (d : ℕ) (hd : 1 ≤ d) (hd' : d ≤ r) :=
    (hloc.1 x d hd ((Nat.cast_le.mpr (show d ≤ C₂ * r by omega)).trans hscale)).2
  constructor
  · rintro m₀ hm hmr k ⟨x,hx,hi⟩
    have hx' := (mem_closedCube_iff_supDist _ _ _).mp hx
    have hBC : B ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    refine (source_local_pin (d := m₀) hf hi (by omega) ?_).trans
      ((hplus x m₀ hm (by omega)).trans (mul_le_mul_of_nonneg_right hBC (Real.sqrt_nonneg _)))
    intro y hy v hv hvP
    have := (mem_closedCube_iff_supDist _ _ _).mp hy
    have := supDist_triangle_bc y x z
    exact (mem_sdiff.mp hvP).2 ((mem_embeddedFinset _ _ _).mpr
      ⟨y,(mem_closedCube_iff_supDist _ _ _).mpr (by omega),hv⟩)
  · rintro l ⟨x,hx,hi⟩ hout
    have hx' := (mem_closedCube_iff_supDist _ _ _).mp hx
    have hfar : r / 4 < supDist x z := lt_of_not_ge fun he =>
      hout ⟨x,(mem_closedCube_iff_supDist _ _ _).mpr he,hi⟩
    have hclear : ∀ y ∈ closedCube x (r / 10), ∀ v, ι y = some v →
        v ∉ univ \ O₀ ι z r := by
      intro y hy v hv hvP
      have hy' := (mem_closedCube_iff_supDist _ _ _).mp hy
      have hyR := supDist_triangle_bc y x z
      have hv' : v ∈ embeddedFinset ι (closedCube z (r / 20)) := by
        simpa [O₀] using hvP
      obtain ⟨w,hw,hwv⟩ := (mem_embeddedFinset _ _ _).mp hv'
      have hw' := (mem_closedCube_iff_supDist _ _ _).mp hw
      have he := hf.emb_inj y ((mem_closedCube_iff_supDist _ _ _).mpr (by omega))
        w ((mem_closedCube_iff_supDist _ _ _).mpr (by omega)) (hv.trans hwv.symm)
      subst w
      rw [supDist_symm_bc] at hy'
      have := supDist_triangle_bc x y z
      omega
    have hs := source_sqrt_ratio (by dsimp [q]; linarith [h.critical.delta_gt] : 0 ≤ q)
      hA h.critical.criticalA_pos (fun a b ha hb => (hrat a b ha hb).2) hr
    refine (source_local_pin hf hi (by omega) hclear).trans
      ((hplus x _ (by omega) (by omega)).trans ((mul_le_mul_of_nonneg_left hs hB.le).trans ?_))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (Real.sqrt_nonneg _)

/-! ### Arbitrary far marks -/

/-- The conclusion of Lemma A.4 at a single temperature, retaining
the same constants so that the row bounds can also be used directly. -/
def SourceRowsAt (β δ cstar C_rows : ℝ) : Prop :=
  let N := firstExcessScale β δ
  ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V) (ι : Site → Option V)
    (z : Site) (C₂ r : ℕ) (α : V → ℝ),
    60 ≤ C₂ → 20 ≤ r → ((C₂ * r : ℕ) : ℝ) ≤ cstar * (N : ℝ) →
    IsHomogeneousInCube F ι β z (C₂ * r) →
    (∀ a, 0 ≤ α a) →
    (∀ x ∈ closedCube z (2 * r), ∀ vx, ι x = some vx → α vx = 0) →
    let V_Qr := embeddedUniform ι (closedCube z r)
    let N_α := F.pairMeasure V_Qr α
    let P_κ : Finset V := embeddedFinset ι (closedCube z (r / 20))
    (∀ (x : Site) (vx : V), x ∈ closedCube z r → ι x = some vx →
      N_α / C_rows ≤ (∑ a : V, α a * F.pair vx a) ∧
      (∑ a : V, α a * F.pair vx a) ≤ C_rows * N_α) ∧
    (∀ η : {v : V // v ∈ P_κ} → Bool,
      |gibbsMean (fun u w : {v : V // v ∉ P_κ} => F.J u.1 w.1)
        (inducedField (fun v => v ∉ P_κ) F.J (fun _ => 0)
          (fun q : {v : V // ¬ (v ∉ P_κ)} => η ⟨q.1, Decidable.of_not_not q.2⟩))
        (fun ξ => ∑ a : {v : V // v ∉ P_κ}, α a.1 * spin (ξ a))| ≤
        C_rows * N_α / √(criticalA r))

/-- Exactly the conclusion of `lem_A_4_two_currents`. -/
def SourceRows (δ : ℝ) : Prop :=
  ∃ cstar C_rows : ℝ, 0 < cstar ∧ 1 ≤ C_rows ∧
    ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, SourceRowsAt β δ cstar C_rows

lemma source_pin_far_at {β δ cstar C : ℝ} (hrows : SourceRowsAt β δ cstar C)
    (F : FiniteGraph V) (ι : Site → Option V) (z : Site) (C₂ r : ℕ)
    (hC₂ : 60 ≤ C₂) (hr : 20 ≤ r)
    (hscale : ((C₂ * r : ℕ) : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ))
    (hf : IsHomogeneousInCube F ι β z (C₂ * r))
    (l : V) (hl : ¬ Within ι z (2 * r) l) :
    pin F (univ \ O₀ ι z r) l ≤
      C * F.pairMeasure (embeddedUniform ι (closedCube z r)) (fun v => if v = l then 1 else 0) /
        √(criticalA r) := by
  let P := embeddedFinset ι (closedCube z (r / 20))
  let α : V → ℝ := fun v => if v = l then 1 else 0
  have hlP : l ∉ P := by
    intro h
    obtain ⟨x,hx,hxl⟩ := (mem_embeddedFinset _ _ _).mp h
    exact hl ⟨x,AppA1Local261GProof.closedCube_mono z (by omega) hx,hxl⟩
  have hzero (x : Site) (hx : x ∈ closedCube z (2 * r)) (v : V) (hv : ι x = some v) : α v = 0 :=
    ite_eq_right fun hvl : v = l => hl ⟨x,hx,hvl ▸ hv⟩
  have h := (hrows F ι z C₂ r α hC₂ hr hscale hf
    (fun v => by unfold α; split <;> norm_num) hzero).2 (fun _ => true)
  have hspin (ξ : {v // v ∉ P} → Bool) :
      (∑ a : {v // v ∉ P}, α a.1 * spin (ξ a)) = spin (ξ ⟨l,hlP⟩) := by
    rw [sum_eq_single (⟨l,hlP⟩ : {v // v ∉ P})]
    · simp [α]
    · intro a _ ha
      rw [show α a.1 = 0 from ite_eq_right (fun e => ha (Subtype.ext e)), zero_mul]
    · simp
  have he : univ \ O₀ ι z r = P := by ext; simp [O₀, P]
  rw [he, pin_eq_gibbsMean F P l hlP, ← funext hspin]
  exact (le_abs_self _).trans h

/-- The far source may be a ghost, including one with no lattice coordinates. -/
theorem source_pin_far {δ : ℝ} (hrows : SourceRows δ) :
    ∃ cstar C : ℝ, 0 < cstar ∧ 1 ≤ C ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V) (ι : Site → Option V)
          (z : Site) (C₂ r : ℕ),
          60 ≤ C₂ → 20 ≤ r → ((C₂ * r : ℕ) : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ) →
          IsHomogeneousInCube F ι β z (C₂ * r) →
          ∀ l, ¬ Within ι z (2 * r) l →
            pin F (univ \ O₀ ι z r) l ≤
              C * F.pairMeasure (embeddedUniform ι (closedCube z r))
                (fun v => if v = l then 1 else 0) / √(criticalA r) := by
  obtain ⟨cstar,C,hc,hC,hev⟩ := hrows
  refine ⟨cstar,C,hc,hC,?_⟩
  filter_upwards [hev] with β hβ
  intro V _ _
  exact source_pin_far_at hβ

end IsingOrderedGap.AppAB4
