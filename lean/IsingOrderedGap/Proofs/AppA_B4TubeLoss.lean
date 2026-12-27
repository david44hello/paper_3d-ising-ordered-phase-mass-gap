-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_B4Erased
public import IsingOrderedGap.Proofs.AppA_B4Proj
public import IsingOrderedGap.Proofs.AppA_B4Surface
public import IsingOrderedGap.Proofs.AppB_B10Tail
public import IsingOrderedGap.Proofs.AppA_A3DSS
import all IsingOrderedGap.Proofs.AppA_A3BandCut

/-! # Appendix A.1, B4. Pair loss from erasing components meeting a tube

LowTemp, Lemma on erasing components at the reserved set. We keep the
initial surviving set arbitrary. All component identities use the
zero-extended pair, including for coincident marks. -/

@[expose] public section

open Filter Topology
open scoped Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppBB10 IsingOrderedGap.AppAFull

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The open cube of radius d about the lattice site x misses T. No
coordinates are required for vertices outside the homogeneous region. -/
def TubeClear (ι : Site → Option V) (T : Finset V) (x : Site) (d : ℕ) : Prop :=
  ∀ q, (∃ v ∈ T, ι q = some v) → d ≤ supDist x q

section Finite

variable [LinearOrder V] (F : FiniteGraph V) (T S : Finset V)

/-- The loss is exactly the mass of the marked component hitting T. -/
theorem erase_pair_loss_eq (i j : V) :
    F.pairDeleted (Finset.univ \ S) i j -
      ∑ U, eraseProb (activeW F) T S U * F.pairDeleted (Finset.univ \ U) i j =
        arm (activeW F) S i j (fun C => ¬ Disjoint C T) := by
  have h := sweep_fixed_loss (activeW_vacantCut F)
    (activeW_vacuum_sum F exists_randomCurrentModel) T.toList i j S
  simp only [activeW_sum_eq_pairDeleted F exists_randomCurrentModel, Finset.mem_toList] at h
  rw [erase_apply, flags, h, arm]
  refine Finset.sum_congr rfl fun C _ => ?_
  simp only [Finset.disjoint_right, not_forall, not_not, exists_prop]

theorem erase_pair_loss_nonneg (i j : V) :
    0 ≤ F.pairDeleted (Finset.univ \ S) i j -
      ∑ U, eraseProb (activeW F) T S U * F.pairDeleted (Finset.univ \ U) i j := by
  rw [erase_pair_loss_eq]
  exact arm_nn (activeW_nonneg F exists_randomCurrentModel) _ _ _ _

theorem erase_pair_loss_le_pair (i j : V) :
    F.pairDeleted (Finset.univ \ S) i j -
      ∑ U, eraseProb (activeW F) T S U * F.pairDeleted (Finset.univ \ U) i j ≤
        F.pair i j := by
  refine (sub_le_self _ (Finset.sum_nonneg fun U _ => mul_nonneg
    (erase_nn (activeW_nonneg F exists_randomCurrentModel) T S U)
    (pairDeleted_bounds F _ i j).1)).trans (pairDeleted_bounds F _ i j).2.1

private lemma erase_bilinear (α γ : V → ℝ) (G : Finset V → V → V → ℝ) :
    (∑ i, ∑ j, α i * γ j * G S i j) -
      ∑ U, eraseProb (activeW F) T S U * (∑ i, ∑ j, α i * γ j * G U i j) =
        ∑ i, ∑ j, α i * γ j * (G S i j - ∑ U, eraseProb (activeW F) T S U * G U i j) := by
  simp only [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun U _ => mul_left_comm _ _ _

/-- Move the erasure expectation through the two endpoint averages. -/
theorem erase_pairMeasure_loss_eq (α γ : V → ℝ) :
    F.pairMeasureDeleted (Finset.univ \ S) α γ -
      ∑ U, eraseProb (activeW F) T S U * F.pairMeasureDeleted (Finset.univ \ U) α γ =
        ∑ i, ∑ j, α i * γ j * (F.pairDeleted (Finset.univ \ S) i j -
          ∑ U, eraseProb (activeW F) T S U * F.pairDeleted (Finset.univ \ U) i j) :=
  erase_bilinear F T S α γ fun U => F.pairDeleted (Finset.univ \ U)

theorem erase_pairMeasure_loss_nonneg (α : V → ℝ) (hα : ∀ i, 0 ≤ α i) :
    0 ≤ F.pairMeasureDeleted (Finset.univ \ S) α α -
      ∑ U, eraseProb (activeW F) T S U * F.pairMeasureDeleted (Finset.univ \ U) α α := by
  rw [erase_pairMeasure_loss_eq]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hα i) (hα j)) (erase_pair_loss_nonneg F T S i j)

theorem erase_pairMeasure_loss_le_pairMeasure (α : V → ℝ) (hα : ∀ i, 0 ≤ α i) :
    F.pairMeasureDeleted (Finset.univ \ S) α α -
      ∑ U, eraseProb (activeW F) T S U * F.pairMeasureDeleted (Finset.univ \ U) α α ≤
        F.pairMeasure α α := by
  rw [erase_pairMeasure_loss_eq]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (erase_pair_loss_le_pair F T S i j) (mul_nonneg (hα i) (hα j))

end Finite

private lemma tube_off_diag (F : FiniteGraph V) (D : Finset V) {i j : V} (hne : i ≠ j) :
    (F.deleteVertices D).pair i j = F.pairDeleted D i j := by
  let J := F.deleteVertices D
  have hz (a b : V) (ha : a ∈ D) (hab : b ≠ a) : J.pair a b = 0 := by
    have h := fg_pairDeleted_eq_zero_of_sep J {a} ∅ a b (by simp) (by simp [hab])
      (by simp) (by simp) (by
        intro x hx _ y _
        rw [Finset.mem_singleton] at hx
        simp [J, FiniteGraph.deleteVertices, hx, ha])
    have hdel : ∀ K : FiniteGraph V, K.deleteVertices ∅ = K := by
      intro K
      cases K
      simp [FiniteGraph.deleteVertices]
    rwa [hdel] at h
  unfold FiniteGraph.pairDeleted
  split
  · rename_i hd
    rcases hd with hi | hj
    · exact hz i j hi hne.symm
    · rw [fg_pair_symm]
      exact hz j i hj hne
  · rfl

/-- In the ordinary subgraph convention the diagonal stays one. Its loss
is zero, whereas the zero-extended convention can charge a diagonal hit. -/
theorem erase_pairMeasure_loss_le_deleted [LinearOrder V] (F : FiniteGraph V) (T S : Finset V)
    (α : V → ℝ) (hα : ∀ i, 0 ≤ α i) :
    (F.deleteVertices (Finset.univ \ S)).pairMeasure α α -
        ∑ U, eraseProb (activeW F) T S U * (F.deleteVertices (Finset.univ \ U)).pairMeasure α α ≤
      F.pairMeasureDeleted (Finset.univ \ S) α α -
        ∑ U, eraseProb (activeW F) T S U * F.pairMeasureDeleted (Finset.univ \ U) α α := by
  rw [erase_pairMeasure_loss_eq, show (F.deleteVertices (Finset.univ \ S)).pairMeasure α α -
      ∑ U, eraseProb (activeW F) T S U * (F.deleteVertices (Finset.univ \ U)).pairMeasure α α = _
      from erase_bilinear F T S α α (fun U => (F.deleteVertices (Finset.univ \ U)).pair)]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hα i) (hα j))
  by_cases hij : i = j
  · subst j
    simp only [fg_pair_self, mul_one, erase_sum (activeW_vacuum_sum F exists_randomCurrentModel),
      sub_self]
    exact erase_pair_loss_nonneg F T S i i
  · simp only [tube_off_diag F _ hij, le_refl]

/-! ### Uniform endpoint averages -/

private lemma tube_average_le {ι : Site → Option V} {B : Finset Site}
    (hne : B.Nonempty) (hemb : ∀ x ∈ B, (ι x).isSome) (f : V → ℝ) {b : ℝ}
    (hf : ∀ x ∈ B, ∀ i, ι x = some i → f i ≤ b) :
    ∑ i, embeddedUniform ι B i * f i ≤ b := by
  calc
    _ ≤ ∑ i, embeddedUniform ι B i * b := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : ∃ x ∈ B, ι x = some i
      · obtain ⟨x,hx,hxi⟩ := hi
        exact mul_le_mul_of_nonneg_left (hf x hx i hxi) (embeddedUniform_nonneg _ _ _)
      · have hz : embeddedUniform ι B i = 0 :=
          Finset.sum_eq_zero fun x hx => ite_eq_right fun hxi => hi ⟨x,hx,hxi⟩
        rw [hz, zero_mul, zero_mul]
    _ = b := by rw [← Finset.sum_mul, embeddedUniform_sum_eq_one ι B hne hemb, one_mul]

/-- The pointwise loss estimate passes to the embedded uniform test,
with the same constant. -/
theorem erase_pairMeasure_loss_of_pairs [LinearOrder V] (F : FiniteGraph V)
    (T S : Finset V) (ι : Site → Option V) (B : Finset Site) {b : ℝ}
    (hne : B.Nonempty) (hemb : ∀ x ∈ B, (ι x).isSome)
    (hp : ∀ x ∈ B, ∀ y ∈ B, ∀ i j, ι x = some i → ι y = some j →
      F.pairDeleted (Finset.univ \ S) i j -
        ∑ U, eraseProb (activeW F) T S U * F.pairDeleted (Finset.univ \ U) i j ≤ b) :
    let α := embeddedUniform ι B
    F.pairMeasureDeleted (Finset.univ \ S) α α -
      ∑ U, eraseProb (activeW F) T S U * F.pairMeasureDeleted (Finset.univ \ U) α α ≤ b := by
  intro α
  rw [erase_pairMeasure_loss_eq]
  simp only [mul_assoc, ← Finset.mul_sum]
  refine tube_average_le hne hemb _ fun x hx i hi =>
    tube_average_le hne hemb _ fun y hy j hj => hp x hx y hy i j hi hj

/-- The intact graph controls even the largest cells. Only the pointwise
upper estimate of A3 is used, so there is no lower-row size cutoff. -/
private lemma tube_intact_cell_le {p C_A M : ℝ} (hp : p < 2)
    (hC_A : 0 < C_A) (hM : 0 < M) (hA : ∀ r, 0 < criticalA r)
    (hratio : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
      criticalA a / criticalA b ≤ C_A * ((b : ℝ) / a) ^ p)
    {F : FiniteGraph V} {ι : Site → Option V} {β : ℝ} {z : Site} {r : ℕ}
    (hf : IsHomogeneousInCube F ι β z (20*r))
    (hpw : ∀ a ∈ closedCube z (6*r), ∀ b ∈ closedCube z (6*r), ∀ i j,
      ι a = some i → ι b = some j → F.pair i j ≤ M * criticalA (max 1 (supDist a b)))
    (x : Site) (u : ℕ) (hu : 1 ≤ u) (hb : bandCell x u ⊆ closedCube z (6*r)) :
    let α := embeddedUniform ι (bandCell x u)
    F.pairMeasure α α ≤ 28 * C_A * M * criticalA u := by
  let B := bandCell x u
  intro α
  have hsub : B ⊆ closedCube z (20*r) :=
    hb.trans (AppA1Local261GProof.closedCube_mono z (by omega))
  have hne : B.Nonempty := Finset.card_pos.mp (by rw [card_bandCell]; positivity)
  have hemb : ∀ w ∈ B, (ι w).isSome := fun w hw => hf.emb_some w (hsub hw)
  unfold FiniteGraph.pairMeasure
  simp only [mul_assoc, ← Finset.mul_sum]
  refine tube_average_le hne hemb _ fun y hy i hi => ?_
  have hrow : (∑ j, α j * F.pair i j) =
      F.pairMeasure (fun v => if v = i then 1 else 0) α := by
    simp [FiniteGraph.pairMeasure, ite_mul]
  rw [hrow, pairMeasure_delta_embeddedUniform_eq F ι β z (20*r) hf B hsub i i,
    card_bandCell]
  let emb (w : Site) := (ι w).getD i
  have he (w : Site) (hw : w ∈ B) : ι w = some (emb w) := by
    have h := hemb w hw
    unfold emb
    cases e : ι w with
    | none => simp [e] at h
    | some v => rfl
  have hcy : B ⊆ closedCube y u := fun w hw =>
    (mem_closedCube_iff_supDist _ _ _).mpr (bandCell_supDist_lt hw hy).le
  have hsum : ∑ w ∈ B, F.pair i (emb w) ≤ M * (28 * C_A * (u : ℝ)^3 * criticalA u) := by
    calc
      _ ≤ ∑ w ∈ B, M * criticalA (max 1 (supDist y w)) :=
        Finset.sum_le_sum fun w hw => hpw y (hb hy) w (hb hw) i (emb w) hi (he w hw)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ hM.le
        exact (Finset.sum_le_sum_of_subset_of_nonneg hcy fun _ _ _ => (hA _).le).trans
          (sum_criticalA_closedCube_le' hp hC_A hA hratio y u hu)
  refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ ((u^3 : ℕ) : ℝ)⁻¹)).trans_eq ?_
  have hu' : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  push_cast
  field_simp

/-! ### A shell about each mark -/

private lemma tube_active_subgraph (F : FiniteGraph V) (S : Finset V) :
    (F.deleteVertices (Finset.univ \ S)).IsSubgraph F := by
  intro i j
  simp only [FiniteGraph.deleteVertices]
  split
  · exact F.nonneg _ _
  · exact le_rfl

private lemma tube_shell_pin_le {F J : FiniteGraph V} {ι : Site → Option V}
    {β : ℝ} {z x : Site} {r d : ℕ} {T : Finset V} {i : V}
    (hf : IsHomogeneousInCube F ι β z (20*r)) (hj : J.IsSubgraph F)
    (hd : 1 ≤ d) (hdr : d ≤ r) (hx : x ∈ closedCube z (19*r))
    (hi : ι x = some i) (hclear : TubeClear ι T x d) :
    J.condMeanOnConst T true (fun σ => spin (σ i)) ≤
      boxMean β (closedCube x (d-1)) (boundaryField β (closedCube x (d-1)) (fun _ => 1)) x := by
  have hsub : closedCube x (d-1) ⊆ closedCube z (20*r-1) := by
    intro q hq
    have := (mem_closedCube_iff_supDist _ _ _).mp hq
    have := (mem_closedCube_iff_supDist _ _ _).mp hx
    have := supDist_triangle_bc q x z
    exact (mem_closedCube_iff_supDist _ _ _).mpr (by omega)
  refine fg_condMeanOnConst_le_boxMean_plus F J ι β z (20*r) (by omega) hf hj
    (closedCube x (d-1)) hsub x (by simp [closedCube, Fintype.mem_piFinset]) i hi T ?_
  intro q hq v hv hvT
  have hdist := (mem_closedCube_iff_supDist _ _ _).mp hq
  rw [supDist_symm_bc] at hdist
  have := hclear q ⟨v,hvT,hv⟩
  omega

private lemma tube_ratio_pred {p C_A : ℝ} (hp : 0 ≤ p) (hC_A : 0 < C_A)
    (hA : ∀ r, 0 < criticalA r)
    (hratio : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
      criticalA a / criticalA b ≤ C_A * ((b : ℝ) / a) ^ p)
    {d : ℕ} (hd : 2 ≤ d) :
    criticalA (d-1) ≤ C_A * (2 : ℝ)^p * criticalA d := by
  have hpred : 1 ≤ d-1 := by omega
  have hd' : (0 : ℝ) < ((d-1 : ℕ) : ℝ) := Nat.cast_pos.mpr hpred
  have hle : (d : ℝ) / ((d-1 : ℕ) : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hd']
    exact_mod_cast (by omega : d ≤ 2 * (d-1))
  exact (div_le_iff₀ (hA d)).mp ((hratio (d-1) d hpred (Nat.sub_le _ _)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle hp) hC_A.le))

/-- The expected decrease of the zero-extended pair averaged over a cell. -/
noncomputable def tubeCellLoss [LinearOrder V] (F : FiniteGraph V) (T S : Finset V)
    (ι : Site → Option V) (u : ℕ) (x : Site) : ℝ :=
  let α := embeddedUniform ι (bandCell x u)
  F.pairMeasureDeleted (Finset.univ \ S) α α -
    ∑ U, eraseProb (activeW F) T S U * F.pairMeasureDeleted (Finset.univ \ U) α α

/-- The finite two-mark input of AppA_B4Confined.arm_hits_le_pin_mul,
with the hit event unfolded to keep the two modules independent. -/
def TubeHitBound : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V] (F : FiniteGraph V)
    (S T : Finset V) (i j : V),
    let J := F.deleteVertices (Finset.univ \ S)
    arm (activeW F) S i j (fun C => ¬ Disjoint C T) ≤
      J.condMeanOnConst T true (fun σ => spin (σ i)) *
      J.condMeanOnConst T true (fun σ => spin (σ j))

/-- One choice of constants works for all surviving sets, targets, marks
and cells. Clearance is required only for the estimates at distance d. -/
theorem tubeLoss_bounds {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) (hhit : TubeHitBound) :
    ∃ cstar C : ℝ, 0 < cstar ∧ 0 < C ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        ∀ {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]
          (F : FiniteGraph V) (ι : Site → Option V) (z : Site) (r : ℕ),
          1 ≤ r → ((20*r : ℕ) : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ) →
          IsHomogeneousInCube F ι β z (20*r) → ∀ T S : Finset V,
          (∀ (d : ℕ), 1 ≤ d → d ≤ r → ∀ x ∈ closedCube z (19*r), ∀ y ∈ closedCube z (19*r),
            ∀ i j, ι x = some i → ι y = some j → TubeClear ι T x d → TubeClear ι T y d →
              F.pairDeleted (Finset.univ \ S) i j -
                ∑ U, eraseProb (activeW F) T S U * F.pairDeleted (Finset.univ \ U) i j ≤
                C * criticalA d) ∧
          (∀ (u : ℕ) (x : Site), 1 ≤ u → bandCell x u ⊆ closedCube z (6*r) →
            tubeCellLoss F T S ι u x ≤ C * criticalA u ∧
            ∀ d, 1 ≤ d → d ≤ r → (∀ y ∈ bandCell x u, TubeClear ι T y d) →
              tubeCellLoss F T S ι u x ≤ C * criticalA d) := by
  let p := (1 + 2 * Δ) / 2
  let p' := (2 * Δ + 3 / 2) / 2
  have hp : 1 < p := by dsimp [p]; linarith [h.critical.delta_gt]
  have hpΔ : p < 2 * Δ := by dsimp [p]; linarith [h.critical.delta_gt]
  have hΔp : 2 * Δ < p' := by dsimp [p']; linarith [h.critical.delta_lt]
  have hp' : p' < 3 / 2 := by dsimp [p']; linarith [h.critical.delta_lt]
  obtain ⟨c_A,C_A,hc_A,hC_A,_,hrat⟩ :=
    h.critical.critical_pair_bounds p p' hp hpΔ hΔp hp'
  have hA := h.critical.criticalA_pos
  have hr := fun a b ha hab => (hrat a b ha hab).2
  obtain ⟨c₁,_,L,hc₁,_,hL,hloc⟩ := h.upstream.local_est.exists_cstar
  obtain ⟨c₂,_,M,_,_,_,hc₂,_,hM,_,_,_,hhom⟩ :=
    hom15_cell_bounds h hp (hpΔ.trans hΔp) hp' hc_A hC_A hrat
  let C := max (criticalA 1)⁻¹ (max (L^2 * (C_A * (2 : ℝ)^p')) (28*C_A*M))
  have hC : 0 < C := (inv_pos.mpr (hA 1)).trans_le (le_max_left _ _)
  have hfar : L^2 * (C_A * (2 : ℝ)^p') ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hnear : 28*C_A*M ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨min c₁ c₂,C,lt_min hc₁ hc₂,hC,?_⟩
  filter_upwards [hloc,hhom] with β hl hh
  intro V _ _ _ F ι z r hr1 hscale hf T S
  have h15 := (Nat.cast_le.mpr (by omega : 15*r ≤ 20*r)).trans
    (hscale.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)))
  have hpw := (hh.2 F ι z r hr1 h15 (isHomogeneousInCube_mono (by omega)
    (AppA1Local261GProof.closedCube_mono z (by omega)) hf)).1
  let J := F.deleteVertices (Finset.univ \ S)
  have hj : J.IsSubgraph F := tube_active_subgraph F S
  have hpair (d : ℕ) (hd : 1 ≤ d) (hdr : d ≤ r) (x : Site) (hx : x ∈ closedCube z (19*r))
      (y : Site) (hy : y ∈ closedCube z (19*r)) (i j : V) (hi : ι x = some i)
      (hj' : ι y = some j) (hcx : TubeClear ι T x d) (hcy : TubeClear ι T y d) :
      F.pairDeleted (Finset.univ \ S) i j -
        ∑ U, eraseProb (activeW F) T S U * F.pairDeleted (Finset.univ \ U) i j ≤
        C * criticalA d := by
    by_cases hd1 : d = 1
    · subst d
      refine ((erase_pair_loss_le_pair F T S i j).trans (fg_pair_le_one F i j)).trans ?_
      rw [← div_le_iff₀ (hA 1), one_div]
      exact le_max_left _ _
    have h2 : 2 ≤ d := by omega
    have hscale' := (Nat.cast_le.mpr (by omega : d-1 ≤ 20*r)).trans
      (hscale.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)))
    have hpin (q : Site) (hq : q ∈ closedCube z (19*r)) (v : V) (hv : ι q = some v)
        (hc : TubeClear ι T q d) :
        J.condMeanOnConst T true (fun σ => spin (σ v)) ≤ L * √(criticalA (d-1)) :=
      (tube_shell_pin_le hf hj hd hdr hq hv hc).trans (hl.1 q (d-1) (by omega) hscale').2
    rw [erase_pair_loss_eq]
    refine (hhit F S T i j).trans ((mul_le_mul (hpin x hx i hi hcx) (hpin y hy j hj' hcy)
      (fg_condMeanOnConst_nonneg J T j) (by positivity)).trans ?_)
    rw [← sq, mul_pow, Real.sq_sqrt (hA _).le]
    refine (mul_le_mul_of_nonneg_left (tube_ratio_pred (by linarith : 0 ≤ p') hC_A hA hr h2)
      (sq_nonneg L)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hfar (hA _).le
  refine ⟨hpair, ?_⟩
  intro u x hu hb
  have hs : bandCell x u ⊆ closedCube z (19*r) :=
    hb.trans (AppA1Local261GProof.closedCube_mono z (by omega))
  constructor
  · exact (erase_pairMeasure_loss_le_pairMeasure F T S _ (embeddedUniform_nonneg ι _)).trans
      ((tube_intact_cell_le (by linarith : p' < 2) hC_A hM hA hr hf hpw x u hu hb).trans
        (mul_le_mul_of_nonneg_right hnear (hA u).le))
  · intro d hd hdr hclear
    refine erase_pairMeasure_loss_of_pairs F T S ι (bandCell x u)
      (Finset.card_pos.mp (by rw [card_bandCell]; positivity)) (fun q hq =>
        hf.emb_some q (AppA1Local261GProof.closedCube_mono z (by omega) (hs hq))) ?_
    exact fun a ha b hb i j hi hj =>
      hpair d hd hdr a (hs ha) b (hs hb) i j hi hj (hclear a ha) (hclear b hb)

/-! ### The graph used by the protected band loss -/

/-- Every state of positive mass has lost all sites of the reserved set. -/
theorem eraseProb_subset_sdiff {W : Law V} {Ψ : V → V → Finset V → ℝ} {Z : Finset V → ℝ}
    (cut : VacantCut W Ψ Z) (hw : Positive W) (hn : Normalized W)
    {T S U : Finset V} (hu : eraseProb W T S U ≠ 0) : U ⊆ S \ T := by
  intro i hi
  by_contra h
  have hz : arm W S i i (fun C => all V C ∧ Disjoint C T) = 0 := by
    refine Finset.sum_eq_zero fun C _ => ?_
    split
    · rename_i hc
      by_contra hne
      obtain ⟨hic,_,hcs⟩ := cut.support hne
      exact h (Finset.mem_sdiff.mpr ⟨hcs hic, Finset.disjoint_left.mp hc.2 hic⟩)
    · rfl
  have ha := (erase_arm cut hn T S i i (all V)).trans hz
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun R _ =>
    mul_nonneg (erase_nn hw T S R) (arm_nn hw R i i (all V)))).mp ha U (Finset.mem_univ _)
  rw [arm_all, hn U i hi, mul_one] at he
  exact hu he

/-- The isolation hypothesis of the protected predictions and band cut. -/
theorem eraseProb_isolates [LinearOrder V] (F : FiniteGraph V) {T S U : Finset V}
    (hu : eraseProb (activeW F) T S U ≠ 0) :
    ∀ a ∈ T, ∀ b, (F.deleteVertices (Finset.univ \ U)).J a b = 0 := by
  have hs := eraseProb_subset_sdiff (activeW_vacantCut F)
    (activeW_nonneg F exists_randomCurrentModel) (activeW_vacuum_sum F exists_randomCurrentModel) hu
  intro a ha b
  have h : a ∉ U := fun ha' => (Finset.mem_sdiff.mp (hs ha')).2 ha
  simp [FiniteGraph.deleteVertices,h]

/-- Restoring vertices, for example a previously exposed component, can
only decrease the loss on the retained grid. -/
theorem protectedBandLoss_active_anti (hA : ∀ r, 0 < criticalA r)
    (F : FiniteGraph V) (ι : Site → Option V) (z : Site) (m : ℕ) (T : Finset V) (κ : ℝ)
    {S U : Finset V} (hsu : S ⊆ U) :
    protectedBandLoss F (F.deleteVertices (Finset.univ \ U)) ι z m T κ ≤
      protectedBandLoss F (F.deleteVertices (Finset.univ \ S)) ι z m T κ := by
  have hsub : (F.deleteVertices (Finset.univ \ S)).IsSubgraph
      (F.deleteVertices (Finset.univ \ U)) := by
    intro a b
    by_cases ha : a ∈ S
    · by_cases hb : b ∈ S
      · simp [FiniteGraph.deleteVertices, ha, hb, hsu ha, hsu hb]
      · exact le_trans (by simp [FiniteGraph.deleteVertices, hb] : _ ≤ (0 : ℝ))
          ((F.deleteVertices (Finset.univ \ U)).nonneg a b)
    · exact le_trans (by simp [FiniteGraph.deleteVertices, ha] : _ ≤ (0 : ℝ))
        ((F.deleteVertices (Finset.univ \ U)).nonneg a b)
  unfold protectedBandLoss
  refine add_le_add le_rfl (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
      div_le_div_of_nonneg_right (sub_le_sub_left ?_ _) (hA _).le) (by positivity))
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (fg_pair_mono hsub a b)
      (mul_nonneg (embeddedUniform_nonneg ι _ a) (embeddedUniform_nonneg ι _ b))

/-- The same bounds apply to every cell of any smaller concentric grid. -/
theorem tubeLoss_grid_bounds {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) (hhit : TubeHitBound) :
    ∃ cstar C : ℝ, 0 < cstar ∧ 0 < C ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        ∀ {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]
          (F : FiniteGraph V) (ι : Site → Option V) (z : Site) (r : ℕ),
          1 ≤ r → ((20*r : ℕ) : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ) →
          IsHomogeneousInCube F ι β z (20*r) → ∀ T S : Finset V,
          ∀ m, m ≤ r → ∀ u, 1 ≤ u → ∀ x ∈ bandGridCorners z m u,
            tubeCellLoss F T S ι u x ≤ C * criticalA u ∧
            ∀ d, 1 ≤ d → d ≤ r → (∀ y ∈ bandCell x u, TubeClear ι T y d) →
              tubeCellLoss F T S ι u x ≤ C * criticalA d := by
  obtain ⟨cstar,C,hc,hC,hev⟩ := tubeLoss_bounds h hhit
  refine ⟨cstar,C,hc,hC,hev.mono fun β hβ => ?_⟩
  intro V _ _ _ F ι z r hr hscale hf T S m hm u hu x hx
  refine (hβ F ι z r hr hscale hf T S).2 u x hu ?_
  exact (Finset.mem_filter.mp hx).2.2.trans (Finset.sdiff_subset.trans
    (AppA1Local261GProof.closedCube_mono z (by omega)))

/-- Transfer the bound to the ordinary pair convention in the surface sum. -/
theorem expectedBandCellLoss_le_tubeCellLoss [LinearOrder V] (F : FiniteGraph V)
    (T S : Finset V) (ι : Site → Option V) (u : ℕ) (x : Site) :
    expectedBandCellLoss (F.deleteVertices (Finset.univ \ S))
      (fun U => F.deleteVertices (Finset.univ \ U)) (eraseProb (activeW F) T S) ι u x ≤
        tubeCellLoss F T S ι u x := by
  simp only [expectedBandCellLoss, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    erase_sum (activeW_vacuum_sum F exists_randomCurrentModel), one_mul]
  exact erase_pairMeasure_loss_le_deleted F T S _ (embeddedUniform_nonneg ι _)

/-- LowTemp, erasure at the reserved set. The surface hypothesis counts
sites near both sides of the tube. The second conclusion allows the
restoration of an exposed component as in the protected change of endpoint.
Taking S to be the initial active set minus that component gives the cost
used in the second cut. -/
theorem tubeLoss_protected {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) (hhit : TubeHitBound) :
    ∃ cstar : ℝ, 0 < cstar ∧ ∀ κ : ℝ, 0 < κ → ∀ s : ℝ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        ∀ {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]
          (F : FiniteGraph V) (ι : Site → Option V) (z : Site) (m : ℕ),
          1 ≤ m → ((20*m : ℕ) : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ) →
          IsHomogeneousInCube F ι β z (20*m) → ∀ T : Finset V,
          (∀ r, 1 ≤ r → r ≤ 2*m →
            ((tubeBoundaryLayer (fun t => ∃ v ∈ T, ι t = some v) z m r).card : ℝ) ≤
              s * (m : ℝ)^2 * r) →
          let K := fun U => protectedBandLoss F (F.deleteVertices (Finset.univ \ U)) ι z m T κ
          ∀ S : Finset V,
            (∑ U, eraseProb (activeW F) T S U * (K U - K S)) ≤ C ∧
            ∀ D : Finset V, (∑ U, eraseProb (activeW F) T S U * K (U ∪ D)) ≤ K S + C := by
  obtain ⟨cstar,a,hc,ha,hev⟩ := tubeLoss_grid_bounds h hhit
  refine ⟨cstar,hc,?_⟩
  intro κ hκ s
  obtain ⟨C,hC,hsurf⟩ := exists_protectedBandLoss_increment_bound h.critical ha.le hκ s
  refine ⟨C,hC,hev.mono fun β hβ => ?_⟩
  intro V _ _ _ F ι z m hm hscale hf T hs K S
  have hgrid := hβ F ι z m hm hscale hf T S m le_rfl
  have hinc : (∑ U, eraseProb (activeW F) T S U * (K U - K S)) ≤ C := by
    refine hsurf F (F.deleteVertices (Finset.univ \ S))
      (fun U => F.deleteVertices (Finset.univ \ U)) (eraseProb (activeW F) T S)
      ι z m T hm hs ?_ ?_
    · intro u hu _ x hx
      exact (expectedBandCellLoss_le_tubeCellLoss F T S ι u x).trans
        (hgrid u hu x (Finset.mem_filter.mp hx).1).1
    · intro u d hu hud hdm x hx hclear
      exact (expectedBandCellLoss_le_tubeCellLoss F T S ι u x).trans
        ((hgrid u hu x (Finset.mem_filter.mp hx).1).2 d (hu.trans hud) hdm hclear)
  refine ⟨hinc, fun D => ?_⟩
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    erase_sum (activeW_vacuum_sum F exists_randomCurrentModel), one_mul] at hinc
  rw [add_comm]
  refine le_trans (Finset.sum_le_sum fun U _ => ?_) (sub_le_iff_le_add.mp hinc)
  exact mul_le_mul_of_nonneg_left (protectedBandLoss_active_anti h.critical.criticalA_pos
    F ι z m T κ Finset.subset_union_left) (erase_nn (activeW_nonneg F exists_randomCurrentModel) _ _ _)

end IsingOrderedGap.AppAB4
