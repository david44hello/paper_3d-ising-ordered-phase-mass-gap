-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_A6GhostBounds

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppAB4

open Filter Topology IsingOrderedGap.AppAFull IsingOrderedGap.AppAB6 IsingOrderedGap.AppBB10

/-!
Upper bound for the separated components in the bridge step
(Therm, Lemma 8.2 and LowTemp (A.3)). A vacancy deletes the interactions
on incident bonds. Its density therefore uses spins on both endpoints.
A6 controls these two neighbourhoods even after arbitrary prior deletions.
-/

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### From assignment probabilities to nonnegative observables -/

private lemma expect_split (J : FiniteGraph V) {I : Type} [DecidableEq I] (X : (V → Bool) → I)
    (f : (V → Bool) → ℝ) :
    J.expect f = ∑ i ∈ Finset.univ.image X, J.expect (fun σ => if X σ = i then f σ else 0) := by
  unfold FiniteGraph.expect gibbsMean
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single_of_mem (X σ) (Finset.mem_image_of_mem X (Finset.mem_univ σ))]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]

-- Integrate a bound on each fiber of a finite-valued observation X.
private lemma expect_mul_of_fibers (J : FiniteGraph V) {I : Type} [DecidableEq I]
    (X : (V → Bool) → I)
    (f g : (V → Bool) → ℝ) (K : ℝ)
    (hn : ∀ σ, 0 ≤ f σ) (hd : ∀ σ τ, X σ = X τ → f σ = f τ)
    (h : ∀ i, J.expect (fun σ => if X σ = i then g σ else 0) ≤
      K * J.expect (fun σ => if X σ = i then 1 else 0)) :
    J.expect (fun σ => f σ * g σ) ≤ K * J.expect f := by
  rw [expect_split J X _, expect_split J X f, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hi
  have hmul (g' : (V → Bool) → ℝ) :
      J.expect (fun σ => if X σ = X τ then f σ * g' σ else 0) =
        f τ * J.expect (fun σ => if X σ = X τ then g' σ else 0) := by
    unfold FiniteGraph.expect gibbsMean
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    dsimp only
    split
    · rename_i he
      rw [hd σ τ he, mul_left_comm]
    · simp
  have h1 := hmul (fun _ => 1)
  simp only [mul_one] at h1
  rw [hmul g, h1, mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (h (X τ)) (hn τ)

/-- The upper half of the A6 estimate on a fixed graph. The exterior
event can include arbitrary vertices outside the embedded lattice patch. -/
def AssignmentUpper (J : FiniteGraph V) (ι : Site → Option V)
    (B U : Finset Site) (K : ℝ) : Prop :=
  ∀ (α : Site → Bool) (E : (V → Bool) → Prop),
    (∀ σ τ : V → Bool, (∀ v, ¬ (∃ x ∈ U, ι x = some v) → σ v = τ v) → (E σ ↔ E τ)) →
    J.expect (fun σ => if innerCubeEvent ι B α σ ∧ E σ then 1 else 0) ≤
      K * J.expect (fun σ => if innerCubeEvent ι B α σ then 1 else 0) *
        J.expect (fun σ => if E σ then 1 else 0)

variable {F J : FiniteGraph V} {ι : Site → Option V} {B U : Finset Site} {K : ℝ}

/-- A positive observable on each of the two supports costs the same
factor as an assignment and an exterior event. -/
theorem AssignmentUpper.expect_mul_le (h : AssignmentUpper J ι B U K)
    (hB : ∀ x ∈ B, (ι x).isSome) (f g : (V → Bool) → ℝ)
    (hf : ∀ σ, 0 ≤ f σ) (hg : ∀ σ, 0 ≤ g σ)
    (hfi : ∀ σ τ : V → Bool, (∀ x ∈ B, ∀ v, ι x = some v → σ v = τ v) → f σ = f τ)
    (hgo : ∀ σ τ : V → Bool, (∀ v, ¬ (∃ x ∈ U, ι x = some v) → σ v = τ v) → g σ = g τ) :
    J.expect (fun σ => f σ * g σ) ≤ K * J.expect f * J.expect g := by
  let X (σ : V → Bool) (x : B) := σ ((ι x.1).get (hB x.1 x.2))
  have hfd : ∀ σ τ, X σ = X τ → f σ = f τ := by
    intro σ τ he
    apply hfi σ τ
    intro x hx v hv
    have hv' : v = (ι x).get (hB x hx) :=
      Option.some.inj (hv.symm.trans (Option.some_get _).symm)
    rw [hv']
    exact congrFun he ⟨x, hx⟩
  rw [mul_right_comm K]
  apply expect_mul_of_fibers J X f g _ hf hfd
  intro i
  let α (x : Site) := if hx : x ∈ B then i ⟨x, hx⟩ else true
  have he (σ : V → Bool) : X σ = i ↔ innerCubeEvent ι B α σ := by
    constructor
    · intro hx x hxB v hv
      have hv' : v = (ι x).get (hB x hxB) :=
        Option.some.inj (hv.symm.trans (Option.some_get _).symm)
      rw [hv']
      simpa only [α, dite_eq_left hxB] using congrFun hx ⟨x, hxB⟩
    · intro hx
      funext ⟨x, hxB⟩
      simpa only [α, dite_eq_left hxB] using
        hx x hxB ((ι x).get (hB x hxB)) (Option.some_get _).symm
  let p (σ : V → Bool) : ℝ := if X σ = i then 1 else 0
  have hext := expect_mul_of_fibers J g g p (K * J.expect p) hg (fun _ _ h => h)
  have hbound : J.expect (fun σ => g σ * p σ) ≤ K * J.expect p * J.expect g := by
    apply hext
    intro t
    have ht := h α (fun σ => g σ = t) (fun σ τ heq => by rw [hgo σ τ heq])
    simpa only [p, he, ← ite_and, and_comm] using ht
  simpa only [p, mul_ite, mul_one, mul_zero, mul_right_comm K (J.expect g)] using hbound

/-! ### Exact deletion factors -/

/-- Exponential of the negative interaction on all bonds incident to D.
Isolated vertices still have spins in the ambient configuration space. -/
noncomputable def vacancyWeight (J : FiniteGraph V) (D : Finset V) (σ : V → Bool) : ℝ :=
  weight (fun u v => if u ∈ D ∨ v ∈ D then -J.J u v else 0) 0 σ

theorem vacancyWeight_pos (J : FiniteGraph V) (D : Finset V) (σ : V → Bool) :
    0 < vacancyWeight J D σ := weight_pos _ _ _

private lemma weight_mul_vacancyWeight (J : FiniteGraph V) (D : Finset V) (σ : V → Bool) :
    weight J.J 0 σ * vacancyWeight J D σ = weight (J.deleteVertices D).J 0 σ := by
  simp only [vacancyWeight, weight, ← Real.exp_add, interaction, Pi.zero_apply,
    zero_mul, Finset.sum_const_zero, add_zero, ← mul_add, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [FiniteGraph.deleteVertices]
  split <;> simp

theorem expect_vacancyWeight (J : FiniteGraph V) (D : Finset V) :
    J.expect (vacancyWeight J D) = currentZ (J.deleteVertices D) / currentZ J := by
  have h2 : (2 : ℝ) ^ (-(Fintype.card V : ℤ)) ≠ 0 := by positivity
  change gibbsMean J.J 0 _ = _
  simp only [gibbsMean, weight_mul_vacancyWeight, currentZ,
    mul_div_mul_left _ _ h2, partitionFn]

/-- Only the spins on endpoints of nonzero incident bonds are read. -/
theorem vacancyWeight_congr (J : FiniteGraph V) (D : Finset V) {σ τ : V → Bool}
    (h : ∀ u ∈ D, ∀ v, J.J u v ≠ 0 → σ u = τ u ∧ σ v = τ v) :
    vacancyWeight J D σ = vacancyWeight J D τ := by
  simp only [vacancyWeight, weight, interaction, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero]
  congr 2
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases hz : J.J u v = 0
  · simp [hz]
  split
  · rename_i huv
    rcases huv with hu | hv
    · obtain ⟨hu', hv'⟩ := h u hu v hz
      rw [hu', hv']
    · obtain ⟨hv', hu'⟩ := h v hv u (by rwa [J.symm])
      rw [hu', hv']
  · simp

private lemma vacancyWeight_delete (J : FiniteGraph V) {C D : Finset V}
    (hdis : Disjoint C D) (hbond : ∀ u ∈ C, ∀ v ∈ D, J.J u v = 0) :
    vacancyWeight (J.deleteVertices C) D = vacancyWeight J D := by
  have heq : (fun u v => if u ∈ D ∨ v ∈ D then -(J.deleteVertices C).J u v else 0) =
      fun u v => if u ∈ D ∨ v ∈ D then -J.J u v else 0 := by
    funext u v
    simp only [FiniteGraph.deleteVertices]
    split
    · rename_i hd
      split
      · rename_i hc
        rcases hc with hu | hv <;> rcases hd with hu' | hv'
        · exact (Finset.disjoint_left.mp hdis hu hu').elim
        · rw [hbond u hu v hv']
        · rw [J.symm, hbond v hv u hu']
        · exact (Finset.disjoint_left.mp hdis hv hv').elim
      · rfl
    · rfl
  unfold vacancyWeight
  rw [heq]

/-- With no bond between the components, each deleted bond is counted once. -/
theorem expect_vacancyWeight_mul (J : FiniteGraph V) {C D : Finset V}
    (hdis : Disjoint C D) (hbond : ∀ u ∈ C, ∀ v ∈ D, J.J u v = 0) :
    J.expect (fun σ => vacancyWeight J C σ * vacancyWeight J D σ) =
      currentZ ((J.deleteVertices C).deleteVertices D) / currentZ J := by
  have h2 : (2 : ℝ) ^ (-(Fintype.card V : ℤ)) ≠ 0 := by positivity
  rw [← vacancyWeight_delete J hdis hbond]
  change gibbsMean J.J 0 _ = _
  simp only [gibbsMean, ← mul_assoc, weight_mul_vacancyWeight,
    currentZ, mul_div_mul_left _ _ h2, partitionFn]

/-! ### Geometric separation of the two incident bond sets -/

variable {β : ℝ} {z : Site} {R : ℕ} {C D : Finset V}

/-- Every vertex of the component has an inner lattice representative. -/
def InnerArm (ι : Site → Option V) (z : Site) (R : ℕ) : Event V :=
  fun C => ∀ u ∈ C, ∃ x ∈ openCube z (8 * R), ι x = some u

/-- The outer component avoids the whole closed middle cube, with no
restriction on the existence of lattice representatives farther out. -/
def OuterArm (ι : Site → Option V) (z : Site) (R : ℕ) : Event V :=
  fun D => ∀ v ∈ D, ¬ ∃ y ∈ closedCube z (16 * R), ι y = some v

omit [Fintype V] [DecidableEq V] in
lemma InnerArm.mono {A : Finset V} (h : InnerArm ι z R A) (hc : C ⊆ A) : InnerArm ι z R C :=
  fun u hu => h u (hc hu)

omit [Fintype V] [DecidableEq V] in
lemma OuterArm.mono {A : Finset V} (h : OuterArm ι z R A) (hd : D ⊆ A) : OuterArm ι z R D :=
  fun v hv => h v (hd hv)

private lemma dist_lt_of_open {x : Site} {L : ℕ} (hL : 1 ≤ L) (hx : x ∈ openCube z L) :
    supDist x z < L := by
  simp only [openCube, Fintype.mem_piFinset, Finset.mem_Ioo] at hx
  unfold supDist supNorm
  refine (Finset.sup_lt_iff (show 0 < L from hL)).mpr fun i _ => ?_
  have hi := hx i
  simp only [Pi.sub_apply]
  omega

-- Every nonzero coupling from the open cube ends in its closed cube.
private lemma bond_endpoint (hhom : IsHomogeneousInCube F ι β z (20 * R))
    (hJF : J.IsSubgraph F) {L : ℕ} (hL : 1 ≤ L) (hle : L ≤ 20 * R)
    {x : Site} (hx : x ∈ openCube z L) {u v : V} (hu : ι x = some u)
    (hb : J.J u v ≠ 0) : ∃ y ∈ closedCube z L, ι y = some v := by
  have hx' := dist_lt_of_open hL hx
  have hn : F.J u v ≠ 0 := ((lt_of_le_of_ne (J.nonneg u v) (Ne.symm hb)).trans_le
    (hJF u v)).ne'
  rw [hhom.interior_bonds x (hx'.trans_le hle) u hu v] at hn
  split at hn
  · rename_i he
    obtain ⟨y, _, hy, hadj⟩ := he
    exact ⟨y, AppA1Local261GProof.adjacent_mem_closedCube_of_pred hL
      (AppA1Local261GProof.mem_closedCube_of_supDist_le (by omega : supDist x z ≤ L - 1))
      hadj, hy⟩
  · exact (hn rfl).elim

/-- Factorize two deletions on any subgraph using the actual assignment
bound there. Homogeneity is required only of the ambient graph. -/
theorem AssignmentUpper.vacancy_ratio (h :
    AssignmentUpper J ι (closedCube z (8 * R)) (openCube z (16 * R)) K)
    (hR : 1 ≤ R) (hhom : IsHomogeneousInCube F ι β z (20 * R)) (hJF : J.IsSubgraph F)
    (hc : InnerArm ι z R C) (hd : OuterArm ι z R D) :
    currentZ ((J.deleteVertices C).deleteVertices D) / currentZ J ≤
      K * (currentZ (J.deleteVertices C) / currentZ J) *
        (currentZ (J.deleteVertices D) / currentZ J) := by
  have sub : closedCube z (8 * R) ⊆ closedCube z (16 * R) :=
    AppA1Local261GProof.closedCube_mono z (by omega)
  have hinner (u : V) (hu : u ∈ C) : ∃ x ∈ closedCube z (8 * R), ι x = some u := by
    obtain ⟨x, hx, he⟩ := hc u hu
    exact ⟨x, AppA1Local261GProof.mem_closedCube_of_supDist_le
      (dist_lt_of_open (by omega) hx).le, he⟩
  have hnear (u : V) (hu : u ∈ C) (v : V) (hv : J.J u v ≠ 0) :
      ∃ y ∈ closedCube z (8 * R), ι y = some v := by
    obtain ⟨x, hx, he⟩ := hc u hu
    exact bond_endpoint hhom hJF (by omega) (by omega) hx he hv
  have hdis : Disjoint C D := by
    refine Finset.disjoint_left.mpr fun u hu hd' => ?_
    obtain ⟨x, hx, he⟩ := hinner u hu
    exact hd u hd' ⟨x, sub hx, he⟩
  have hbond : ∀ u ∈ C, ∀ v ∈ D, J.J u v = 0 := by
    intro u hu v hv
    by_contra hn
    obtain ⟨y, hy, he⟩ := hnear u hu v hn
    exact hd v hv ⟨y, sub hy, he⟩
  rw [← expect_vacancyWeight_mul J hdis hbond, ← expect_vacancyWeight, ← expect_vacancyWeight]
  refine h.expect_mul_le (fun x hx => hhom.emb_some x
    (AppA1Local261GProof.closedCube_mono z (by omega : 8 * R ≤ 20 * R) hx)) _ _
    (fun σ => (vacancyWeight_pos _ _ σ).le) (fun σ => (vacancyWeight_pos _ _ σ).le) ?_ ?_
  · intro σ τ he
    refine vacancyWeight_congr J C fun u hu v hv => ?_
    obtain ⟨x, hx, hux⟩ := hinner u hu
    obtain ⟨y, hy, hvy⟩ := hnear u hu v hv
    exact ⟨he x hx u hux, he y hy v hvy⟩
  · intro σ τ he
    refine vacancyWeight_congr J D fun v hv u hu => ⟨he v ?_, he u ?_⟩
    · rintro ⟨y, hy, hvy⟩
      exact hd v hv ⟨y, AppA1Local261GProof.mem_closedCube_of_supDist_le
        (dist_lt_of_open (by omega) hy).le, hvy⟩
    · rintro ⟨x, hx, hux⟩
      exact hd v hv (bond_endpoint hhom hJF (by omega) (by omega) hx hux
        (by rwa [J.symm]))

/-! ### Active sets and marked components -/

private lemma erase_active_graph (F : FiniteGraph V) (S C : Finset V) :
    (F.deleteVertices (Finset.univ \ S)).deleteVertices C =
      F.deleteVertices (Finset.univ \ (S \ C)) := by
  have hext : ∀ G H : FiniteGraph V, G.J = H.J → G = H := by
    rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h
    dsimp only at h
    cases h
    rfl
  apply hext
  funext u v
  by_cases hu : u ∈ C <;> by_cases hv : v ∈ C <;>
    simp [FiniteGraph.deleteVertices, hu, hv]

theorem activeZ_separated (F : FiniteGraph V) (S : Finset V)
    (hR : 1 ≤ R) (hhom : IsHomogeneousInCube F ι β z (20 * R))
    (h : AssignmentUpper (F.deleteVertices (Finset.univ \ S)) ι
      (closedCube z (8 * R)) (openCube z (16 * R)) K)
    (hc : InnerArm ι z R C) (hd : OuterArm ι z R D) :
    activeZ F ((S \ C) \ D) / activeZ F S ≤
      K * (activeZ F (S \ C) / activeZ F S) * (activeZ F (S \ D) / activeZ F S) := by
  have hsub : (F.deleteVertices (Finset.univ \ S)).IsSubgraph F := by
    intro u v
    simp only [FiniteGraph.deleteVertices]
    split
    · exact F.nonneg _ _
    · exact le_rfl
  simpa only [activeZ, erase_active_graph] using h.vacancy_ratio hR hhom hsub hc hd

variable [LinearOrder V]

private lemma active_nonneg (F : FiniteGraph V) : Positive (activeW F) := by
  intro S x y C
  rw [(activeW_vacantCut F).weight]
  exact ite_nonneg (div_nonneg (mul_nonneg (Ψ_pair_nonneg F x y C)
    (sq_nonneg _)) (sq_nonneg _)) le_rfl

/-- Pass from the one-copy partition comparison to the two-current
component comparison. There is no division by a component mass. -/
theorem joint_le_of_vacancy_ratio (F : FiniteGraph V) (S : Finset V) (x u a v : V)
    (h : activeZ F ((S \ C) \ D) / activeZ F S ≤
      K * (activeZ F (S \ C) / activeZ F S) * (activeZ F (S \ D) / activeZ F S)) :
    joint (activeW F) S x u a v C D ≤
      K ^ 2 * (activeW F S x u C * activeW F S a v D) := by
  have hr : activeZ F ((S \ C) \ D) / activeZ F (S \ C) ≤
      K * (activeZ F (S \ D) / activeZ F S) := by
    rw [div_le_iff₀ (activeZ_pos F (S \ C))]
    refine ((div_le_iff₀ (activeZ_pos F S)).mp h).trans_eq ?_
    have hs := activeZ_pos F S
    field_simp
  rw [joint, mul_left_comm (K ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (active_nonneg F _ _ _ _)
  by_cases hw : activeW F (S \ C) a v D = 0
  · rw [hw]
    exact mul_nonneg (sq_nonneg _) (active_nonneg F _ _ _ _)
  have ht := (activeW_vacantCut F).support hw
  have hs : a ∈ D ∧ v ∈ D ∧ D ⊆ S := ⟨ht.1, ht.2.1, ht.2.2.trans Finset.sdiff_subset⟩
  rw [(activeW_vacantCut F).weight, (activeW_vacantCut F).weight, ite_eq_left ht,
    ite_eq_left hs, mul_div_assoc, mul_div_assoc, ← div_pow, ← div_pow,
    mul_left_comm (K ^ 2), ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (div_nonneg (activeZ_pos F _).le (activeZ_pos F _).le) hr 2) (Ψ_pair_nonneg F _ _ _)

/-- Pointwise reverse comparison at fixed marks, uniform in prior deletions. -/
theorem joint_le_mul_of_assignmentUpper (F : FiniteGraph V) (S : Finset V) (x u a v : V)
    (hR : 1 ≤ R) (hhom : IsHomogeneousInCube F ι β z (20 * R))
    (h : AssignmentUpper (F.deleteVertices (Finset.univ \ S)) ι
      (closedCube z (8 * R)) (openCube z (16 * R)) K)
    (hc : InnerArm ι z R C) (hd : OuterArm ι z R D) :
    joint (activeW F) S x u a v C D ≤
      K ^ 2 * (activeW F S x u C * activeW F S a v D) :=
  joint_le_of_vacancy_ratio F S x u a v (activeZ_separated F S hR hhom h hc hd)

/-! ### Uniform comparison and the bridge step -/

/-- The separated-arm upper bound at one temperature, simultaneously
for all homogeneous patches at the indicated scale and all active sets. -/
structure BridgeSeparation (β L K : ℝ) : Prop where
  one_le : 1 ≤ K
  compare : ∀ {U : Type} [Fintype U] [DecidableEq U] [LinearOrder U]
    (F : FiniteGraph U) (S : Finset U) (x u a v : U)
    {ι : Site → Option U} {z : Site} {R : ℕ} {C D : Finset U},
    1 ≤ R → ((20 * R : ℕ) : ℝ) ≤ L → IsHomogeneousInCube F ι β z (20 * R) →
    InnerArm ι z R C → OuterArm ι z R D →
    joint (activeW F) S x u a v C D ≤ K * (activeW F S x u C * activeW F S a v D)

/-- A6 derives the assignment estimate on every subgraph from the local
log-odds input. Its factor exp(2 C_sep) is squared for the two currents. -/
theorem bridgeSeparation_of_local {δ : ℝ} (hloc : LocalOrderedInputs δ) :
    ∃ cstar C_sep : ℝ, 0 < cstar ∧ 0 < C_sep ∧
      ∀ᶠ β in 𝓝[>] criticalCoupling,
        BridgeSeparation β (cstar * (firstExcessScale β δ : ℝ)) (Real.exp (4 * C_sep)) := by
  obtain ⟨cstar, C_sep, hcstar, hC, hev⟩ := a6_subgraph_factorization hloc
  refine ⟨cstar, C_sep, hcstar, hC, ?_⟩
  filter_upwards [hev] with β hfac
  refine ⟨Real.one_le_exp_iff.mpr (by positivity), ?_⟩
  intro U _ _ _ F S x u a v ι z R C D hR hscale hhom hc hd
  let J := F.deleteVertices (Finset.univ \ S)
  have hsub : J.IsSubgraph F := by
    intro i j
    simp only [J, FiniteGraph.deleteVertices]
    split
    · exact F.nonneg _ _
    · exact le_rfl
  have hupper : AssignmentUpper J ι (closedCube z (8 * R)) (openCube z (16 * R))
      (Real.exp (2 * C_sep)) :=
    fun α E hE => (hfac F J ι z R hR hscale hhom hsub α E hE).2
  have hj := joint_le_mul_of_assignmentUpper F S x u a v hR hhom hupper hc hd
  rwa [sq, ← Real.exp_add, show 2 * C_sep + 2 * C_sep = 4 * C_sep by ring] at hj

variable {L : ℝ}

/-- Integrate the pointwise upper bound over independently restricted arms. -/
theorem BridgeSeparation.two_le (h : BridgeSeparation β L K)
    (F : FiniteGraph V) (S : Finset V) (x u a v : V) (P Q : Event V)
    (hR : 1 ≤ R) (hscale : ((20 * R : ℕ) : ℝ) ≤ L)
    (hhom : IsHomogeneousInCube F ι β z (20 * R))
    (hp : ∀ C, P C → InnerArm ι z R C) (hq : ∀ D, Q D → OuterArm ι z R D) :
    two (activeW F) S x u a v P Q ≤
      K * (arm (activeW F) S x u P * arm (activeW F) S a v Q) := by
  rw [two, arm, arm, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun C _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun D _ => ?_
  by_cases hc : P C
  · by_cases hd : Q D
    · rw [ite_eq_left (And.intro hc hd), ite_eq_left hc, ite_eq_left hd]
      exact h.compare F S x u a v hR hscale hhom (hp C hc) (hq D hd)
    · simp [hd]
  · simp [hc]

/-- Convert a product estimate at fixed tips to the joint estimate used
in either bridge of the channel argument. -/
theorem BridgeSeparation.bridge (h : BridgeSeparation β L K)
    (F : FiniteGraph V) (S : Finset V) (x u a v : V) (P Q : Event V)
    (hR : 1 ≤ R) (hscale : ((20 * R : ℕ) : ℝ) ≤ L)
    (hhom : IsHomogeneousInCube F ι β z (20 * R))
    (hp : ∀ C, P C → InnerArm ι z R C) (hq : ∀ D, Q D → OuterArm ι z R D)
    {k : ℝ} (hb : k * arm (activeW F) S x u P * arm (activeW F) S a v Q ≤
      arm (activeW F) S x a (all V)) :
    k / K * two (activeW F) S x u a v P Q ≤ arm (activeW F) S x a (all V) := by
  have hK := zero_lt_one.trans_le h.one_le
  rcases le_total k 0 with hk | hk
  · exact (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hk hK.le)
      (two_nn (active_nonneg F) _ _ _ _ _ _ _)).trans (arm_nn (active_nonneg F) _ _ _ _)
  refine (mul_le_mul_of_nonneg_left (h.two_le F S x u a v P Q hR hscale hhom hp hq)
    (div_nonneg hk hK.le)).trans ?_
  rwa [← mul_assoc, div_mul_cancel₀ _ hK.ne', ← mul_assoc]

end IsingOrderedGap.AppAB4
