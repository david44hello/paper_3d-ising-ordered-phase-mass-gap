-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_A4Harnack

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppAB4

open Filter Topology IsingOrderedGap.AppAFull IsingOrderedGap.AppBB10

/-! Therm Lemma 8.5 and LowTemp, bridges and erasure, at fixed tips.
The length bound counts Harnack comparisons, including the last comparison
into the support of the common probability test. -/

variable {V : Type} [Fintype V] [DecidableEq V]
    {J : FiniteGraph V} {ι : Site → Option V} {β R H : ℝ}
    {N : ℕ} {z x a u v q : V} {π : V → ℝ}

/-- The usable radius is s. Homogeneity and exclusion of the row mark
are required on the doubled cube. R is the upper bound on doubled radii. -/
structure IntactCube (J : FiniteGraph V) (ι : Site → Option V)
    (β R : ℝ) (z : V) (w : Site) (s : ℕ) : Prop where
  radius : 1 ≤ s
  scale : ((2 * s : ℕ) : ℝ) ≤ R
  hom : IsHomogeneousInCube J ι β w (2 * s)
  outside : ∀ p ∈ closedCube w (2 * s), ι p ≠ some z

/-- A surviving doubled cube keeps all interior bonds, including the
zero couplings to vertices outside the cube. -/
lemma IntactCube.active {w : Site} {s : ℕ} (h : IntactCube J ι β R z w s)
    {S : Finset V} (hs : ∀ p ∈ closedCube w (2 * s), ∀ b, ι p = some b → b ∈ S) :
    IntactCube (J.deleteVertices (Finset.univ \ S)) ι β R z w s := by
  refine ⟨h.radius, h.scale, ⟨h.hom.emb_some, h.hom.emb_inj, ?_⟩, h.outside⟩
  intro p hp b hb d
  have hbS := hs p (AppA1Local261GProof.mem_closedCube_of_supDist_le hp.le) b hb
  rw [FiniteGraph.deleteVertices]
  dsimp only
  rw [h.hom.interior_bonds p hp b hb d]
  by_cases hd : d ∈ S
  · simp [hbS, hd]
  · have hn : ¬ ∃ r ∈ closedCube w (2 * s), ι r = some d ∧ Adjacent p r :=
      fun ⟨r, hr, he, _⟩ => hd (hs r hr d he)
    simp [hd, hn]

/-- The Harnack estimate at a single temperature, uniform in the graph. -/
structure BridgeHarnack (β R H : ℝ) : Prop where
  one_le : 1 ≤ H
  compare : ∀ {U : Type} [Fintype U] [DecidableEq U] {F : FiniteGraph U}
    {ι : Site → Option U} {z : U} {w p r : Site} {s : ℕ} {b d : U},
    IntactCube F ι β R z w s → p ∈ closedCube w s → r ∈ closedCube w s →
    ι p = some b → ι r = some d → F.pair b z ≤ H * F.pair d z

theorem bridgeHarnack_of_huang {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hFold : HuangFoldAverage) (hVisit : HuangTwoVisit) :
    ∃ cstar H : ℝ, 0 < cstar ∧ 1 ≤ H ∧
      ∀ᶠ β in 𝓝[>] criticalCoupling,
        BridgeHarnack β (cstar * (firstExcessScale β δ : ℝ)) H := by
  obtain ⟨cstar, H, hc, hH, hev⟩ := therm_lem_8_4_harnack_of_huang h hFold hVisit
  refine ⟨cstar, H, hc, hH, ?_⟩
  filter_upwards [hev] with β hβ
  refine ⟨hH, ?_⟩
  intro U _ _ F ι z w p r s b d hcube hp hr hb hd
  exact hβ F ι w p r s b d z hcube.radius hcube.scale hcube.hom hp hr hb hd hcube.outside

/-- A step can use its own lattice chart. Consecutive steps share
a vertex in their two comparison cubes. -/
def IntactStep (J : FiniteGraph V) (β R : ℝ) (z b d : V) : Prop :=
  ∃ (ι : Site → Option V) (w : Site) (s : ℕ) (p r : Site),
    IntactCube J ι β R z w s ∧ p ∈ closedCube w s ∧ r ∈ closedCube w s ∧
    ι p = some b ∧ ι r = some d

def IntactChain (J : FiniteGraph V) (β R : ℝ) (N : ℕ) (z u q : V) : Prop :=
  ∃ n ≤ N, ∃ γ : ℕ → V, γ 0 = u ∧ γ n = q ∧
    ∀ i < n, IntactStep J β R z (γ i) (γ (i + 1))

/-- Only vertices of nonzero test weight need to be reached. -/
def IntactRow (J : FiniteGraph V) (β R : ℝ) (N : ℕ) (z u : V) (π : V → ℝ) : Prop :=
  ∀ q, π q ≠ 0 → IntactChain J β R N z u q

/-- Feed a discrete path of sites with one witnessing cube per step.
All intermediate vertices are supplied by homogeneity. -/
lemma IntactChain.of_sites {n : ℕ} (p : ℕ → Site) (hn : n ≤ N)
    (hu : ι (p 0) = some u) (hq : ι (p n) = some q)
    (h : ∀ i < n, ∃ w s, IntactCube J ι β R z w s ∧
      p i ∈ closedCube w s ∧ p (i + 1) ∈ closedCube w s) :
    IntactChain J β R N z u q := by
  let γ := fun i => (ι (p i)).getD u
  refine ⟨n, hn, γ, by simp [γ, hu], by simp [γ, hq], ?_⟩
  intro i hi
  obtain ⟨w, s, hc, hp, hr⟩ := h i hi
  have he (r : Site) (hr : r ∈ closedCube w s) : ι r = some ((ι r).getD u) := by
    have hm := hc.hom.emb_some r (AppA1Local261GProof.closedCube_mono w (by omega : s ≤ 2 * s) hr)
    cases e : ι r <;> simp [e] at hm ⊢
  exact ⟨ι, w, s, p i, p (i + 1), hc, hp, hr, he _ hp, he _ hr⟩

/-- A chain of centers starting at the tip. The last comparison cube
contains the entire test support. -/
lemma IntactRow.of_path {n s : ℕ} (p : ℕ → Site) (hn : n + 1 ≤ N)
    (hu : ι (p 0) = some u) (hc : ∀ i ≤ n, IntactCube J ι β R z (p i) s)
    (hnext : ∀ i < n, p (i + 1) ∈ closedCube (p i) s)
    (hsupp : ∀ q, π q ≠ 0 → ∃ r ∈ closedCube (p n) s, ι r = some q) :
    IntactRow J β R N z u π := by
  intro q hq
  obtain ⟨r, hr, he⟩ := hsupp q hq
  refine IntactChain.of_sites (ι := ι) (fun i => if i ≤ n then p i else r) hn
    (by simpa using hu) (by simpa using he) ?_
  intro i hi
  have hin : i ≤ n := Nat.lt_succ_iff.mp hi
  refine ⟨p i, s, hc i hin, ?_, ?_⟩
  · simp [hin, closedCube, Fintype.mem_piFinset]
  · rcases hin.eq_or_lt with rfl | hlt
    · simpa using hr
    · simpa [Nat.succ_le_of_lt hlt] using hnext i hlt

lemma IntactStep.compare (h : IntactStep J β R z u q) (hh : BridgeHarnack β R H) :
    J.pair z u ≤ H * J.pair z q ∧ J.pair z q ≤ H * J.pair z u := by
  obtain ⟨ι, w, s, p, r, hc, hp, hr, hu, hq⟩ := h
  rw [fg_pair_symm J z u, fg_pair_symm J z q]
  exact ⟨hh.compare hc hp hr hu hq, hh.compare hc hr hp hq hu⟩

lemma IntactChain.compare (h : IntactChain J β R N z u q) (hh : BridgeHarnack β R H) :
    J.pair z u ≤ H ^ N * J.pair z q ∧ J.pair z q ≤ H ^ N * J.pair z u := by
  obtain ⟨n, hn, γ, rfl, rfl, step⟩ := h
  have hH := zero_le_one.trans hh.one_le
  have chain (k : ℕ) (hk : k ≤ n) :
      J.pair z (γ 0) ≤ H ^ k * J.pair z (γ k) ∧
      J.pair z (γ k) ≤ H ^ k * J.pair z (γ 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨hu, hv⟩ := ih (by omega)
      obtain ⟨hf, hb⟩ := (step k hk).compare hh
      constructor
      · rw [pow_succ, mul_assoc]
        exact hu.trans (mul_le_mul_of_nonneg_left hf (pow_nonneg hH k))
      · rw [pow_succ', mul_assoc]
        exact hb.trans (mul_le_mul_of_nonneg_left hv hH)
  have hpow := pow_le_pow_right₀ hh.one_le hn
  obtain ⟨hu, hv⟩ := chain n le_rfl
  exact ⟨hu.trans (mul_le_mul_of_nonneg_right hpow (fg_pair_nonneg J _ _)),
    hv.trans (mul_le_mul_of_nonneg_right hpow (fg_pair_nonneg J _ _))⟩

variable {C A : ℝ}

/-- A common probability test with energy computed on the actual graph. -/
structure BridgeTest (J : FiniteGraph V) (π : V → ℝ) (C A : ℝ) : Prop where
  nonneg : ∀ q, 0 ≤ π q
  mass : ∑ q, π q = 1
  energy : J.pairMeasure π π ≤ C * A

lemma BridgeTest.bound_pos (h : BridgeTest J π C A) (x : V) : 0 < C * A := by
  have hc : 0 < ((Finset.univ : Finset V).card : ℝ) := by
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, Finset.mem_univ _⟩)
  exact (inv_pos.mpr hc).trans_le ((fg_pairMeasure_prob_pos J Finset.univ π h.nonneg
    (fun v hv => False.elim (hv (Finset.mem_univ v))) h.mass).trans h.energy)

/-- An energy estimate on the original graph suffices after any erasures.
The paths themselves must still be checked on the surviving graph. -/
lemma BridgeTest.active (h : BridgeTest J π C A) (S : Finset V) :
    BridgeTest (J.deleteVertices (Finset.univ \ S)) π C A := by
  have hsub : (J.deleteVertices (Finset.univ \ S)).IsSubgraph J := by
    intro b d
    unfold FiniteGraph.deleteVertices
    dsimp only
    split
    · exact J.nonneg b d
    · exact le_rfl
  refine ⟨h.nonneg, h.mass, le_trans ?_ h.energy⟩
  exact Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun d _ =>
    mul_le_mul_of_nonneg_left (fg_pair_mono hsub b d) (mul_nonneg (h.nonneg b) (h.nonneg d))

/-- Two comparisons per summand of Huang (2.8). On the left we pay
K² before squaring, on the right we pay K² against the test energy. -/
private lemma bridge_product_le (hVisit : HuangTwoVisit) (test : BridgeTest J π C A)
    {K : ℝ} (hK : 0 ≤ K)
    (hx : ∀ q, π q ≠ 0 → J.pair x u ≤ K * J.pair x q ∧ J.pair x q ≤ K * J.pair x u)
    (ha : ∀ q, π q ≠ 0 → J.pair a v ≤ K * J.pair a q ∧ J.pair a q ≤ K * J.pair a v) :
    J.pair x u * J.pair a v ≤ 2 * K ^ 6 * (C * A) * J.pair x a := by
  let U := J.pair x u * J.pair a v
  let T := ∑ q, π q * J.pair x q * J.pair q a
  let D := ∑ q, ∑ r, π q * π r * J.pair x q * J.pair q r * J.pair r a
  have hU : 0 ≤ U := mul_nonneg (fg_pair_nonneg J _ _) (fg_pair_nonneg J _ _)
  have hxa := fg_pair_nonneg J x a
  rcases hU.eq_or_lt with hzero | hpos
  · change U ≤ _
    rw [← hzero]
    exact mul_nonneg (mul_nonneg (by positivity) (test.bound_pos x).le) hxa
  have hl : U ≤ K ^ 2 * T := by
    calc
      U = ∑ q, π q * U := by rw [← Finset.sum_mul, test.mass, one_mul]
      _ ≤ K ^ 2 * T := by
        unfold T
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun q _ => ?_
        by_cases hq : π q = 0
        · simp [hq]
        calc
          π q * U ≤ π q * ((K * J.pair x q) * (K * J.pair a q)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (hx q hq).1 (ha q hq).1
              (fg_pair_nonneg J a v) (mul_nonneg hK (fg_pair_nonneg J x q))) (test.nonneg q)
          _ = _ := by rw [fg_pair_symm J a q]; ring
  have hr : D ≤ K ^ 2 * U * (C * A) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left test.energy (mul_nonneg (sq_nonneg K) hU))
    unfold D FiniteGraph.pairMeasure
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun r _ => ?_
    by_cases hq : π q = 0
    · simp [hq]
    by_cases ht : π r = 0
    · simp [ht]
    calc
      _ = π q * π r * J.pair q r * (J.pair x q * J.pair a r) := by
        rw [fg_pair_symm J r a]
        ring
      _ ≤ π q * π r * J.pair q r * ((K * J.pair x u) * (K * J.pair a v)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hx q hq).2 (ha r ht).2
          (fg_pair_nonneg J a r) (mul_nonneg hK (fg_pair_nonneg J x u)))
          (mul_nonneg (mul_nonneg (test.nonneg q) (test.nonneg r)) (fg_pair_nonneg J q r))
      _ = _ := by unfold U; ring
  have hv : T ^ 2 ≤ 2 * J.pair x a * D :=
    hVisit J x a Finset.univ π (fun q _ => test.nonneg q)
  apply le_of_mul_le_mul_right _ hpos
  calc
    U * U = U ^ 2 := (sq U).symm
    _ ≤ (K ^ 2 * T) ^ 2 := pow_le_pow_left₀ hU hl 2
    _ = (K ^ 2) ^ 2 * T ^ 2 := mul_pow _ _ _
    _ ≤ (K ^ 2) ^ 2 * (2 * J.pair x a * (K ^ 2 * U * (C * A))) :=
      mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left hr (by positivity)))
        (sq_nonneg _)
    _ = 2 * K ^ 6 * (C * A) * J.pair x a * U := by ring

noncomputable def intactBridgeConst (H : ℝ) (N : ℕ) (C : ℝ) : ℝ :=
  (2 * (H ^ N) ^ 6 * C)⁻¹

lemma intactBridgeConst_pos (hH : 1 ≤ H) (N : ℕ) (hC : 0 < C) :
    0 < intactBridgeConst H N C := by
  have := zero_lt_one.trans_le hH
  unfold intactBridgeConst
  positivity

private lemma bridge_ratio :
    intactBridgeConst H N C / A = (2 * (H ^ N) ^ 6 * (C * A))⁻¹ := by
  rw [intactBridgeConst, div_eq_mul_inv, ← mul_inv, mul_assoc (2 * _) C A]

/-- Fixed-mark intact bridge. Both chains end on the same test, and
the length bound and energy constant are independent of the marks. -/
theorem intact_bridge (hh : BridgeHarnack β R H) (hVisit : HuangTwoVisit)
    (test : BridgeTest J π C A) (left : IntactRow J β R N x u π)
    (right : IntactRow J β R N a v π) :
    intactBridgeConst H N C / A * J.pair x u * J.pair a v ≤ J.pair x a := by
  have hH := zero_lt_one.trans_le hh.one_le
  have hp : 0 < 2 * (H ^ N) ^ 6 * (C * A) := mul_pos (by positivity) (test.bound_pos x)
  rw [mul_assoc, bridge_ratio, inv_mul_le_iff₀ hp]
  exact bridge_product_le hVisit test (pow_nonneg hH.le N)
    (fun q hq => (left q hq).compare hh) (fun q hq => (right q hq).compare hh)

/-- Convert any fixed-mark pair bound on the surviving graph to a bound
on restricted arms. Zero extension is essential even for coincident marks. -/
theorem arm_bridge_of_pairDeleted {W : Law V} (hw : Positive W) (F : FiniteGraph V)
    (S : Finset V) (hsum : ∀ i j, ∑ D, W S i j D = F.pairDeleted (Finset.univ \ S) i j)
    (x u a v : V) (P Q : Event V) (k : ℝ)
    (hpair : x ∈ S → u ∈ S → a ∈ S → v ∈ S →
      let G := F.deleteVertices (Finset.univ \ S)
      k * G.pair x u * G.pair a v ≤ G.pair x a) :
    k * arm W S x u P * arm W S a v Q ≤ arm W S x a (all V) := by
  have htarget := arm_nn hw S x a (all V)
  have hleft := arm_nn hw S x u P
  have hright := arm_nn hw S a v Q
  rcases le_total k 0 with hk | hk
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hk hleft) hright).trans htarget
  have hle (i j : V) (B : Event V) : arm W S i j B ≤ arm W S i j (all V) := by
    rw [arm_all]
    refine Finset.sum_le_sum fun D _ => ?_
    split
    · exact le_rfl
    · exact hw _ _ _ _
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hle x u P) hk) (hle a v Q)
    hright (mul_nonneg hk (arm_nn hw _ _ _ _))).trans ?_
  have he (i j : V) : arm W S i j (all V) =
      if i ∈ S ∧ j ∈ S then (F.deleteVertices (Finset.univ \ S)).pair i j else 0 := by
    rw [arm_all, hsum]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp [FiniteGraph.pairDeleted, hi, hj]
  rw [he x u, he a v]
  by_cases hx : x ∈ S ∧ u ∈ S
  · by_cases ha : a ∈ S ∧ v ∈ S
    · rw [ite_eq_left hx, ite_eq_left ha, he x a, ite_eq_left ⟨hx.1, ha.1⟩]
      exact hpair hx.1 hx.2 ha.1 ha.2
    · rw [ite_eq_right ha, mul_zero]
      exact htarget
  · rw [ite_eq_right hx, mul_zero, zero_mul]
    exact htarget

/-- The common test and its paths can be chosen after fixing the graph
and all four marks. -/
def IntactTube (J : FiniteGraph V) (β R : ℝ) (N : ℕ) (C A : ℝ) (x u a v : V) : Prop :=
  ∃ π : V → ℝ, BridgeTest J π C A ∧ IntactRow J β R N x u π ∧ IntactRow J β R N a v π

/-- Two paths of lattice centers and the uniform test on a nonempty set
in the overlap of their final comparison cubes, as in Therm Lemma 8.5. -/
lemma IntactTube.of_paths {n m s t : ℕ} (p r : ℕ → Site) (Q : Finset Site)
    (hn : n + 1 ≤ N) (hu : ι (p 0) = some u)
    (hp : ∀ i ≤ n, IntactCube J ι β R x (p i) s)
    (hpnext : ∀ i < n, p (i + 1) ∈ closedCube (p i) s)
    (hm : m + 1 ≤ N) (hv : ι (r 0) = some v)
    (hr : ∀ i ≤ m, IntactCube J ι β R a (r i) t)
    (hrnext : ∀ i < m, r (i + 1) ∈ closedCube (r i) t)
    (hQ : Q.Nonempty) (hQp : Q ⊆ closedCube (p n) s) (hQr : Q ⊆ closedCube (r m) t)
    (hen : J.pairMeasure (embeddedUniform ι Q) (embeddedUniform ι Q) ≤ C * A) :
    IntactTube J β R N C A x u a v := by
  have he (b : Site) (hb : b ∈ Q) : (ι b).isSome :=
    (hp n le_rfl).hom.emb_some b
      (AppA1Local261GProof.closedCube_mono (p n) (by omega : s ≤ 2 * s) (hQp hb))
  have hs (B : Finset Site) (hB : Q ⊆ B) (q : V) (hq : embeddedUniform ι Q q ≠ 0) :
      ∃ w ∈ B, ι w = some q := by
    by_contra h
    apply hq
    unfold embeddedUniform embeddedWeight
    exact Finset.sum_eq_zero fun w hw => ite_eq_right fun heq => h ⟨w, hB hw, heq⟩
  exact ⟨embeddedUniform ι Q,
    ⟨embeddedUniform_nonneg ι Q, embeddedUniform_sum_eq_one ι Q hQ he, hen⟩,
    IntactRow.of_path p hn hu hp hpnext (hs _ hQp),
    IntactRow.of_path r hm hv hr hrnext (hs _ hQr)⟩

theorem activeW_intact_bridge [LinearOrder V] (F : FiniteGraph V)
    (hrc : ∀ G : FiniteGraph V, Nonempty (RandomCurrentModel G))
    (hh : BridgeHarnack β R H) (hVisit : HuangTwoVisit)
    (S : Finset V) (x u a v : V) (P Q : Event V)
    (htube : x ∈ S → u ∈ S → a ∈ S → v ∈ S →
      IntactTube (F.deleteVertices (Finset.univ \ S)) β R N C A x u a v) :
    intactBridgeConst H N C / A * arm (activeW F) S x u P * arm (activeW F) S a v Q ≤
      arm (activeW F) S x a (all V) := by
  refine arm_bridge_of_pairDeleted (activeW_nonneg F hrc) F S
    (activeW_sum_eq_pairDeleted F hrc S) x u a v P Q _ ?_
  intro hx hu ha hv
  obtain ⟨π, test, left, right⟩ := htube hx hu ha hv
  exact intact_bridge hh hVisit test left right

/-- Uniform constants in the ordered window, for both pairs and active arms.
The graph, tips, events, test and scale A may all vary with β. -/
theorem intact_bridge_of_huang {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hFold : HuangFoldAverage) (hVisit : HuangTwoVisit) (N : ℕ) (hC : 0 < C) :
    ∃ cstar c : ℝ, 0 < cstar ∧ 0 < c ∧ ∀ᶠ β in 𝓝[>] criticalCoupling,
      let R := cstar * (firstExcessScale β δ : ℝ)
      ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V) (x u a v : V) (A : ℝ),
        (IntactTube F β R N C A x u a v →
          c / A * F.pair x u * F.pair a v ≤ F.pair x a) ∧
        (∀ [LinearOrder V] (S : Finset V) (P Q : Event V),
          (x ∈ S → u ∈ S → a ∈ S → v ∈ S →
            IntactTube (F.deleteVertices (Finset.univ \ S)) β R N C A x u a v) →
          c / A * arm (activeW F) S x u P * arm (activeW F) S a v Q ≤
            arm (activeW F) S x a (all V)) := by
  obtain ⟨cstar, H, hc, hH, hev⟩ := bridgeHarnack_of_huang h hFold hVisit
  refine ⟨cstar, intactBridgeConst H N C, hc, intactBridgeConst_pos hH N hC, ?_⟩
  filter_upwards [hev] with β hh
  intro R V _ _ F x u a v A
  constructor
  · rintro ⟨π, test, left, right⟩
    exact intact_bridge hh hVisit test left right
  · intro _ S P Q htube
    exact activeW_intact_bridge F h.appA1.exists_rc_model hh hVisit S x u a v P Q htube

end IsingOrderedGap.AppAB4
