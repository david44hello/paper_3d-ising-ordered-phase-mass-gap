-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_B4Bridge
import all IsingOrderedGap.Proofs.AppA_A3BandCut

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppAB4

open Filter Topology IsingOrderedGap.AppAFull

/-! Therm Lemma 8.5, geometry of the two chains leading to the common test.
The reference graph supplies the energy estimate. Only the doubled comparison
cubes along the two paths need to survive deletion. -/

variable {V : Type} {ι : Site → Option V} {S T : Finset V}
    {z w : Site} {R s n m N : ℕ} {x u a v : V} {p r : ℕ → Site}

/-- A path of centers from the embedded tip `u`, with `n` steps. The row
mark `x` is excluded even from the boundary of each doubled cube. -/
structure CenterPath (ι : Site → Option V) (S : Finset V) (z : Site)
    (R s : ℕ) (x u : V) (p : ℕ → Site) (n : ℕ) : Prop where
  start : ι (p 0) = some u
  inside : ∀ i ≤ n, p i ∈ closedCube z (8 * R)
  step : ∀ i < n, supDist (p (i + 1)) (p i) ≤ s
  outside : ∀ i ≤ n, ∀ q ∈ closedCube (p i) (2 * s), ι q ≠ some x
  survives : ∀ i ≤ n, ∀ q ∈ closedCube (p i) (2 * s), ∀ b, ι q = some b → b ∈ S

/-- A path protected by a reserved set works in any larger surviving set. -/
lemma CenterPath.mono (h : CenterPath ι S z R s x u p n) (hst : S ⊆ T) :
    CenterPath ι T z R s x u p n :=
  ⟨h.start, h.inside, h.step, h.outside,
    fun i hi q hq b hb => hst (h.survives i hi q hq b hb)⟩

variable [Fintype V] [DecidableEq V] {F : FiniteGraph V} {β L C : ℝ}

/-- Restrict the parent to a doubled cube before deleting the other vertices. -/
lemma CenterPath.intact (h : CenterPath ι S z R s x u p n)
    (hs : 1 ≤ s) (hsR : s ≤ R) (hscale : ((20 * R : ℕ) : ℝ) ≤ L)
    (hf : IsHomogeneousInCube F ι β z (20 * R)) (i : ℕ) (hi : i ≤ n) :
    IntactCube (F.deleteVertices (Finset.univ \ S)) ι β L x (p i) s := by
  have hsub : closedCube (p i) (2 * s) ⊆ closedCube z (20 * R) := by
    intro q hq
    have hc := h.inside i hi
    simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hc hq ⊢
    intro j
    have := hc j
    have := hq j
    omega
  have hc : IntactCube F ι β L x (p i) s :=
    ⟨hs, (Nat.cast_le.mpr (by omega : 2 * s ≤ 20 * R)).trans hscale,
      isHomogeneousInCube_mono (by omega) hsub hf, h.outside i hi⟩
  exact hc.active (h.survives i hi)

private lemma path_cell_mem (w : Site) (hs : 1 ≤ s) : w ∈ bandCell w s := by
  rw [mem_bandCell_iff]
  intro i
  omega

private lemma path_cell_subset (w : Site) (hs : 1 ≤ s) :
    bandCell w s ⊆ closedCube w s := fun _ hq =>
  AppA1Local261GProof.mem_closedCube_of_supDist_le
    (bandCell_supDist_lt hq (path_cell_mem w hs)).le

/-- The midpoint puts the meeting cell in the inner `6 * R` region of A.3
and its entire `15 * R` reference cube inside the given parent. -/
private lemma path_cell_recenter (hw : w ∈ closedCube z (8 * R)) (hsR : s ≤ R) :
    ∃ t, closedCube t (15 * R) ⊆ closedCube z (20 * R) ∧
      bandCell w s ⊆ closedCube t (6 * R) := by
  refine ⟨fun i => (z i + w i) / 2, ?_, ?_⟩
  · intro q hq
    simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hw hq ⊢
    intro i
    have := hw i
    have := hq i
    omega
  · intro q hq
    rw [mem_bandCell_iff] at hq
    simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hw ⊢
    intro i
    have := hw i
    have := hq i
    omega

/-- Sum the pointwise comparison over a radius-`R` cube about each row.
Dividing by the cell volume costs at most `M ^ 3` for `R ≤ M * s`. -/
private lemma path_cell_test {pPlus C_A C_F M : ℝ}
    (hp : pPlus < 2) (hCA : 0 < C_A) (hCF : 0 < C_F)
    (hA : ∀ k, 0 < criticalA k)
    (hratio : ∀ k l : ℕ, 1 ≤ k → k ≤ l →
      criticalA k / criticalA l ≤ C_A * ((l : ℝ) / k) ^ pPlus)
    (hs : 1 ≤ s) (hsR : s ≤ R) (hM : (R : ℝ) ≤ M * s)
    (hf : IsHomogeneousInCube F ι β z (15 * R))
    (hpw : ∀ y ∈ closedCube z (6 * R), ∀ q ∈ closedCube z (6 * R), ∀ i j,
      ι y = some i → ι q = some j → F.pair i j ≤ C_F * criticalA (max 1 (supDist y q)))
    (hb : bandCell w s ⊆ closedCube z (6 * R)) :
    BridgeTest F (embeddedUniform ι (bandCell w s))
      (28 * C_A * C_F * (max 1 M) ^ 3) (criticalA R) := by
  let B := bandCell w s
  have hsub : B ⊆ closedCube z (15 * R) :=
    hb.trans (AppA1Local261GProof.closedCube_mono z (by omega))
  have he (q : Site) (hq : q ∈ B) : (ι q).isSome := hf.emb_some q (hsub hq)
  have hw : w ∈ B := path_cell_mem w hs
  let d := (ι w).get (he w hw)
  let emb (q : Site) := (ι q).getD d
  have heq (q : Site) (hq : q ∈ B) : ι q = some (emb q) := by
    have := he q hq
    unfold emb
    cases e : ι q with
    | none => simp [e] at this
    | some b => rfl
  let D := 28 * C_A * C_F * (max 1 M) ^ 3 * criticalA R
  have hrow (y : Site) (hy : y ∈ B) :
      F.pairMeasure (fun b => if b = emb y then 1 else 0) (embeddedUniform ι B) ≤ D := by
    have hcy : B ⊆ closedCube y R := fun q hq =>
      AppA1Local261GProof.mem_closedCube_of_supDist_le ((bandCell_supDist_lt hq hy).le.trans hsR)
    have hsp : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    have hRM := hM.trans (mul_le_mul_of_nonneg_right (le_max_right 1 M) hsp.le)
    have hAR := hA R
    rw [pairMeasure_delta_embeddedUniform_eq F ι β z (15 * R) hf B hsub d (emb y),
      card_bandCell, Nat.cast_pow, inv_mul_le_iff₀ (pow_pos hsp 3)]
    calc
      _ ≤ ∑ q ∈ B, C_F * criticalA (max 1 (supDist y q)) :=
        Finset.sum_le_sum fun q hq => hpw y (hb hy) q (hb hq) _ _ (heq y hy) (heq q hq)
      _ ≤ C_F * (28 * C_A * (R : ℝ) ^ 3 * criticalA R) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          ((Finset.sum_le_sum_of_subset_of_nonneg hcy fun _ _ _ => (hA _).le).trans
            (sum_criticalA_closedCube_le' hp hCA hA hratio y R (hs.trans hsR))) hCF.le
      _ ≤ C_F * (28 * C_A * (max 1 M * (s : ℝ)) ^ 3 * criticalA R) := by gcongr
      _ = _ := by unfold D; ring
  refine ⟨embeddedUniform_nonneg ι B, embeddedUniform_sum_eq_one ι B ⟨w, hw⟩ he, ?_⟩
  have hmass : ∑ q ∈ B, uniformWeight B q = 1 := by
    have hpos : 0 < (B.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨w, hw⟩)
    unfold uniformWeight
    rw [Finset.sum_congr rfl (fun q hq => ite_eq_left hq), Finset.sum_const,
      nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
  rw [pairMeasure_embeddedUniform_self_eq F ι β z (15 * R) hf B hsub d]
  calc
    _ ≤ ∑ q ∈ B, uniformWeight B q * D :=
      Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (hrow q hq)
        (by rw [uniformWeight, ite_eq_left hq]; positivity)
    _ = D := by rw [← Finset.sum_mul, hmass, one_mul]

/-- Uniform energy for a meeting cell anywhere in the inner eight radii.
The cell side need not be dyadic. -/
theorem bridgeTest_of_center {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) (M : ℝ) :
    ∃ cstar C : ℝ, 0 < cstar ∧ 0 < C ∧ ∀ᶠ β in 𝓝[>] criticalCoupling,
      ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V) (ι : Site → Option V)
        (z : Site) (R : ℕ), ((20 * R : ℕ) : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ) →
        IsHomogeneousInCube F ι β z (20 * R) → ∀ (w : Site) (s : ℕ),
        w ∈ closedCube z (8 * R) → 1 ≤ s → s ≤ R → (R : ℝ) ≤ M * s →
        BridgeTest F (embeddedUniform ι (bandCell w s)) C (criticalA R) := by
  let pMinus := (1 + 2 * Δ) / 2
  let pPlus := (2 * Δ + 3 / 2) / 2
  have hp : 1 < pMinus := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpΔ : pMinus < 2 * Δ := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hΔp : 2 * Δ < pPlus := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  have hp' : pPlus < 3 / 2 := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  obtain ⟨c_A, C_A, hcA, hCA, _, hrat⟩ :=
    h.critical.critical_pair_bounds pMinus pPlus hp hpΔ hΔp hp'
  obtain ⟨cstar, _, C_F, _, _, _, hc, _, hCF, _, _, _, hev⟩ :=
    hom15_cell_bounds h hp (hpΔ.trans hΔp) hp' hcA hCA hrat
  refine ⟨cstar, 28 * C_A * C_F * (max 1 M) ^ 3, hc, by positivity, ?_⟩
  filter_upwards [hev] with β hβ
  intro V _ _ F ι z R hscale hf w s hw hs hsR hM
  obtain ⟨t, hsub, hb⟩ := path_cell_recenter hw hsR
  have ht := isHomogeneousInCube_mono (by omega) hsub hf
  have h15 := (Nat.cast_le.mpr (by omega : 15 * R ≤ 20 * R)).trans hscale
  have hpw := (hβ.2 F ι t R (hs.trans hsR) h15 ht).1
  exact path_cell_test (by linarith : pPlus < 2) hCA hCF h.critical.criticalA_pos
    (fun k l hk hkl => (hrat k l hk hkl).2) hs hsR hM ht hpw hb

/-- Use the same test after deletion. The last step reaches any site of
the cell, even if one of the paths already starts at the meeting center. -/
lemma IntactTube.of_centerPaths (hf : IsHomogeneousInCube F ι β z (20 * R))
    (hscale : ((20 * R : ℕ) : ℝ) ≤ L) (hs : 1 ≤ s) (hsR : s ≤ R)
    (hn : n ≤ N) (hm : m ≤ N)
    (hp : CenterPath ι S z R s x u p n) (hr : CenterPath ι S z R s a v r m)
    (hend : p n = r m)
    (htest : BridgeTest F (embeddedUniform ι (bandCell (p n) s)) C (criticalA R)) :
    IntactTube (F.deleteVertices (Finset.univ \ S)) β L (N + 1) C (criticalA R) x u a v := by
  exact IntactTube.of_paths p r (bandCell (p n) s)
    (Nat.succ_le_succ hn) hp.start (hp.intact hs hsR hscale hf)
    (fun i hi => AppA1Local261GProof.mem_closedCube_of_supDist_le (hp.step i hi))
    (Nat.succ_le_succ hm) hr.start (hr.intact hs hsR hscale hf)
    (fun i hi => AppA1Local261GProof.mem_closedCube_of_supDist_le (hr.step i hi))
    ⟨p n, path_cell_mem _ hs⟩ (path_cell_subset _ hs)
    (by rw [hend]; exact path_cell_subset _ hs) (htest.active S).energy

/-- Two short paths from the tips to one center give an intact tube on the
surviving graph. The constants are uniform in both paths, their length bound,
the graph, the surviving set and all four marks. -/
theorem intactTube_of_centerPaths {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) (M : ℝ) :
    ∃ cstar C : ℝ, 0 < cstar ∧ 0 < C ∧ ∀ᶠ β in 𝓝[>] criticalCoupling,
      ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V) (ι : Site → Option V)
        (z : Site) (R : ℕ), ((20 * R : ℕ) : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ) →
        IsHomogeneousInCube F ι β z (20 * R) →
        ∀ {S : Finset V} {s N n m : ℕ} {x u a v : V} {p r : ℕ → Site},
          1 ≤ s → s ≤ R → (R : ℝ) ≤ M * s → n ≤ N → m ≤ N →
          CenterPath ι S z R s x u p n → CenterPath ι S z R s a v r m → p n = r m →
          IntactTube (F.deleteVertices (Finset.univ \ S)) β
            (cstar * (firstExcessScale β δ : ℝ)) (N + 1) C (criticalA R) x u a v := by
  obtain ⟨cstar, C, hc, hC, hev⟩ := bridgeTest_of_center h M
  refine ⟨cstar, C, hc, hC, ?_⟩
  filter_upwards [hev] with β hβ
  intro V _ _ F ι z R hscale hf S s N n m x u a v p r hs hsR hM hn hm hp hr hend
  exact IntactTube.of_centerPaths hf hscale hs hsR hn hm hp hr hend
    (hβ F ι z R hscale hf (p n) s (hp.inside n le_rfl) hs hsR hM)

end IsingOrderedGap.AppAB4
