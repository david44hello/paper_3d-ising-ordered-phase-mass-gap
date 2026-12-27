-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B6RandomCurrent
public import IsingOrderedGap.Proofs.AppA_A3BandCut
import all IsingOrderedGap.Proofs.AppA_Identities
import all IsingOrderedGap.Proofs.AppA_JoiningTools
import all IsingOrderedGap.Proofs.AppA_LossMatrix

/-!
# Appendix A.2 (`B6`) Boundary-Cluster Separator Discharge (`ordered_lem_4_1_cluster_separator`)

Proves `ordered_lem_4_1_cluster_separator_of_huang` completely from `Stage1PublishedInputs Δ E δ`,
`HuangPositivePrediction`, and `HuangVisitMoments` (`Ordered` Lemma 4.1 + version 3 Prop. A.14
Steps 1–3), using:
- `AppA_B6CutInequality.fg_cut_pair_le_sum_pin` (deterministic vertex-cutset pin inequality),
- `AppA_B6CutInequality.bandLoss_le_const_of_eq_on_cube` (uniform `bandLoss` bound away from `C_g`),
- `AppA_B6RandomCurrent.exists_twoCurr_cluster_law` (two-sourceless-currents cluster law & exposure Fubini),
- `AppA_A3BandCut.therm_ordered_band_and_pin_of_huang` (band pin inequality at scale `s_ϱ`).
-/

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB6

open IsingOrderedGap.AppAFull
open IsingOrderedGap.RandomCurrentMeet
open IsingOrderedGap.AppBB3Collapsed

private lemma supDist_symm_b6 (x y : Site) : supDist x y = supDist y x := by
  unfold supDist supNorm
  refine Finset.sup_congr rfl fun i _ => ?_
  have h : (x - y) i = -((y - x) i) := by simp [Pi.sub_apply]
  rw [h, Int.natAbs_neg]

private lemma supDist_triangle_b6 (x y z : Site) : supDist x z ≤ supDist x y + supDist y z := by
  unfold supDist supNorm
  refine Finset.sup_le fun i _ => ?_
  have h1 : ((x - y) i).natAbs ≤ Finset.univ.sup fun j : Fin 3 => ((x - y) j).natAbs :=
    Finset.le_sup (f := fun j : Fin 3 => ((x - y) j).natAbs) (Finset.mem_univ i)
  have h2 : ((y - z) i).natAbs ≤ Finset.univ.sup fun j : Fin 3 => ((y - z) j).natAbs :=
    Finset.le_sup (f := fun j : Fin 3 => ((y - z) j).natAbs) (Finset.mem_univ i)
  have hadd : (x - z) i = (x - y) i + (y - z) i := by simp [Pi.sub_apply]
  rw [hadd]
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add h1 h2)

private lemma supDist_zero_right (x : Site) : supDist x 0 = supNorm x := by
  unfold supDist supNorm; simp

private lemma supDist_adj_eq_one_b6 {x y : Site} (h : Adjacent x y) : supDist x y = 1 := by
  unfold Adjacent at h
  have hle : ∀ i : Fin 3, ((x - y) i).natAbs ≤ 1 := fun i => by
    have hi : |x i - y i| ≤ ∑ j : Fin 3, |x j - y j| :=
      Finset.single_le_sum (f := fun j : Fin 3 => |x j - y j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    rw [h] at hi
    have hsub : (x - y) i = x i - y i := rfl
    rw [hsub]
    have habs : ((x i - y i).natAbs : ℤ) = |x i - y i| := Int.natCast_natAbs _
    omega
  have hex : ∃ i : Fin 3, ((x - y) i).natAbs = 1 := by
    by_contra hall; push Not at hall
    have h0 : ∀ i : Fin 3, |x i - y i| = 0 := fun i => by
      have h1 := hle i; have h2 := hall i
      have hsub : (x - y) i = x i - y i := rfl
      rw [hsub] at h1 h2
      have habs : ((x i - y i).natAbs : ℤ) = |x i - y i| := Int.natCast_natAbs _
      omega
    have hsum0 : (∑ i : Fin 3, |x i - y i|) = 0 := Finset.sum_eq_zero fun i _ => h0 i
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  unfold supDist supNorm
  apply le_antisymm
  · exact Finset.sup_le fun i _ => hle i
  · exact hi₀ ▸ Finset.le_sup (f := fun j : Fin 3 => ((x - y) j).natAbs) (Finset.mem_univ i₀)

/-- Floor-grid snapping map `gridSnap s u i = s * (u i / s)` (using Euclidean floor division `ediv`). -/
def gridSnap (s : ℕ) (u : Site) : Site :=
  fun i => (s : ℤ) * (u i / (s : ℤ))

lemma mem_bandCell_gridSnap {s : ℕ} (hs : 1 ≤ s) (u : Site) :
    u ∈ bandCell (gridSnap s u) s := by
  unfold bandCell gridSnap
  rw [Fintype.mem_piFinset]
  intro i
  have hs0 : (0 : ℤ) < (s : ℤ) := Int.natCast_pos.mpr (by omega)
  have hdiv := Int.mul_ediv_add_emod (u i) (s : ℤ)
  have hmod_nn := Int.emod_nonneg (u i) hs0.ne'
  have hmod_lt := Int.emod_lt_of_pos (u i) hs0
  exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩

lemma supDist_gridSnap_le {s : ℕ} (hs : 1 ≤ s) (u : Site) :
    supDist u (gridSnap s u) ≤ s := by
  have hmem := mem_bandCell_gridSnap hs u
  unfold bandCell at hmem
  unfold supDist supNorm
  refine Finset.sup_le fun i _ => ?_
  have hi := Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp hmem) i)
  have hsub : (u - gridSnap s u) i = u i - gridSnap s u i := rfl
  rw [hsub]; omega

lemma gridSnap_mem_closedCube {s R : ℕ} (hs : 1 ≤ s) {u : Site} (hu : u ∈ closedCube 0 R) :
    gridSnap s u ∈ closedCube 0 (R + s) := by
  refine (mem_closedCube_iff_supDist 0 _ _).mpr ?_
  have h1 := (mem_closedCube_iff_supDist 0 u R).mp hu
  have h2 := supDist_gridSnap_le hs u
  have h3 := supDist_triangle_b6 (gridSnap s u) u 0
  rw [supDist_symm_b6 (gridSnap s u) u] at h3
  omega

lemma bandCell_subset_closedCube (w : Site) (s : ℕ) :
    bandCell w s ⊆ closedCube w s := by
  intro x hx
  unfold bandCell at hx
  unfold closedCube
  rw [Fintype.mem_piFinset] at hx ⊢
  intro i
  have hi := Finset.mem_Ico.mp (hx i)
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- The `s`-grid inside `closedCube 0 (3 * L)`: all `w ∈ closedCube 0 (3 * L)` divisible by `s`. -/
def sepGrid (s L : ℕ) : Finset Site :=
  (closedCube 0 (3 * L)).filter fun w => ∀ i : Fin 3, (s : ℤ) ∣ w i

lemma sepGrid_subset (s L : ℕ) : sepGrid s L ⊆ closedCube 0 (3 * L) :=
  Finset.filter_subset _ _

lemma sepGrid_separated {s L : ℕ} (w₁ w₂ : Site)
    (h1 : w₁ ∈ sepGrid s L) (h2 : w₂ ∈ sepGrid s L) (hne : w₁ ≠ w₂) :
    s ≤ supDist w₁ w₂ := by
  have hdiv1 := (Finset.mem_filter.mp h1).2
  have hdiv2 := (Finset.mem_filter.mp h2).2
  have hex : ∃ i : Fin 3, w₁ i ≠ w₂ i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  obtain ⟨k1, hk1⟩ := hdiv1 i
  obtain ⟨k2, hk2⟩ := hdiv2 i
  have hsub : (w₁ - w₂) i = (s : ℤ) * (k1 - k2) := by simp [Pi.sub_apply, hk1, hk2]; ring
  have hk_ne : k1 - k2 ≠ 0 := fun h => hi (by rw [hk1, hk2]; nlinarith)
  have hge : s ≤ ((w₁ - w₂) i).natAbs := by
    rw [hsub, Int.natAbs_mul, Int.natAbs_natCast]
    have h1' : 1 ≤ (k1 - k2).natAbs := Int.natAbs_pos.mpr hk_ne
    exact (Nat.mul_one s).symm.trans_le (Nat.mul_le_mul_left s h1')
  exact hge.trans (Finset.le_sup (f := fun j : Fin 3 => ((w₁ - w₂) j).natAbs) (Finset.mem_univ i))

private lemma sepGrid_disjoint {s L : ℕ} (hs : 1 ≤ s) :
    (sepGrid s L : Set Site).PairwiseDisjoint (fun w => bandCell w s) := by
  intro w₁ h1 w₂ h2 hne
  apply Finset.disjoint_left.mpr
  intro x hx1 hx2
  have hsep := sepGrid_separated w₁ w₂ h1 h2 hne
  unfold bandCell at hx1 hx2
  have h1' := (Fintype.mem_piFinset.mp hx1)
  have h2' := (Fintype.mem_piFinset.mp hx2)
  have hlt : supDist w₁ w₂ < s := by
    unfold supDist supNorm
    rw [Finset.sup_lt_iff (by omega : 0 < s)]
    intro i _
    have a1 := Finset.mem_Ico.mp (h1' i)
    have a2 := Finset.mem_Ico.mp (h2' i)
    have hsub : (w₁ - w₂) i = w₁ i - w₂ i := rfl
    rw [hsub]; omega
  omega

private lemma separator_cell_card (w : Site) (s : ℕ) : (bandCell w s).card = s ^ 3 := by
  unfold bandCell; rw [Fintype.card_piFinset]
  have h1 : ∀ i : Fin 3, (Finset.Ico (w i) (w i + (s : ℤ))).card = s := fun i => by
    rw [Int.card_Ico]; omega
  simp [h1]

lemma sepGrid_card_le {s L : ℕ} (hs : 1 ≤ s) (hL : 100 * s ≤ L) :
    ((sepGrid s L).card : ℝ) ≤ (7 : ℝ) ^ 3 * ((L : ℝ) / (s : ℝ)) ^ 3 := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdisj := sepGrid_disjoint (L := L) hs
  have hsub : (sepGrid s L).biUnion (fun w => bandCell w s) ⊆ closedCube 0 (3 * L + s) := by
    intro x hx
    obtain ⟨w, hw, hxw⟩ := Finset.mem_biUnion.mp hx
    have hw3 := (mem_closedCube_iff_supDist 0 w (3 * L)).mp (sepGrid_subset s L hw)
    have hxws := (mem_closedCube_iff_supDist w x s).mp (bandCell_subset_closedCube w s hxw)
    refine (mem_closedCube_iff_supDist 0 x (3 * L + s)).mpr ?_
    have htri := supDist_triangle_b6 x w 0
    omega
  have hnat : (sepGrid s L).card * s ^ 3 ≤ (7 * L) ^ 3 := by
    calc (sepGrid s L).card * s ^ 3
        = ∑ w ∈ sepGrid s L, (bandCell w s).card := by simp [separator_cell_card]
      _ = ((sepGrid s L).biUnion (fun w => bandCell w s)).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (closedCube 0 (3 * L + s)).card := Finset.card_le_card hsub
      _ = (2 * (3 * L + s) + 1) ^ 3 := card_closedCube_eq 0 (3 * L + s)
      _ ≤ (7 * L) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hr : ((sepGrid s L).card : ℝ) * (s : ℝ) ^ 3 ≤ (7 : ℝ) ^ 3 * (L : ℝ) ^ 3 := by
    exact_mod_cast (by simpa [mul_pow] using hnat : (sepGrid s L).card * s ^ 3 ≤ 7 ^ 3 * L ^ 3)
  rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hs_pos 3)]
  exact hr

lemma gridSnap_mem_sepGrid {s L : ℕ} (hs : 1 ≤ s) {u : Site}
    (hu : u ∈ closedCube 0 (3 * L - s)) (hsL : s ≤ 3 * L) :
    gridSnap s u ∈ sepGrid s L := by
  refine Finset.mem_filter.mpr ⟨?_, fun i => ⟨u i / (s : ℤ), rfl⟩⟩
  have h := gridSnap_mem_closedCube hs hu
  rwa [Nat.sub_add_cancel hsL] at h

/-- Average the cut bound over shells. Each center contributes to at most four
shells through the outer boundary. The contribution from hits is independent of the shell. -/
private lemma separator_shell_average {s_ϱ L_cut : ℕ}
    (hs : 1 ≤ s_ϱ) (hL : 100 * s_ϱ ≤ L_cut)
    (grid_pts : Finset Site) (mass hits : Site → ℝ)
    (hmass : ∀ w, 0 ≤ mass w) (p c r : ℝ) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hshell : ∀ k ∈ Finset.Icc (L_cut / s_ϱ) (2 * (L_cut / s_ϱ)),
      p ≤ c * r * ∑ w ∈ grid_pts,
        ((if supNorm w ≤ k * s_ϱ + s_ϱ ∧ k * s_ϱ ≤ supNorm w + s_ϱ then (1 : ℝ) else 0) +
          hits w) * mass w) :
    p ≤ (4 * c) * r * ((s_ϱ : ℝ) / (L_cut : ℝ)) * (∑ w ∈ grid_pts, mass w) +
      c * r * ∑ w ∈ grid_pts, hits w * mass w := by
  have hs_pos : (0 : ℝ) < (s_ϱ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : (0 : ℝ) < (L_cut : ℝ) := Nat.cast_pos.mpr (by omega)
  let K_shells : Finset ℕ := Finset.Icc (L_cut / s_ϱ) (2 * (L_cut / s_ϱ))
  have hK_card_ge : (L_cut : ℝ) / (s_ϱ : ℝ) ≤ (K_shells.card : ℝ) := by
    have h1 : K_shells.card = 2 * (L_cut / s_ϱ) + 1 - L_cut / s_ϱ := by
      dsimp [K_shells]; rw [Nat.card_Icc]
    have h2 : L_cut < (L_cut / s_ϱ + 1) * s_ϱ :=
      (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self _)
    have h3 : (L_cut : ℝ) ≤ ((L_cut / s_ϱ + 1 : ℕ) : ℝ) * (s_ϱ : ℝ) := by exact_mod_cast h2.le
    rw [div_le_iff₀ hs_pos]
    calc (L_cut : ℝ) ≤ ((L_cut / s_ϱ + 1 : ℕ) : ℝ) * (s_ϱ : ℝ) := h3
      _ = (K_shells.card : ℝ) * (s_ϱ : ℝ) := by congr 1; exact_mod_cast (by omega : L_cut / s_ϱ + 1 = K_shells.card)
  have hK_pos : (0 : ℝ) < (K_shells.card : ℝ) := lt_of_lt_of_le (div_pos hL_pos hs_pos) hK_card_ge
  have hcount_k : ∀ w : Site,
      (∑ k ∈ K_shells, if supNorm w ≤ k * s_ϱ + s_ϱ ∧ k * s_ϱ ≤ supNorm w + s_ϱ then (1 : ℝ) else 0) ≤ 4 := by
    intro w
    let S_w := K_shells.filter fun k => supNorm w ≤ k * s_ϱ + s_ϱ ∧ k * s_ϱ ≤ supNorm w + s_ϱ
    have hsub_Icc : S_w ⊆ Finset.Icc (supNorm w / s_ϱ - 1) (supNorm w / s_ϱ + 2) := by
      intro k hk
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hk).2
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · have : supNorm w / s_ϱ < k + 2 := (Nat.div_lt_iff_lt_mul hs).mpr (by
          rw [Nat.add_mul]; omega)
        omega
      · have : k ≤ supNorm w / s_ϱ + 1 := by
          have hlt := (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self (supNorm w / s_ϱ))
          have : k < supNorm w / s_ϱ + 2 := Nat.lt_of_mul_lt_mul_right (by
            rw [Nat.succ_mul] at hlt; rw [Nat.add_mul]; omega : k * s_ϱ < (supNorm w / s_ϱ + 2) * s_ϱ)
          omega
        omega
    have hcard : S_w.card ≤ 4 :=
      (Finset.card_le_card hsub_Icc).trans (by rw [Nat.card_Icc]; omega)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hcard
  have hinv_le : (K_shells.card : ℝ)⁻¹ ≤ (s_ϱ : ℝ) / (L_cut : ℝ) := by
    rw [inv_le_comm₀ hK_pos (div_pos hs_pos hL_pos), inv_div]
    exact hK_card_ge
  have hsum := Finset.sum_le_sum hshell
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_comm] at hsum
  refine (le_of_mul_le_mul_left ?_ hK_pos)
  refine hsum.trans ?_
  rw [mul_add]
  conv_lhs => rw [Finset.mul_sum]
  conv_rhs => simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hk : (4 : ℝ) ≤ (K_shells.card : ℝ) * (4 * ((s_ϱ : ℝ) / (L_cut : ℝ))) := by
    have hx := mul_le_mul_of_nonneg_left hinv_le hK_pos.le
    rw [mul_inv_cancel₀ hK_pos.ne'] at hx
    linarith only [hx]
  have hbd := mul_le_mul_of_nonneg_right ((hcount_k w).trans hk)
    (mul_nonneg (mul_nonneg hc hr) (hmass w))
  linarith only [hbd]

private lemma separator_support {V : Type} [DecidableEq V] (ι : Site → Option V)
    (Q : Finset Site) {v : V} (hv : embeddedUniform ι Q v ≠ 0) :
    ∃ x ∈ Q, ι x = some v := by
  by_contra h
  push Not at h
  exact hv (Finset.sum_eq_zero fun x hx => by simp [h x hx])

private lemma separator_embedded_average {V : Type} [Fintype V] [DecidableEq V]
    (ι : Site → Option V) (S : Finset Site) (f : V → ℝ) (g : Site → ℝ)
    (hfg : ∀ x ∈ S, ∃ v, ι x = some v ∧ f v = g x) :
    (∑ v : V, embeddedUniform ι S v * f v) = ∑ x ∈ S, uniformWeight S x * g x := by
  unfold embeddedUniform embeddedWeight
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨v, hι, hv⟩ := hfg x hx
  rw [Finset.sum_eq_single v]
  · simp [hι, hv]
  · intro u _ huv
    simp [hι, Ne.symm huv]
  · simp

private lemma separator_covariance (β : ℝ) (hβ : 0 ≤ β) (Λ X Y : Finset Site)
    (hx : X ⊆ Λ) (hy : Y ⊆ Λ) :
    let F := plusBoxGhostGraph β hβ Λ
    let ι : Site → Option (Option Λ) :=
      fun x => if hx : x ∈ Λ then some (some ⟨x, hx⟩) else none
    (∑ u : Option Λ, ∑ v : Option Λ, embeddedUniform ι X u * embeddedUniform ι Y v *
      (F.pair u v - F.pair u none * F.pair v none)) =
    ∑ x ∈ X, ∑ y ∈ Y, uniformWeight X x * uniformWeight Y y * plusBoxCov β Λ x y := by
  intro F ι
  simp_rw [mul_assoc, ← Finset.mul_sum]
  refine separator_embedded_average ι X _ _ fun x hxX => ?_
  refine ⟨some ⟨x, hx hxX⟩, by simp [ι, hx hxX], ?_⟩
  refine separator_embedded_average ι Y _ _ fun y hyY => ?_
  refine ⟨some ⟨y, hy hyY⟩, by simp [ι, hy hyY], ?_⟩
  have hprops := plusBoxGhostGraph_properties β hβ Λ
  unfold F plusBoxCov
  rw [hprops.2.1 ⟨x, hx hxX⟩, hprops.2.1 ⟨y, hy hyY⟩, hprops.2.2.1 ⟨x, hx hxX⟩ ⟨y, hy hyY⟩]

/-- The hit term pays for the whole left side on bad clusters. On all other
clusters use the deterministic estimate, then sum with the cluster law. -/
private lemma separator_expectation {Ω : Type} [Fintype Ω] (P : Ω → ℝ)
    (bad : Ω → Prop) [DecidablePred bad] (b d : Ω → ℝ) (p a c : ℝ)
    (hp : ∀ i, 0 ≤ P i) (hprob : ∑ i, P i = 1)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : ∀ i, 0 ≤ b i) (hd : ∀ i, 0 ≤ d i)
    (hdet : ∀ i, ¬ bad i → p ≤ a * b i + c * d i) :
    p ≤ (∑ i, if bad i then P i else 0) * p +
        a * (∑ i, P i * b i) + c * (∑ i, P i * d i) := by
  have h : ∀ i, P i * p ≤ (if bad i then P i else 0) * p +
      a * (P i * b i) + c * (P i * d i) := by
    intro i
    by_cases hi : bad i
    · rw [ite_eq_left hi]
      exact (le_add_of_nonneg_right (mul_nonneg ha (mul_nonneg (hp i) (hb i)))).trans
        (le_add_of_nonneg_right (mul_nonneg hc (mul_nonneg (hp i) (hd i))))
    · rw [ite_eq_right hi, zero_mul, zero_add, mul_left_comm a, mul_left_comm c, ← mul_add]
      exact mul_le_mul_of_nonneg_left (hdet i hi) (hp i)
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [← Finset.sum_mul, hprob, one_mul, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hh
  exact hh

private lemma separator_pair_average {V Ω : Type} [Fintype V] [Fintype Ω]
    (P : Ω → ℝ) (a b : V → ℝ) (K : Ω → V → V → ℝ) :
    (∑ i, P i * ∑ u, ∑ v, a u * b v * K i u v) =
    ∑ u, ∑ v, a u * b v * ∑ i, P i * K i u v := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

private lemma separator_exposure {V : Type} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (rc : RandomCurrentModel F) (a b : V → ℝ)
    (P Pr : Finset V → ℝ) (B : Finset V)
    (hfub : ∀ u v, (∑ C, if (C ∩ B).Nonempty then P C * F.pairDeleted C u v else 0) =
      ∑ D, rc.compWeight u v D * Pr D) :
    (∑ C, P C * (if (C ∩ B).Nonempty then
      ∑ u, ∑ v, a u * b v * F.pairDeleted C u v else 0)) =
    ∑ D, compWeightMeasure rc a b D * Pr D := by
  let Q := fun C => if (C ∩ B).Nonempty then P C else 0
  have hs : ∀ u v, (∑ C, Q C * F.pairDeleted C u v) =
      ∑ D, Pr D * rc.compWeight u v D := by
    intro u v
    simp only [Q, ite_mul, zero_mul, hfub]
    exact Finset.sum_congr rfl fun D _ => mul_comm _ _
  have heq : (∑ C, Q C * ∑ u, ∑ v, a u * b v * F.pairDeleted C u v) =
      ∑ D, Pr D * compWeightMeasure rc a b D := by
    unfold compWeightMeasure
    rw [separator_pair_average Q a b F.pairDeleted,
      separator_pair_average Pr a b (fun D u v => rc.compWeight u v D)]
    simp_rw [hs]
  simp only [Q, ite_mul, zero_mul] at heq
  simp only [mul_ite, mul_zero]
  exact heq.trans (Finset.sum_congr rfl fun D _ => mul_comm _ _)

private lemma separator_swap {Ω : Type} [Fintype Ω] (P : Ω → ℝ)
    (W : Finset Site) (m : Ω → Site → ℝ) :
    (∑ i, P i * ∑ w ∈ W, m i w) = ∑ w ∈ W, ∑ i, P i * m i w := by
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

set_option maxHeartbeats 2400000 in
/-- **Complete Discharge of `B6` (`ordered_lem_4_1_cluster_separator`):**
proved from `Stage1PublishedInputs Δ E δ`, `HuangPositivePrediction`, and `HuangVisitMoments`
for all scales `s_ϱ` with `((20 * s_ϱ : ℕ) : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ)`. -/
theorem ordered_lem_4_1_cluster_separator_of_huang {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hPred : HuangPositivePrediction)
    (hVisits : HuangVisitMoments) :
    ∃ cstar C_cl : ℝ, 0 < cstar ∧ 1 ≤ C_cl ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        ∀ (hβ : 0 ≤ β) (M_box s_ϱ L_cut : ℕ),
          1 ≤ s_ϱ → 100 * s_ϱ ≤ L_cut → 4 * L_cut < M_box →
          ((20 * s_ϱ : ℕ) : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ) →
          let Λ := cube M_box
          let F := plusBoxGhostGraph β hβ Λ
          let ι_Λ : Site → Option (Option Λ) :=
            fun x => if hx : x ∈ Λ then some (some ⟨x, hx⟩) else none
          let ω_0 : Option Λ → ℝ := embeddedUniform ι_Λ (closedCube 0 s_ϱ)
          let V_band (w : Site) : Option Λ → ℝ := embeddedUniform ι_Λ (bandSet w s_ϱ)
          let B_cube (z : Site) : Finset (Option Λ) :=
            embeddedFinset ι_Λ (closedCube z s_ϱ)
          ∀ (rc : RandomCurrentModel F) (m_ub : ℝ),
            0 < m_ub →
            (∀ x ∈ closedCube 0 (3 * L_cut + 20 * s_ϱ), ∀ h : x ∈ Λ,
              F.pair (some ⟨x, h⟩) none ≤ 2 * m_ub) →
            ∃ (grid_pts : Finset Site) (Pr_conn : Finset (Option Λ) → Site → ℝ),
              grid_pts ⊆ closedCube 0 (3 * L_cut) ∧
              (grid_pts.card : ℝ) ≤ C_cl * ((L_cut : ℝ) / (s_ϱ : ℝ)) ^ 3 ∧
              (∀ w₁ ∈ grid_pts, ∀ w₂ ∈ grid_pts, w₁ ≠ w₂ → s_ϱ ≤ supDist w₁ w₂) ∧
              (∀ D z, 0 ≤ Pr_conn D z ∧ Pr_conn D z ≤ 1 ∧
                Pr_conn D z ≤
                  ((F.deleteVertices D).condMeanOnConst (B_cube z) true
                    (fun σ => spin (σ none))) ^ 2) ∧
              F.pairMeasure ω_0 (fun v => if v = none then 1 else 0) ≤
                C_cl * (m_ub ^ 2 / criticalA s_ϱ) *
                  F.pairMeasure ω_0 (fun v => if v = none then 1 else 0) +
                C_cl * (m_ub / criticalA s_ϱ) * ((s_ϱ : ℝ) / (L_cut : ℝ)) *
                  (∑ w ∈ grid_pts, ∑ x ∈ closedCube 0 s_ϱ, ∑ y ∈ bandSet w s_ϱ,
                    uniformWeight (closedCube 0 s_ϱ) x * uniformWeight (bandSet w s_ϱ) y *
                      plusBoxCov β Λ x y) +
                C_cl * (m_ub / criticalA s_ϱ) *
                  (∑ w ∈ grid_pts, ∑ z ∈ grid_pts.filter (fun z => supDist w z ≤ 24 * s_ϱ),
                    ∑ D : Finset (Option Λ),
                      compWeightMeasure rc ω_0 (V_band w) D * Pr_conn D z) := by
  obtain ⟨cp, P', C_band, ν₀, hcp, hP', hCb, hν₀, hpin_ev⟩ :=
    therm_ordered_band_and_pin_of_huang h hPred hVisits
  obtain ⟨cloc, c_loc, C_loc, hcloc, hcloc_pos, hCloc_pos, hloc_ev⟩ := h.upstream.local_est.exists_cstar
  let C_loss : ℝ := 1 + (13 : ℝ) ^ 3 * C_loc ^ 2 / (1 - (2 : ℝ) ^ (-ν₀))
  have hq_lt1 : (2 : ℝ) ^ (-ν₀) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hν₀)
  have hCloss_ge1 : 1 ≤ C_loss := by
    dsimp [C_loss]; have : 0 < 1 - (2 : ℝ) ^ (-ν₀) := sub_pos.mpr hq_lt1
    linarith [show 0 ≤ (13 : ℝ) ^ 3 * C_loc ^ 2 / (1 - (2 : ℝ) ^ (-ν₀)) by positivity]
  let C_hit : ℝ := (125 : ℝ) ^ 3 * (4 * C_band ^ 2)
  let C_pin_prod : ℝ := 2 * C_band ^ 2 * C_loss ^ P'
  let C_cl : ℝ := max ((7 : ℝ) ^ 3) (max C_hit (max (4 * C_pin_prod) C_pin_prod))
  have hCb_pos : 0 < C_band := zero_lt_one.trans_le hCb
  have hCloss_pos : 0 < C_loss := zero_lt_one.trans_le hCloss_ge1
  have hCpin_pos : 0 < C_pin_prod := by unfold C_pin_prod; positivity
  have hCcl_ge1 : 1 ≤ C_cl := le_trans (by norm_num : (1 : ℝ) ≤ (7 : ℝ) ^ 3) (le_max_left _ _)
  have hChit_le : C_hit ≤ C_cl := (le_max_left _ _).trans (le_max_right _ _)
  have hC4pin_le : 4 * C_pin_prod ≤ C_cl := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hCpin_le : C_pin_prod ≤ C_cl := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨min cp cloc, C_cl, lt_min hcp hcloc, hCcl_ge1, ?_⟩
  filter_upwards [hpin_ev, hloc_ev] with β hpin hloc
  intro hβ M_box s_ϱ L_cut hs hL hM hsize Λ F ι_Λ ω_0 V_band B_cube rc m_ub hm_pos hpair_ub
  have hAs_pos : 0 < criticalA s_ϱ := h.critical.criticalA_pos s_ϱ
  have hs_pos : (0 : ℝ) < (s_ϱ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpin_size : ((20 * s_ϱ : ℕ) : ℝ) ≤ cp * (firstExcessScale β δ : ℝ) :=
    hsize.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  have hloc_size : (s_ϱ : ℝ) ≤ cloc * (firstExcessScale β δ : ℝ) := by
    have h1 : (s_ϱ : ℝ) ≤ ((20 * s_ϱ : ℕ) : ℝ) := by exact_mod_cast (by omega : s_ϱ ≤ 20 * s_ϱ)
    exact h1.trans (hsize.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)))
  obtain ⟨P_C, Pr_raw, hPC_nn, _, hPC_sum, hPC_hit, hPr_bd, hPC_cov, hPC_fub⟩ :=
    exists_twoCurr_cluster_law F rc none
  let grid_pts : Finset Site := sepGrid s_ϱ L_cut
  let Pr_conn : Finset (Option Λ) → Site → ℝ := fun D z => Pr_raw D (B_cube z)
  have hnone_not_ι : ∀ x : Site, ι_Λ x ≠ some none := fun x h => by
    dsimp [ι_Λ] at h; split_ifs at h; simp at h
  have hnone_not_B : ∀ z : Site, none ∉ B_cube z := fun z hmem => by
    obtain ⟨x, _, hx⟩ := (mem_embeddedFinset ι_Λ (closedCube z s_ϱ) none).mp hmem
    exact hnone_not_ι x hx
  have hΛ_eq : Λ = closedCube 0 M_box := by unfold Λ cube closedCube; simp
  have hsub_Λ : ∀ {R : ℕ}, R ≤ M_box → closedCube 0 R ⊆ Λ := fun hR => by
    rw [hΛ_eq]; exact AppA1Local261GProof.closedCube_mono 0 hR
  have hHom_cube : ∀ (z : Site) (R : ℕ), 1 ≤ R → closedCube z R ⊆ closedCube 0 (M_box - 1) →
      IsHomogeneousInCube F ι_Λ β z R := by
    intro z R hR hsub
    have hsubM : closedCube z R ⊆ Λ := hsub.trans (hsub_Λ (Nat.sub_le M_box 1))
    refine (plusBoxGhostGraph_properties β hβ Λ).2.2.2 hR hsubM fun x hx => ?_
    intro y hy
    have hxM : supDist x 0 ≤ M_box - 1 :=
      (mem_closedCube_iff_supDist 0 x (M_box - 1)).mp (hsub (AppA1Local261GProof.closedCube_mono z (Nat.sub_le R 1) hx))
    have hadj : Adjacent x y := (AppA1Local261GProof.mem_neighbours_iff_adjacent x y).mp hy
    have hxy := supDist_adj_eq_one_b6 hadj
    have htri := supDist_triangle_b6 y x 0
    rw [supDist_symm_b6 y x] at htri
    exact hsub_Λ le_rfl ((mem_closedCube_iff_supDist 0 y M_box).mpr (by omega))
  -- A common pin bound for all nonempty subsets of each grid cube.
  have hF_pin_ub : ∀ (w : Site) (P_set : Finset (Option Λ)),
      w ∈ closedCube 0 (3 * L_cut) → P_set.Nonempty → P_set ⊆ B_cube w →
      F.condMeanOnConst P_set true (fun σ => spin (σ none)) ≤
        C_band * (2 * m_ub) / √(criticalA s_ϱ) := by
    intro w P_set hw hPne hPB
    have hsub20 : closedCube w (20 * s_ϱ) ⊆ closedCube 0 (M_box - 1) := by
      intro x hx
      have h1 := (mem_closedCube_iff_supDist 0 w (3 * L_cut)).mp hw
      have h2 := (mem_closedCube_iff_supDist w x (20 * s_ϱ)).mp hx
      have h3 := supDist_triangle_b6 x w 0
      exact (mem_closedCube_iff_supDist 0 x (M_box - 1)).mpr (by omega)
    have hHom_w := hHom_cube w (20 * s_ϱ) (by omega) hsub20
    have hbl1 : bandLoss F F ι_Λ w s_ϱ ν₀ = 1 := by
      unfold bandLoss; simp
    have hpinF := (hpin F F ι_Λ w s_ϱ hs hpin_size hHom_w (fun _ _ => le_rfl)).2
      P_set none hPne (fun p hp => (mem_embeddedFinset ι_Λ (closedCube w s_ϱ) p).mp (hPB hp))
      (fun y _ => hnone_not_ι y)
    rw [hbl1, Real.one_rpow, mul_one] at hpinF
    refine hpinF.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hCb)) (Real.sqrt_nonneg _))
    -- Bound `F.pairMeasure δ_g (V_band w) ≤ 2 * m_ub`.
    have hpair_symm : ∀ v : Option Λ, F.pair none v = F.pair v none := fun v => by
      unfold FiniteGraph.pair FiniteGraph.expect; congr 1; funext σ; ring
    have hsum_V : ∑ v : Option Λ, V_band w v = 1 := by
      refine embeddedUniform_sum_eq_one ι_Λ (bandSet w s_ϱ)
        (bandSet_nonempty_and_dist w hs).1 ?_
      intro x hx
      have hx_in : x ∈ closedCube 0 (3 * L_cut + 20 * s_ϱ) := by
        have h1 := (mem_closedCube_iff_supDist 0 w (3 * L_cut)).mp hw
        have h2 := (mem_closedCube_iff_supDist w x (6 * s_ϱ)).mp (Finset.mem_sdiff.mp hx).1
        have h3 := supDist_triangle_b6 x w 0
        exact (mem_closedCube_iff_supDist 0 x (3 * L_cut + 20 * s_ϱ)).mpr (by omega)
      have hxΛ : x ∈ Λ := hsub_Λ (by omega : 3 * L_cut + 20 * s_ϱ ≤ M_box) hx_in
      simp [ι_Λ, hxΛ]
    have hpm_eq : F.pairMeasure (fun v => if v = none then 1 else 0) (V_band w) =
        ∑ v : Option Λ, V_band w v * F.pair v none := by
      unfold FiniteGraph.pairMeasure
      rw [Finset.sum_eq_single none (fun v _ hv => by simp [hv]) (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, one_mul]
      exact Finset.sum_congr rfl fun v _ => by rw [hpair_symm]
    rw [hpm_eq]
    calc ∑ v : Option Λ, V_band w v * F.pair v none
        ≤ ∑ v : Option Λ, V_band w v * (2 * m_ub) := by
          refine Finset.sum_le_sum fun v _ => ?_
          by_cases hv0 : V_band w v = 0
          · rw [hv0, zero_mul, zero_mul]
          · refine mul_le_mul_of_nonneg_left ?_ (embeddedUniform_nonneg ι_Λ (bandSet w s_ϱ) v)
            obtain ⟨x, hx, hιx⟩ := separator_support ι_Λ (bandSet w s_ϱ) hv0
            have hx_in : x ∈ closedCube 0 (3 * L_cut + 20 * s_ϱ) := by
              have h1 := (mem_closedCube_iff_supDist 0 w (3 * L_cut)).mp hw
              have h2 := (mem_closedCube_iff_supDist w x (6 * s_ϱ)).mp (Finset.mem_sdiff.mp hx).1
              have h3 := supDist_triangle_b6 x w 0
              exact (mem_closedCube_iff_supDist 0 x (3 * L_cut + 20 * s_ϱ)).mpr (by omega)
            have hxΛ : x ∈ Λ := hsub_Λ (by omega : 3 * L_cut + 20 * s_ϱ ≤ M_box) hx_in
            have hv_eq : v = some ⟨x, hxΛ⟩ := by
              dsimp [ι_Λ] at hιx; rw [dite_eq_left hxΛ] at hιx; exact (Option.some.inj hιx).symm
            rw [hv_eq]; exact hpair_ub x hx_in hxΛ
      _ = (∑ v : Option Λ, V_band w v) * (2 * m_ub) := (Finset.sum_mul _ _ _).symm
      _ = 2 * m_ub := by rw [hsum_V, one_mul]
  refine ⟨grid_pts, Pr_conn, sepGrid_subset s_ϱ L_cut,
    (sepGrid_card_le hs hL).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    fun w₁ h1 w₂ h2 hne => sepGrid_separated w₁ w₂ h1 h2 hne,
    fun D z => hPr_bd D (B_cube z) (hnone_not_B z), ?_⟩
  -- Cover the central cube to bound the probability that the cluster reaches it.
  let Q60_V : Finset (Option Λ) := embeddedFinset ι_Λ (closedCube 0 (60 * s_ϱ))
  let cover60 : Finset Site := (sepGrid s_ϱ L_cut).filter fun z => z ∈ closedCube 0 (61 * s_ϱ)
  have hcover60_sub : Q60_V ⊆ cover60.biUnion B_cube := by
    intro v hv
    obtain ⟨x, hx60, hιx⟩ := (mem_embeddedFinset ι_Λ (closedCube 0 (60 * s_ϱ)) v).mp hv
    let z := gridSnap s_ϱ x
    have hz_in : z ∈ cover60 := Finset.mem_filter.mpr
      ⟨gridSnap_mem_sepGrid hs (AppA1Local261GProof.closedCube_mono 0 (by omega : 60 * s_ϱ ≤ 3 * L_cut - s_ϱ) hx60) (by omega),
       AppA1Local261GProof.closedCube_mono 0 (by omega : 60 * s_ϱ + s_ϱ ≤ 61 * s_ϱ)
         (gridSnap_mem_closedCube hs hx60)⟩
    refine Finset.mem_biUnion.mpr ⟨z, hz_in, (mem_embeddedFinset ι_Λ (closedCube z s_ϱ) v).mpr
      ⟨x, bandCell_subset_closedCube z s_ϱ (mem_bandCell_gridSnap hs x), hιx⟩⟩
  have hcover60_card : (cover60.card : ℝ) ≤ (125 : ℝ) ^ 3 := by
    have hdisj : (cover60 : Set Site).PairwiseDisjoint (fun z => bandCell z s_ϱ) :=
      fun _ h₁ _ h₂ => sepGrid_disjoint (L := L_cut) hs (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1
    have hsub62 : cover60.biUnion (fun z => bandCell z s_ϱ) ⊆ closedCube 0 (62 * s_ϱ) := by
      intro x hx; obtain ⟨z, hz, hxz⟩ := Finset.mem_biUnion.mp hx
      have hz61 := (mem_closedCube_iff_supDist 0 z (61 * s_ϱ)).mp (Finset.mem_filter.mp hz).2
      have hxzs := (mem_closedCube_iff_supDist z x s_ϱ).mp (bandCell_subset_closedCube z s_ϱ hxz)
      refine (mem_closedCube_iff_supDist 0 x (62 * s_ϱ)).mpr ?_
      have := supDist_triangle_b6 x z 0; omega
    have hnat : cover60.card * s_ϱ ^ 3 ≤ (125 * s_ϱ) ^ 3 := by
      calc cover60.card * s_ϱ ^ 3 = ∑ z ∈ cover60, (bandCell z s_ϱ).card := by simp [separator_cell_card]
        _ = (cover60.biUnion (fun z => bandCell z s_ϱ)).card := (Finset.card_biUnion hdisj).symm
        _ ≤ (closedCube 0 (62 * s_ϱ)).card := Finset.card_le_card hsub62
        _ = (2 * (62 * s_ϱ) + 1) ^ 3 := card_closedCube_eq 0 (62 * s_ϱ)
        _ ≤ (125 * s_ϱ) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hr : (cover60.card : ℝ) * (s_ϱ : ℝ) ^ 3 ≤ (125 : ℝ) ^ 3 * (s_ϱ : ℝ) ^ 3 := by
      exact_mod_cast (by simpa [mul_pow] using hnat : cover60.card * s_ϱ ^ 3 ≤ 125 ^ 3 * s_ϱ ^ 3)
    exact le_of_mul_le_mul_right hr (pow_pos hs_pos 3)
  have hHit60_le : (∑ C : Finset (Option Λ), if (C ∩ Q60_V).Nonempty then P_C C else 0) ≤
      C_hit * (m_ub ^ 2 / criticalA s_ϱ) := by
    have hunion : ∀ C : Finset (Option Λ),
        (if (C ∩ Q60_V).Nonempty then P_C C else 0) ≤
        ∑ z ∈ cover60, if (C ∩ B_cube z).Nonempty then P_C C else 0 := by
      intro C
      by_cases hhit : (C ∩ Q60_V).Nonempty
      · rw [ite_eq_left hhit]
        obtain ⟨v, hv⟩ := hhit
        obtain ⟨hvC, hvQ⟩ := Finset.mem_inter.mp hv
        obtain ⟨z₀, hz₀, hvB⟩ := Finset.mem_biUnion.mp (hcover60_sub hvQ)
        have hne : (C ∩ B_cube z₀).Nonempty := ⟨v, Finset.mem_inter.mpr ⟨hvC, hvB⟩⟩
        calc P_C C = if (C ∩ B_cube z₀).Nonempty then P_C C else 0 := (ite_eq_left hne).symm
          _ ≤ ∑ z ∈ cover60, if (C ∩ B_cube z).Nonempty then P_C C else 0 :=
              Finset.single_le_sum (f := fun z => if (C ∩ B_cube z).Nonempty then P_C C else 0)
                (fun z _ => by split_ifs; exact hPC_nn C; exact le_rfl) hz₀
      · rw [ite_eq_right hhit]
        exact Finset.sum_nonneg fun z _ => by split_ifs; exact hPC_nn C; exact le_rfl
    calc (∑ C : Finset (Option Λ), if (C ∩ Q60_V).Nonempty then P_C C else 0)
        ≤ ∑ C : Finset (Option Λ), ∑ z ∈ cover60, if (C ∩ B_cube z).Nonempty then P_C C else 0 :=
          Finset.sum_le_sum fun C _ => hunion C
      _ = ∑ z ∈ cover60, ∑ C : Finset (Option Λ), if (C ∩ B_cube z).Nonempty then P_C C else 0 :=
          Finset.sum_comm
      _ ≤ ∑ z ∈ cover60, (4 * C_band ^ 2) * (m_ub ^ 2 / criticalA s_ϱ) := by
          refine Finset.sum_le_sum fun z hz => ?_
          have hz3L : z ∈ closedCube 0 (3 * L_cut) := sepGrid_subset s_ϱ L_cut (Finset.mem_filter.mp hz).1
          have hBne : (B_cube z).Nonempty := by
            have hzΛ : z ∈ Λ := hsub_Λ (by omega : 3 * L_cut ≤ M_box) hz3L
            exact ⟨some ⟨z, hzΛ⟩, (mem_embeddedFinset ι_Λ (closedCube z s_ϱ) _).mpr
              ⟨z, (mem_closedCube_iff_supDist z z s_ϱ).mpr (by simp [supDist, supNorm]), by simp [ι_Λ, hzΛ]⟩⟩
          have h1 := hPC_hit (B_cube z) (hnone_not_B z)
          have h2 := hF_pin_ub z (B_cube z) hz3L hBne (Finset.Subset.refl _)
          have hcm_nn := fg_condMeanOnConst_nonneg F (B_cube z) none
          calc _ ≤ (F.condMeanOnConst (B_cube z) true (fun σ => spin (σ none))) ^ 2 := h1
            _ ≤ (C_band * (2 * m_ub) / √(criticalA s_ϱ)) ^ 2 := pow_le_pow_left₀ hcm_nn h2 2
            _ = (4 * C_band ^ 2) * (m_ub ^ 2 / criticalA s_ϱ) := by
                rw [div_pow, Real.sq_sqrt hAs_pos.le]; ring
      _ = (cover60.card : ℝ) * ((4 * C_band ^ 2) * (m_ub ^ 2 / criticalA s_ϱ)) := by simp
      _ ≤ (125 : ℝ) ^ 3 * ((4 * C_band ^ 2) * (m_ub ^ 2 / criticalA s_ϱ)) :=
          mul_le_mul_of_nonneg_right hcover60_card (by positivity)
      _ = C_hit * (m_ub ^ 2 / criticalA s_ϱ) := by dsimp [C_hit]; ring
  -- Average the deterministic cut over shells for each cluster missing the central cube.
  let mass := fun (C : Finset (Option Λ)) (w : Site) =>
    ∑ u : Option Λ, ∑ v : Option Λ, ω_0 u * V_band w v * F.pairDeleted C u v
  let near := fun w => grid_pts.filter (fun z => supDist w z ≤ 24 * s_ϱ)
  let hitMass := fun (C : Finset (Option Λ)) (w z : Site) =>
    if (C ∩ B_cube z).Nonempty then mass C w else 0
  let boundary := fun C => ∑ w ∈ grid_pts, mass C w
  let exposure := fun C => ∑ w ∈ grid_pts, ∑ z ∈ near w, hitMass C w z
  have hmass : ∀ C w, 0 ≤ mass C w := fun C w =>
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      mul_nonneg (mul_nonneg (embeddedUniform_nonneg ι_Λ _ u) (embeddedUniform_nonneg ι_Λ _ v))
        (pairDeleted_bounds F C u v).1
  let K_shells : Finset ℕ := Finset.Icc (L_cut / s_ϱ) (2 * (L_cut / s_ϱ))
  have hdet_cut : ∀ C : Finset (Option Λ), ¬ (C ∩ Q60_V).Nonempty →
      F.pairMeasure ω_0 (fun v => if v = none then 1 else 0) ≤
        (4 * C_pin_prod) * (m_ub / criticalA s_ϱ) * ((s_ϱ : ℝ) / (L_cut : ℝ)) * boundary C +
        C_pin_prod * (m_ub / criticalA s_ϱ) * exposure C := by
    intro C hno60
    let J := F.deleteVertices C
    have hJF : J.IsSubgraph F := deleteVertices_isSubgraph F C
    -- Set of sites in `Λ` belonging to `C`:
    let C_sites : Finset Site := Λ.filter fun c => ∃ hc : c ∈ Λ, some ⟨c, hc⟩ ∈ C
    have hC_sites_far0 : ∀ c ∈ C_sites, 60 * s_ϱ < supNorm c := by
      intro c hc
      obtain ⟨hcΛ, hmemC⟩ := (Finset.mem_filter.mp hc).2
      by_contra hle; push Not at hle
      apply hno60
      refine ⟨some ⟨c, hcΛ⟩, Finset.mem_inter.mpr ⟨hmemC, (mem_embeddedFinset ι_Λ (closedCube 0 (60 * s_ϱ)) _).mpr
        ⟨c, (mem_closedCube_iff_supDist 0 c (60 * s_ϱ)).mpr (by rwa [supDist_zero_right]), by simp [ι_Λ, hcΛ]⟩⟩⟩
    -- For each `k ∈ K_shells`, let `l = k * s_ϱ` and build the separating set `S_l`.
    have hshell_bound : ∀ k ∈ K_shells,
        F.pairMeasure ω_0 (fun v => if v = none then 1 else 0) ≤
          C_pin_prod * (m_ub / criticalA s_ϱ) *
            ∑ w ∈ grid_pts,
              ((if supNorm w ≤ k * s_ϱ + s_ϱ ∧ k * s_ϱ ≤ supNorm w + s_ϱ then (1 : ℝ) else 0) +
               ∑ z ∈ grid_pts.filter (fun z => supDist w z ≤ 24 * s_ϱ),
                 if (C ∩ B_cube z).Nonempty then (1 : ℝ) else 0) *
              (∑ u : Option Λ, ∑ v : Option Λ, ω_0 u * V_band w v * F.pairDeleted C u v) := by
      intro k hk
      have hk_lo : L_cut / s_ϱ ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_hi : k ≤ 2 * (L_cut / s_ϱ) := (Finset.mem_Icc.mp hk).2
      let l : ℕ := k * s_ϱ
      have hl_lo : 99 * s_ϱ ≤ l := by
        have : 100 ≤ L_cut / s_ϱ := (Nat.le_div_iff_mul_le (show 0 < s_ϱ from hs)).mpr hL
        exact Nat.mul_le_mul_right _ (show 99 ≤ k by omega)
      have hl_hi : l ≤ 2 * L_cut := by
        have : (L_cut / s_ϱ) * s_ϱ ≤ L_cut := Nat.div_mul_le_self L_cut s_ϱ
        exact (Nat.mul_le_mul_right _ hk_hi).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ this)
      -- Good region `A_l` inside `Q_l(0)` at distance `> 20 * s_ϱ` from `C_sites`:
      let A_l : Finset Site := (closedCube 0 l).filter fun u => ∀ c ∈ C_sites, 20 * s_ϱ < supDist u c
      let S_l : Finset Site := A_l.filter fun u => ∃ v : Site, Adjacent u v ∧ v ∉ A_l
      let U_sites : Finset Site := A_l \ S_l
      let U_V : Finset (Option Λ) := embeddedFinset ι_Λ U_sites
      let P_w (w : Site) : Finset (Option Λ) := embeddedFinset ι_Λ (S_l.filter fun u => gridSnap s_ϱ u = w)
      -- Every `u ∈ S_l` snaps to a grid point `gridSnap s_ϱ u ∈ grid_pts`.
      have hSl_snap : ∀ u ∈ S_l, gridSnap s_ϱ u ∈ grid_pts := fun u hu => by
        have hu_l : u ∈ closedCube 0 l := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
        exact gridSnap_mem_sepGrid hs (AppA1Local261GProof.closedCube_mono 0 (by omega : l ≤ 3 * L_cut - s_ϱ) hu_l) (by omega)
      have hbiUnion_P : grid_pts.biUnion P_w = embeddedFinset ι_Λ S_l := by
        ext v; simp only [Finset.mem_biUnion, P_w, mem_embeddedFinset, Finset.mem_filter]
        constructor
        · rintro ⟨w, _, u, ⟨hu, _⟩, hιu⟩; exact ⟨u, hu, hιu⟩
        · rintro ⟨u, hu, hιu⟩; exact ⟨gridSnap s_ϱ u, hSl_snap u hu, u, ⟨hu, rfl⟩, hιu⟩
      -- Disjointness `U_V` and `grid_pts.biUnion P_w`:
      have hdisj_UP : Disjoint U_V (grid_pts.biUnion P_w) := by
        rw [hbiUnion_P, Finset.disjoint_left]
        intro v hvU hvS
        obtain ⟨u₁, hu₁, hι1⟩ := (mem_embeddedFinset ι_Λ U_sites v).mp hvU
        obtain ⟨u₂, hu₂, hι2⟩ := (mem_embeddedFinset ι_Λ S_l v).mp hvS
        have h1Λ : u₁ ∈ Λ := hsub_Λ (by omega : l ≤ M_box) (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu₁).1).1
        have h2Λ : u₂ ∈ Λ := hsub_Λ (by omega : l ≤ M_box) (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).1).1
        simp only [ι_Λ, h1Λ, h2Λ, ↓reduceDIte, Option.some.injEq] at hι1 hι2
        have heq : u₁ = u₂ := by
          have : some (⟨u₁, h1Λ⟩ : Λ) = some ⟨u₂, h2Λ⟩ := hι1.trans hι2.symm
          exact congrArg Subtype.val (Option.some.inj this)
        exact (Finset.mem_sdiff.mp hu₁).2 (heq ▸ hu₂)
      -- `F` is homogeneous in `closedCube 0 (l + 2)` (since `l + 2 ≤ 2 * L_cut + 2 ≤ M_box - 1`),
      -- so any edge from `U_V` goes to an adjacent site in `A_l = U_sites ∪ S_l`, hence inside `U_V ∪ S_V`.
      have hHom_l : IsHomogeneousInCube F ι_Λ β 0 (l + 2) :=
        hHom_cube 0 (l + 2) (by omega) (AppA1Local261GProof.closedCube_mono 0 (by omega))
      have hcut_U : ∀ u ∈ U_V, ∀ v : Option Λ, v ∉ U_V → v ∉ grid_pts.biUnion P_w → F.J u v = 0 := by
        intro u huU v hvU hvS
        rw [hbiUnion_P] at hvS
        obtain ⟨x, hxU, hιx⟩ := (mem_embeddedFinset ι_Λ U_sites u).mp huU
        have hxA : x ∈ A_l := (Finset.mem_sdiff.mp hxU).1
        have hxNotS : x ∉ S_l := (Finset.mem_sdiff.mp hxU).2
        have hxl : x ∈ closedCube 0 l := (Finset.mem_filter.mp hxA).1
        have hx_pred : supDist x 0 < l + 2 :=
          ((mem_closedCube_iff_supDist 0 x l).mp hxl).trans_lt (by omega)
        have hJeq := hHom_l.interior_bonds x hx_pred u hιx v
        rw [hJeq]
        refine ite_eq_right fun ⟨y, hy, hιy, hadj⟩ => ?_
        have hyA : y ∈ A_l := by
          by_contra hnotA; exact hxNotS (Finset.mem_filter.mpr ⟨hxA, y, hadj, hnotA⟩)
        by_cases hyS : y ∈ S_l
        · exact hvS ((mem_embeddedFinset ι_Λ S_l v).mpr ⟨y, hyS, hιy⟩)
        · exact hvU ((mem_embeddedFinset ι_Λ U_sites v).mpr ⟨y, Finset.mem_sdiff.mpr ⟨hyA, hyS⟩, hιy⟩)
      -- The cluster misses the good region, including the entire cut.
      have hA_disj : ∀ (T : Finset Site), T ⊆ A_l →
          ∀ v ∈ embeddedFinset ι_Λ T, v ∉ C := by
        intro T hT v hv hvC
        obtain ⟨y, hy, hιy⟩ := (mem_embeddedFinset ι_Λ T v).mp hv
        have hyA := hT hy
        have hyΛ : y ∈ Λ := hsub_Λ (by omega : l ≤ M_box) (Finset.mem_filter.mp hyA).1
        have hv_eq : v = some ⟨y, hyΛ⟩ := by
          dsimp [ι_Λ] at hιy
          rw [dite_eq_left hyΛ] at hιy
          exact (Option.some.inj hιy).symm
        have hfar := (Finset.mem_filter.mp hyA).2 y (Finset.mem_filter.mpr ⟨hyΛ, hyΛ, hv_eq ▸ hvC⟩)
        simp [supDist, supNorm] at hfar
      have hU_disj : ∀ v ∈ U_V, v ∉ C := hA_disj U_sites Finset.sdiff_subset
      have hS_disj : ∀ v ∈ grid_pts.biUnion P_w, v ∉ C := by
        rw [hbiUnion_P]
        exact hA_disj S_l (Finset.filter_subset _ _)
      -- Deleting the cluster preserves every edge incident to the interior.
      have hJ_eq_U : ∀ u ∈ U_V, ∀ v : Option Λ, J.J u v = F.J u v := by
        intro u huU v
        dsimp [J, FiniteGraph.deleteVertices]
        by_cases hvC : v ∈ C
        · rw [ite_eq_left (Or.inr hvC)]
          exact (hcut_U u huU v (fun h => hU_disj v h hvC) (fun h => hS_disj v h hvC)).symm
        · rw [ite_eq_right (fun h => h.elim (hU_disj u huU) hvC)]
      -- `none ∉ U_V` and `none ∉ grid_pts.biUnion P_w`:
      have hnoneU : none ∉ U_V := fun h => by
        obtain ⟨x, _, hx⟩ := (mem_embeddedFinset ι_Λ U_sites none).mp h; exact hnone_not_ι x hx
      have hnoneS : none ∉ grid_pts.biUnion P_w := by
        rw [hbiUnion_P]; intro h; obtain ⟨x, _, hx⟩ := (mem_embeddedFinset ι_Λ S_l none).mp h; exact hnone_not_ι x hx
      -- Every `x ∈ closedCube 0 s_ϱ` lies in `U_sites` (hence `some ⟨x, hxΛ⟩ ∈ U_V`).
      have hQ0_sub_U : ∀ x ∈ closedCube 0 s_ϱ, x ∈ U_sites := by
        intro x hx0
        have hxs : supNorm x ≤ s_ϱ := by rw [← supDist_zero_right]; exact (mem_closedCube_iff_supDist 0 x s_ϱ).mp hx0
        have hxA : x ∈ A_l := Finset.mem_filter.mpr ⟨AppA1Local261GProof.closedCube_mono 0 (by omega) hx0, fun c hc => by
          have hc60 := hC_sites_far0 c hc
          have htri := supDist_triangle_b6 c x 0
          rw [supDist_zero_right, supDist_zero_right, supDist_symm_b6 c x] at htri
          omega⟩
        refine Finset.mem_sdiff.mpr ⟨hxA, fun hxS => ?_⟩
        obtain ⟨y, hadj, hyNotA⟩ := (Finset.mem_filter.mp hxS).2
        apply hyNotA
        have hxy1 := supDist_adj_eq_one_b6 hadj
        have hynorm : supNorm y ≤ s_ϱ + 1 := by
          have htri := supDist_triangle_b6 y x 0
          rw [supDist_zero_right, supDist_zero_right, supDist_symm_b6 y x] at htri; omega
        refine Finset.mem_filter.mpr ⟨(mem_closedCube_iff_supDist 0 y l).mpr (by rw [supDist_zero_right]; omega), fun c hc => ?_⟩
        have hc60 := hC_sites_far0 c hc
        have htri := supDist_triangle_b6 c y 0
        rw [supDist_zero_right, supDist_zero_right, supDist_symm_b6 c y] at htri; omega
      -- Each nonempty pin set is contained in its grid cube. Its neighborhood
      -- misses the cluster and the inner cube. The center is close either to
      -- the shell boundary or to a grid cube hit by the cluster.
      have hPw_props : ∀ w ∈ grid_pts, (P_w w).Nonempty →
          P_w w ⊆ B_cube w ∧
          (∀ q ∈ closedCube w (10 * s_ϱ), ∀ vq : Option Λ, ι_Λ q = some vq → vq ∉ C) ∧
          bandLoss F J ι_Λ w s_ϱ ν₀ ≤ C_loss ∧
          (∀ x ∈ closedCube 0 s_ϱ, ∀ y ∈ closedCube w (8 * s_ϱ - 1), ι_Λ y ≠ ι_Λ x) ∧
          ((supNorm w ≤ l + s_ϱ ∧ l ≤ supNorm w + s_ϱ) ∨
            ∃ z ∈ grid_pts.filter (fun z => supDist w z ≤ 24 * s_ϱ), (C ∩ B_cube z).Nonempty) := by
        intro w hw hPne
        obtain ⟨vp, hvp⟩ := hPne
        obtain ⟨u₀, hu₀_filt, _⟩ := (mem_embeddedFinset ι_Λ _ vp).mp hvp
        obtain ⟨hu₀S, hsnap_u₀⟩ := Finset.mem_filter.mp hu₀_filt
        obtain ⟨hu₀A, y₀, hadj₀, hy₀NotA⟩ := Finset.mem_filter.mp hu₀S
        have hu₀w : supDist u₀ w ≤ s_ϱ := hsnap_u₀ ▸ supDist_gridSnap_le hs u₀
        have hu₀_farC : ∀ c ∈ C_sites, 20 * s_ϱ < supDist u₀ c := (Finset.mem_filter.mp hu₀A).2
        have h1 : P_w w ⊆ B_cube w := fun v hv => by
          obtain ⟨u, hu, hιu⟩ := (mem_embeddedFinset ι_Λ _ v).mp hv
          obtain ⟨_, hsnap⟩ := Finset.mem_filter.mp hu
          exact (mem_embeddedFinset ι_Λ (closedCube w s_ϱ) v).mpr
            ⟨u, bandCell_subset_closedCube w s_ϱ (hsnap ▸ mem_bandCell_gridSnap hs u), hιu⟩
        have hsub10 : closedCube w (10 * s_ϱ) ⊆ closedCube 0 (M_box - 1) := by
          intro x hx
          have h1' := (mem_closedCube_iff_supDist 0 w (3 * L_cut)).mp (sepGrid_subset s_ϱ L_cut hw)
          have h2' := (mem_closedCube_iff_supDist w x (10 * s_ϱ)).mp hx
          have := supDist_triangle_b6 x w 0
          exact (mem_closedCube_iff_supDist 0 x (M_box - 1)).mpr (by omega)
        have hHom10 := hHom_cube w (10 * s_ϱ) (by omega) hsub10
        have hnotC : ∀ q ∈ closedCube w (10 * s_ϱ), ∀ vq : Option Λ, ι_Λ q = some vq → vq ∉ C := by
          intro q hq vq hιq hvqC
          have hqΛ : q ∈ Λ := hsub_Λ (by omega : M_box - 1 ≤ M_box) (hsub10 hq)
          have hvq_eq : vq = some ⟨q, hqΛ⟩ := by dsimp [ι_Λ] at hιq; rw [dite_eq_left hqΛ] at hιq; exact (Option.some.inj hιq).symm
          have hqC : q ∈ C_sites := Finset.mem_filter.mpr ⟨hqΛ, hqΛ, hvq_eq ▸ hvqC⟩
          have hfar := hu₀_farC q hqC
          have hqw := (mem_closedCube_iff_supDist w q (10 * s_ϱ)).mp hq
          have htri := supDist_triangle_b6 u₀ w q
          rw [supDist_symm_b6 w q] at htri; omega
        have hJeq10 : ∀ x ∈ closedCube w (10 * s_ϱ), ∀ y ∈ closedCube w (10 * s_ϱ),
            ∀ vx vy : Option Λ, ι_Λ x = some vx → ι_Λ y = some vy → J.J vx vy = F.J vx vy := by
          intro x hx y hy vx vy hιx hιy
          dsimp [J, FiniteGraph.deleteVertices]
          rw [ite_eq_right (fun h => h.elim (hnotC x hx vx hιx) (hnotC y hy vy hιy))]
        have h2 : bandLoss F J ι_Λ w s_ϱ ν₀ ≤ C_loss :=
          bandLoss_le_const_of_eq_on_cube F J ι_Λ β ν₀ w s_ϱ hs hν₀ hAs_pos hJF hHom10 hJeq10
            hCloc_pos.le (fun x _ => (hloc.1 x s_ϱ hs hloc_size).2)
        -- A neighbor outside the good region witnesses one of the two cases.
        have h4 : (supNorm w ≤ l + s_ϱ ∧ l ≤ supNorm w + s_ϱ) ∨
            ∃ z ∈ grid_pts.filter (fun z => supDist w z ≤ 24 * s_ϱ), (C ∩ B_cube z).Nonempty := by
          have hy₀1 := supDist_adj_eq_one_b6 hadj₀
          by_cases hyl : y₀ ∈ closedCube 0 l
          · -- Then `∃ c ∈ C_sites, supDist y₀ c ≤ 20 * s_ϱ`.
            have hex_c : ∃ c ∈ C_sites, supDist y₀ c ≤ 20 * s_ϱ := by
              by_contra hnot; push Not at hnot
              exact hy₀NotA (Finset.mem_filter.mpr ⟨hyl, hnot⟩)
            obtain ⟨c, hc, hyc⟩ := hex_c
            obtain ⟨hcΛ, hcmemC⟩ := (Finset.mem_filter.mp hc).2
            let z := gridSnap s_ϱ c
            have huc : supDist u₀ c ≤ 20 * s_ϱ + 1 := by
              have := supDist_triangle_b6 u₀ y₀ c; omega
            have hu₀l : supNorm u₀ ≤ l := by
              rw [← supDist_zero_right]; exact (mem_closedCube_iff_supDist 0 u₀ l).mp (Finset.mem_filter.mp hu₀A).1
            have hc_norm : supNorm c ≤ 3 * L_cut - s_ϱ := by
              have htri := supDist_triangle_b6 c u₀ 0
              rw [supDist_zero_right, supDist_zero_right, supDist_symm_b6 c u₀] at htri; omega
            have hz_grid : z ∈ grid_pts :=
              gridSnap_mem_sepGrid hs ((mem_closedCube_iff_supDist 0 c (3 * L_cut - s_ϱ)).mpr (by rwa [supDist_zero_right])) (by omega)
            have hwz : supDist w z ≤ 24 * s_ϱ := by
              have hcz : supDist c z ≤ s_ϱ := supDist_gridSnap_le hs c
              have h1' := supDist_triangle_b6 w u₀ c
              have h2' := supDist_triangle_b6 w c z
              rw [supDist_symm_b6 w u₀] at h1'
              omega
            right
            refine ⟨z, Finset.mem_filter.mpr ⟨hz_grid, hwz⟩, ⟨some ⟨c, hcΛ⟩, Finset.mem_inter.mpr ⟨hcmemC,
              (mem_embeddedFinset ι_Λ (closedCube z s_ϱ) _).mpr
                ⟨c, bandCell_subset_closedCube z s_ϱ (mem_bandCell_gridSnap hs c), by simp [ι_Λ, hcΛ]⟩⟩⟩⟩
          · -- `y₀ ∉ closedCube 0 l`, while `u₀ ∈ closedCube 0 l` and `supDist u₀ y₀ = 1`, so `supNorm u₀ = l`.
            have hu₀l : supNorm u₀ ≤ l := by
              rw [← supDist_zero_right]; exact (mem_closedCube_iff_supDist 0 u₀ l).mp (Finset.mem_filter.mp hu₀A).1
            have hyl_gt : l < supNorm y₀ := by
              by_contra hle; push Not at hle
              exact hyl ((mem_closedCube_iff_supDist 0 y₀ l).mpr (by rwa [supDist_zero_right]))
            have hu₀_eq : supNorm u₀ = l := by
              have htri := supDist_triangle_b6 y₀ u₀ 0
              rw [supDist_zero_right, supDist_zero_right, supDist_symm_b6 y₀ u₀] at htri; omega
            have htri1 := supDist_triangle_b6 w u₀ 0
            have htri2 := supDist_triangle_b6 u₀ w 0
            rw [supDist_zero_right, supDist_zero_right, supDist_symm_b6 w u₀] at htri1
            rw [supDist_zero_right, supDist_zero_right] at htri2
            left; omega
        -- In the hit case the cluster site lies within (1 + 24)s of the center.
        have hw_far0 : 35 * s_ϱ ≤ supNorm w := by
          rcases h4 with ⟨_, hge⟩ | ⟨z, hz, ⟨vc, hvc⟩⟩
          · omega
          · obtain ⟨hvcC, hvcB⟩ := Finset.mem_inter.mp hvc
            obtain ⟨c, hcB, hιc⟩ := (mem_embeddedFinset ι_Λ (closedCube z s_ϱ) vc).mp hvcB
            have hz3L := sepGrid_subset s_ϱ L_cut (Finset.mem_filter.mp hz).1
            have hcΛ : c ∈ Λ := by
              have h1' := (mem_closedCube_iff_supDist 0 z (3 * L_cut)).mp hz3L
              have h2' := (mem_closedCube_iff_supDist z c s_ϱ).mp hcB
              have := supDist_triangle_b6 c z 0
              exact hsub_Λ (by omega : 3 * L_cut + s_ϱ ≤ M_box) ((mem_closedCube_iff_supDist 0 c (3 * L_cut + s_ϱ)).mpr (by omega))
            have hvc_eq : vc = some ⟨c, hcΛ⟩ := by dsimp [ι_Λ] at hιc; rw [dite_eq_left hcΛ] at hιc; exact (Option.some.inj hιc).symm
            have hc60 := hC_sites_far0 c (Finset.mem_filter.mpr ⟨hcΛ, hcΛ, hvc_eq ▸ hvcC⟩)
            have hwz := (Finset.mem_filter.mp hz).2
            have hcz := (mem_closedCube_iff_supDist z c s_ϱ).mp hcB
            have htri1 := supDist_triangle_b6 c z w
            have htri2 := supDist_triangle_b6 c w 0
            rw [supDist_symm_b6 z w] at htri1
            rw [supDist_zero_right, supDist_zero_right] at htri2
            omega
        have h3 : ∀ x ∈ closedCube 0 s_ϱ, ∀ y ∈ closedCube w (8 * s_ϱ - 1), ι_Λ y ≠ ι_Λ x := by
          intro x hx y hy hιeq
          have hxΛ : x ∈ Λ := hsub_Λ (by omega : s_ϱ ≤ M_box) hx
          have hyΛ : y ∈ Λ := by
            have h1' := (mem_closedCube_iff_supDist 0 w (3 * L_cut)).mp (sepGrid_subset s_ϱ L_cut hw)
            have h2' := (mem_closedCube_iff_supDist w y (8 * s_ϱ - 1)).mp hy
            have := supDist_triangle_b6 y w 0
            exact hsub_Λ (by omega : 3 * L_cut + 20 * s_ϱ ≤ M_box)
              ((mem_closedCube_iff_supDist 0 y (3 * L_cut + 20 * s_ϱ)).mpr (by omega))
          have hxy : y = x := by
            simp only [ι_Λ, hxΛ, hyΛ, ↓reduceDIte, Option.some.injEq] at hιeq
            exact congrArg Subtype.val hιeq
          subst x
          have hxs : supNorm y ≤ s_ϱ := by rw [← supDist_zero_right]; exact (mem_closedCube_iff_supDist 0 y s_ϱ).mp hx
          have hyw : supDist y w ≤ 8 * s_ϱ - 1 := (mem_closedCube_iff_supDist w y (8 * s_ϱ - 1)).mp hy
          have htri := supDist_triangle_b6 w y 0
          rw [supDist_zero_right, supDist_zero_right, supDist_symm_b6 w y] at htri
          omega
        exact ⟨h1, hnotC, h2, h3, h4⟩
      -- Apply `fg_cut_pair_le_sum_pin` for every `x ∈ closedCube 0 s_ϱ`, then average with `ω_0`.
      have hx_bound : ∀ x ∈ closedCube 0 s_ϱ, ∀ hxΛ : x ∈ Λ,
          F.pair (some ⟨x, hxΛ⟩) none ≤
            C_pin_prod * (m_ub / criticalA s_ϱ) *
              ∑ w ∈ grid_pts,
                ((if supNorm w ≤ l + s_ϱ ∧ l ≤ supNorm w + s_ϱ then (1 : ℝ) else 0) +
                 ∑ z ∈ grid_pts.filter (fun z => supDist w z ≤ 24 * s_ϱ),
                   if (C ∩ B_cube z).Nonempty then (1 : ℝ) else 0) *
                (∑ v : Option Λ, V_band w v * F.pairDeleted C (some ⟨x, hxΛ⟩) v) := by
        intro x hx0 hxΛ
        have hxU : some ⟨x, hxΛ⟩ ∈ U_V := (mem_embeddedFinset ι_Λ U_sites _).mpr
          ⟨x, hQ0_sub_U x hx0, by simp [ι_Λ, hxΛ]⟩
        have hcut_x := fg_cut_pair_le_sum_pin F J U_V grid_pts P_w (some ⟨x, hxΛ⟩) none
          hJF hJ_eq_U hdisj_UP hxU hnoneU hnoneS hcut_U
        refine hcut_x.trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun w hw => ?_
        by_cases hPne : (P_w w).Nonempty
        · obtain ⟨hPB, hnotC, hbl, hfar_x, hcase⟩ := hPw_props w hw hPne
          have hw3L : w ∈ closedCube 0 (3 * L_cut) := sepGrid_subset s_ϱ L_cut hw
          have hsub20 : closedCube w (20 * s_ϱ) ⊆ closedCube 0 (M_box - 1) := by
            intro q hq
            have h1' := (mem_closedCube_iff_supDist 0 w (3 * L_cut)).mp hw3L
            have h2' := (mem_closedCube_iff_supDist w q (20 * s_ϱ)).mp hq
            have := supDist_triangle_b6 q w 0
            exact (mem_closedCube_iff_supDist 0 q (M_box - 1)).mpr (by omega)
          have hHom_w := hHom_cube w (20 * s_ϱ) (by omega) hsub20
          have hpin_g := hF_pin_ub w (P_w w) hw3L hPne hPB
          have hpin_x := (hpin F J ι_Λ w s_ϱ hs hpin_size hHom_w hJF).2 (P_w w) (some ⟨x, hxΛ⟩) hPne
            (fun p hp => (mem_embeddedFinset ι_Λ (closedCube w s_ϱ) p).mp (hPB hp))
            (fun y hy hιy => hfar_x x hx0 y hy (by simpa [ι_Λ, hxΛ] using hιy))
          have hbl_nn : 0 ≤ bandLoss F J ι_Λ w s_ϱ ν₀ := zero_le_one.trans (bandLoss_ge_one F J hJF ι_Λ w s_ϱ ν₀ hAs_pos)
          have hK_pow : (bandLoss F J ι_Λ w s_ϱ ν₀) ^ P' ≤ C_loss ^ P' :=
            Real.rpow_le_rpow hbl_nn hbl (zero_le_one.trans hP')
          -- Both endpoints avoid C on the support of the band measure.
          have hpm_x_eq : J.pairMeasure (fun v => if v = some ⟨x, hxΛ⟩ then 1 else 0) (V_band w) =
              ∑ v : Option Λ, V_band w v * F.pairDeleted C (some ⟨x, hxΛ⟩) v := by
            unfold FiniteGraph.pairMeasure
            rw [Finset.sum_eq_single (some ⟨x, hxΛ⟩) (fun v _ hv => by simp [hv]) (fun h => absurd (Finset.mem_univ _) h)]
            simp only [↓reduceIte, one_mul]
            refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hv0 : V_band w v = 0
            · rw [hv0, zero_mul, zero_mul]
            · congr 1
              have hx_not_C := hU_disj _ hxU
              have hv_not_C : v ∉ C := by
                obtain ⟨y, hy, hιy⟩ := separator_support ι_Λ (bandSet w s_ϱ) hv0
                have hy10 := AppA1Local261GProof.closedCube_mono w
                  (by omega : 6 * s_ϱ ≤ 10 * s_ϱ) (Finset.mem_sdiff.mp hy).1
                exact hnotC y hy10 v hιy
              unfold FiniteGraph.pairDeleted
              rw [ite_eq_right (fun h => h.elim hx_not_C hv_not_C)]
          have hpm_x_nn : 0 ≤ ∑ v : Option Λ, V_band w v * F.pairDeleted C (some ⟨x, hxΛ⟩) v :=
            Finset.sum_nonneg fun v _ => mul_nonneg (embeddedUniform_nonneg ι_Λ _ v) (pairDeleted_bounds F C _ _).1
          have hcm_x_nn := fg_condMeanOnConst_nonneg J (P_w w) (some ⟨x, hxΛ⟩)
          have hpin_x' : J.condMeanOnConst (P_w w) true (fun σ => spin (σ (some ⟨x, hxΛ⟩))) ≤
              C_band * C_loss ^ P' * (∑ v : Option Λ, V_band w v * F.pairDeleted C (some ⟨x, hxΛ⟩) v) /
                √(criticalA s_ϱ) := by
            rw [hpm_x_eq] at hpin_x
            exact hpin_x.trans (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_pow (zero_le_one.trans hCb)) hpm_x_nn)
              (Real.sqrt_nonneg _))
          have hind_ge1 : (1 : ℝ) ≤ (if supNorm w ≤ l + s_ϱ ∧ l ≤ supNorm w + s_ϱ then (1 : ℝ) else 0) +
              ∑ z ∈ grid_pts.filter (fun z => supDist w z ≤ 24 * s_ϱ),
                if (C ∩ B_cube z).Nonempty then (1 : ℝ) else 0 := by
            rcases hcase with hbd | ⟨z₀, hz₀, hhit₀⟩
            · rw [ite_eq_left hbd]
              have hnn : 0 ≤ ∑ z ∈ grid_pts.filter (fun z => supDist w z ≤ 24 * s_ϱ),
                  if (C ∩ B_cube z).Nonempty then (1 : ℝ) else 0 :=
                Finset.sum_nonneg fun z _ => by split_ifs <;> norm_num
              exact le_add_of_nonneg_right hnn
            · have h1 : (0 : ℝ) ≤ if supNorm w ≤ l + s_ϱ ∧ l ≤ supNorm w + s_ϱ then 1 else 0 := by
                split_ifs <;> norm_num
              have h2 : (1 : ℝ) ≤ ∑ z ∈ grid_pts.filter (fun z => supDist w z ≤ 24 * s_ϱ),
                  if (C ∩ B_cube z).Nonempty then (1 : ℝ) else 0 :=
                calc (1 : ℝ) = if (C ∩ B_cube z₀).Nonempty then (1 : ℝ) else 0 := (ite_eq_left hhit₀).symm
                  _ ≤ _ := Finset.single_le_sum
                    (f := fun z => if (C ∩ B_cube z).Nonempty then (1 : ℝ) else 0)
                    (fun z _ => by split_ifs <;> norm_num) hz₀
              exact h2.trans (le_add_of_nonneg_left h1)
          have hprod_le : F.condMeanOnConst (P_w w) true (fun σ => spin (σ none)) *
              J.condMeanOnConst (P_w w) true (fun σ => spin (σ (some ⟨x, hxΛ⟩))) ≤
              C_pin_prod * (m_ub / criticalA s_ϱ) *
                (∑ v : Option Λ, V_band w v * F.pairDeleted C (some ⟨x, hxΛ⟩) v) := by
            calc _ ≤ (C_band * (2 * m_ub) / √(criticalA s_ϱ)) *
                  (C_band * C_loss ^ P' * (∑ v : Option Λ, V_band w v * F.pairDeleted C (some ⟨x, hxΛ⟩) v) /
                    √(criticalA s_ϱ)) := mul_le_mul hpin_g hpin_x' hcm_x_nn (by positivity)
              _ = C_pin_prod * (m_ub / criticalA s_ϱ) *
                  (∑ v : Option Λ, V_band w v * F.pairDeleted C (some ⟨x, hxΛ⟩) v) := by
                  dsimp [C_pin_prod]
                  rw [div_mul_div_comm, Real.mul_self_sqrt hAs_pos.le]; ring
          calc _ ≤ C_pin_prod * (m_ub / criticalA s_ϱ) * (1 * (∑ v : Option Λ, V_band w v * F.pairDeleted C (some ⟨x, hxΛ⟩) v)) := by
                simpa using hprod_le
            _ ≤ C_pin_prod * (m_ub / criticalA s_ϱ) *
                (((if supNorm w ≤ l + s_ϱ ∧ l ≤ supNorm w + s_ϱ then (1 : ℝ) else 0) +
                  ∑ z ∈ grid_pts.filter (fun z => supDist w z ≤ 24 * s_ϱ),
                    if (C ∩ B_cube z).Nonempty then (1 : ℝ) else 0) *
                  (∑ v : Option Λ, V_band w v * F.pairDeleted C (some ⟨x, hxΛ⟩) v)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hind_ge1 hpm_x_nn) (by positivity)
        · -- `P_w w = ∅`: LHS = 0 ≤ RHS.
          have hemp : P_w w = ∅ := Finset.not_nonempty_iff_eq_empty.mp hPne
          rw [hemp]
          have h0 : F.condMeanOnConst ∅ true (fun σ => spin (σ none)) = 0 := by
            unfold FiniteGraph.condMeanOnConst
            simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ↓reduceIte]
            exact spinMean_zero_field F.J none
          rw [h0, zero_mul]
          refine mul_nonneg (by positivity) (mul_nonneg ?_
            (Finset.sum_nonneg fun v _ => mul_nonneg (embeddedUniform_nonneg ι_Λ _ v) (pairDeleted_bounds F C _ _).1))
          exact add_nonneg (by split_ifs <;> norm_num) (Finset.sum_nonneg fun z _ => by split_ifs <;> norm_num)
      -- Average `hx_bound` over `x ∈ closedCube 0 s_ϱ` with `uniformWeight (closedCube 0 s_ϱ) x`.
      have havg_x : F.pairMeasure ω_0 (fun v => if v = none then 1 else 0) ≤
          C_pin_prod * (m_ub / criticalA s_ϱ) *
            ∑ w ∈ grid_pts,
              ((if supNorm w ≤ l + s_ϱ ∧ l ≤ supNorm w + s_ϱ then (1 : ℝ) else 0) +
               ∑ z ∈ grid_pts.filter (fun z => supDist w z ≤ 24 * s_ϱ),
                 if (C ∩ B_cube z).Nonempty then (1 : ℝ) else 0) *
              (∑ u : Option Λ, ∑ v : Option Λ, ω_0 u * V_band w v * F.pairDeleted C u v) := by
        have hpm_u : F.pairMeasure ω_0 (fun v => if v = none then 1 else 0) =
            ∑ u : Option Λ, ω_0 u * F.pair u none := by
          unfold FiniteGraph.pairMeasure
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_eq_single none (fun v _ hv => by simp [hv]) (fun h => absurd (Finset.mem_univ _) h)]; simp
        rw [hpm_u]
        calc ∑ u : Option Λ, ω_0 u * F.pair u none
            ≤ ∑ u : Option Λ, ω_0 u * (C_pin_prod * (m_ub / criticalA s_ϱ) *
                ∑ w ∈ grid_pts,
                  ((if supNorm w ≤ l + s_ϱ ∧ l ≤ supNorm w + s_ϱ then (1 : ℝ) else 0) +
                   ∑ z ∈ grid_pts.filter (fun z => supDist w z ≤ 24 * s_ϱ),
                     if (C ∩ B_cube z).Nonempty then (1 : ℝ) else 0) *
                  (∑ v : Option Λ, V_band w v * F.pairDeleted C u v)) := by
              refine Finset.sum_le_sum fun u _ => ?_
              by_cases hu0 : ω_0 u = 0
              · rw [hu0, zero_mul, zero_mul]
              · refine mul_le_mul_of_nonneg_left ?_ (embeddedUniform_nonneg ι_Λ _ u)
                obtain ⟨x, hx0, hιx⟩ := separator_support ι_Λ (closedCube 0 s_ϱ) hu0
                have hxΛ : x ∈ Λ := hsub_Λ (by omega : s_ϱ ≤ M_box) hx0
                have hu_eq : u = some ⟨x, hxΛ⟩ := by dsimp [ι_Λ] at hιx; rw [dite_eq_left hxΛ] at hιx; exact (Option.some.inj hιx).symm
                rw [hu_eq]; exact hx_bound x hx0 hxΛ
          _ = C_pin_prod * (m_ub / criticalA s_ϱ) *
                ∑ w ∈ grid_pts,
                  ((if supNorm w ≤ l + s_ϱ ∧ l ≤ supNorm w + s_ϱ then (1 : ℝ) else 0) +
                   ∑ z ∈ grid_pts.filter (fun z => supDist w z ≤ 24 * s_ϱ),
                     if (C ∩ B_cube z).Nonempty then (1 : ℝ) else 0) *
                  (∑ u : Option Λ, ∑ v : Option Λ, ω_0 u * V_band w v * F.pairDeleted C u v) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun w _ => ?_
              refine Finset.sum_congr rfl fun u _ => ?_
              refine Finset.sum_congr rfl fun v _ => by ring
      exact havg_x
    let hits := fun w => ∑ z ∈ grid_pts.filter (fun z => supDist w z ≤ 24 * s_ϱ),
      if (C ∩ B_cube z).Nonempty then (1 : ℝ) else 0
    refine (separator_shell_average hs hL grid_pts (mass C) hits (hmass C)
      (F.pairMeasure ω_0 (fun v => if v = none then 1 else 0)) C_pin_prod (m_ub / criticalA s_ϱ)
      hCpin_pos.le (by positivity) hshell_bound).trans_eq ?_
    simp only [hits, Finset.sum_mul, ite_mul, one_mul, zero_mul, boundary, exposure, near, hitMass]
  -- Average over the cluster law, using the covariance and exposure identities.
  have hω_g_nn : 0 ≤ F.pairMeasure ω_0 (fun v => if v = none then 1 else 0) :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      mul_nonneg (mul_nonneg (embeddedUniform_nonneg ι_Λ _ u) (by dsimp only; split_ifs <;> norm_num))
        (by rw [← rc.compWeight_sum_eq_pair u v]; exact Finset.sum_nonneg fun D _ => rc.compWeight_nonneg u v D)
  have hbd : ∀ C, 0 ≤ boundary C := fun C => Finset.sum_nonneg fun w _ => hmass C w
  have hexp : ∀ C, 0 ≤ exposure C := fun C => Finset.sum_nonneg fun w _ =>
    Finset.sum_nonneg fun z _ => by
      unfold hitMass
      split_ifs
      · exact hmass C w
      · exact le_rfl
  have hsum := separator_expectation P_C (fun C => (C ∩ Q60_V).Nonempty)
    boundary exposure (F.pairMeasure ω_0 (fun v => if v = none then 1 else 0))
    ((4 * C_pin_prod) * (m_ub / criticalA s_ϱ) * ((s_ϱ : ℝ) / (L_cut : ℝ)))
    (C_pin_prod * (m_ub / criticalA s_ϱ)) hPC_nn hPC_sum (by positivity) (by positivity)
    hbd hexp hdet_cut
  refine hsum.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · exact mul_le_mul_of_nonneg_right
      (hHit60_le.trans (mul_le_mul_of_nonneg_right hChit_le (by positivity))) hω_g_nn
  · have heq : (∑ C, P_C C * boundary C) =
        ∑ w ∈ grid_pts, ∑ x ∈ closedCube 0 s_ϱ, ∑ y ∈ bandSet w s_ϱ,
          uniformWeight (closedCube 0 s_ϱ) x * uniformWeight (bandSet w s_ϱ) y * plusBoxCov β Λ x y := by
      unfold boundary
      rw [separator_swap P_C grid_pts mass]
      refine Finset.sum_congr rfl fun w hw => ?_
      unfold mass
      rw [separator_pair_average P_C ω_0 (V_band w) F.pairDeleted]
      simp_rw [hPC_cov]
      have hsub0 : closedCube 0 s_ϱ ⊆ Λ := hsub_Λ (by omega : s_ϱ ≤ M_box)
      have hsubw : bandSet w s_ϱ ⊆ Λ := fun y hy => by
        have h1' := (mem_closedCube_iff_supDist 0 w (3 * L_cut)).mp (sepGrid_subset s_ϱ L_cut hw)
        have h2' := (mem_closedCube_iff_supDist w y (6 * s_ϱ)).mp (Finset.mem_sdiff.mp hy).1
        have := supDist_triangle_b6 y w 0
        exact hsub_Λ (by omega : 3 * L_cut + 20 * s_ϱ ≤ M_box)
          ((mem_closedCube_iff_supDist 0 y (3 * L_cut + 20 * s_ϱ)).mpr (by omega))
      exact separator_covariance β hβ Λ _ _ hsub0 hsubw
    rw [← heq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC4pin_le (by positivity)) (by positivity))
      (Finset.sum_nonneg fun C _ => mul_nonneg (hPC_nn C) (hbd C))
  · have heq : (∑ C, P_C C * exposure C) =
        ∑ w ∈ grid_pts, ∑ z ∈ near w, ∑ D : Finset (Option Λ),
          compWeightMeasure rc ω_0 (V_band w) D * Pr_conn D z := by
      unfold exposure
      rw [separator_swap P_C grid_pts (fun C w => ∑ z ∈ near w, hitMass C w z)]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [separator_swap P_C (near w) (fun C => hitMass C w)]
      refine Finset.sum_congr rfl fun z _ => ?_
      exact separator_exposure F rc ω_0 (V_band w) P_C (fun D => Pr_conn D z) (B_cube z)
        (fun u v => hPC_fub u v (B_cube z) (hnone_not_B z))
    change _ ≤ C_cl * (m_ub / criticalA s_ϱ) * (∑ w ∈ grid_pts, ∑ z ∈ near w,
      ∑ D : Finset (Option Λ), compWeightMeasure rc ω_0 (V_band w) D * Pr_conn D z)
    rw [← heq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCpin_le (by positivity))
      (Finset.sum_nonneg fun C _ => mul_nonneg (hPC_nn C) (hexp C))

end IsingOrderedGap.AppAB6
