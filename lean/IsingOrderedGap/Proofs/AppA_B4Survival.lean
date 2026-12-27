-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4PatchOdds
public import IsingOrderedGap.Proofs.AppA_B4BiasCover
import all IsingOrderedGap.Proofs.AppA2_OrderPropA14

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppBB10

/-! The separated-tube estimate is uniform over all previous deletions.
The patch width is chosen after the lengths and separation have been fixed. -/

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The centers cover a neighborhood. Only the covered vertices are
required to lie in the working cube. -/
def Covers (ι : Site → Option V) (z : Site) (R b : ℕ) (I : Finset Site)
    (X : Finset V) : Prop :=
  ∀ v ∈ X, ∃ x ∈ I, ∃ q ∈ closedCube z (8 * R), q ∈ closedCube x b ∧ ι q = some v

omit [Fintype V] in
private lemma Covers.patches {ι : Site → Option V} {z : Site} {R b : ℕ} {I : Finset Site}
    {X : Finset V} (h : Covers ι z R b I X) :
    ∃ A : Site → Finset V, X ⊆ I.biUnion A ∧ ∀ x, EmbeddedPatch ι z x R b (A x) := by
  let P (x : Site) (v : V) := ∃ q ∈ closedCube z (8 * R), q ∈ closedCube x b ∧ ι q = some v
  refine ⟨fun x => X.filter (P x), ?_, fun x _ hv => (Finset.mem_filter.mp hv).2⟩
  intro v hv
  obtain ⟨x,hx,hv'⟩ := h v hv
  exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨hv,hv'⟩⟩

private lemma patches_disjoint {F : FiniteGraph V} {ι : Site → Option V} {z x y : Site}
    {R b : ℕ} {X Y : Finset V} {β : ℝ} (hf : IsHomogeneousInCube F ι β z (20 * R))
    (hx : EmbeddedPatch ι z x R b X) (hy : EmbeddedPatch ι z y R b Y)
    (hd : 2 * b < supDist x y) : Disjoint X Y := by
  refine Finset.disjoint_left.mpr fun v hv hv' => ?_
  obtain ⟨q,hq,hqx,hqv⟩ := hx v hv
  obtain ⟨r,hr,hry,hrv⟩ := hy v hv'
  have hsub := AppA1Local261GProof.closedCube_mono z (by omega : 8 * R ≤ 20 * R)
  have he := hf.emb_inj q (hsub hq) r (hsub hr) (hqv.trans hrv.symm)
  subst r
  have h₁ := (AppA2OrderPropA14.mem_closedCube_iff_supDist x q b).mp hqx
  have h₂ := (AppA2OrderPropA14.mem_closedCube_iff_supDist y q b).mp hry
  rw [AppA2OrderPropA14.supDist_symm] at h₁
  have h₃ := AppA2OrderPropA14.supDist_triangle x q y
  omega

lemma PatchOddsBound.pin_le {β H M C : ℝ} (h : PatchOddsBound β H M C)
    {F : FiniteGraph V} {ι : Site → Option V} {z x y : Site} {R b : ℕ} {X Y : Finset V}
    (D : Finset V) (hf : IsHomogeneousInCube F ι β z (20 * R))
    (hR : 1 ≤ R) (hscale : ((20 * R : ℕ) : ℝ) ≤ H) (hb : 1 ≤ b)
    (hd : (R : ℝ) ≤ M * supDist x y)
    (hx : EmbeddedPatch ι z x R b X) (hy : EmbeddedPatch ι z y R b Y) :
    |pinBias (F.deleteVertices D) X Y| ≤ C * criticalA R / criticalA b := by
  let J := F.deleteVertices D
  have hp := add_nonneg (patchZ_nonneg J X Y true true) (patchZ_nonneg J X Y true false)
  change |(patchZ J X Y true true - patchZ J X Y true false) /
    (patchZ J X Y true true + patchZ J X Y true false)| ≤ _
  rw [abs_div, abs_of_nonneg hp]
  exact h.deleteVertices D hf hR hscale hb hd hx hy

private lemma patch_power {Δ E C : ℝ} (h : CriticalTheoryInputs Δ E) (hC : 0 < C) :
    ∃ p D : ℝ, 1 < p ∧ 0 < D ∧ ∀ b R : ℕ, 1 ≤ b → b ≤ R →
      C * criticalA R / criticalA b ≤ D * ((R : ℝ) / b) ^ (-p) := by
  let p := (1 + 2 * Δ) / 2
  have hp : 1 < p := by unfold p; linarith [h.delta_gt]
  obtain ⟨a,_,ha,_,_,hpow⟩ := h.critical_pair_bounds p ((2 * Δ + 3 / 2) / 2)
    hp (by unfold p; linarith [h.delta_gt]) (by linarith [h.delta_lt]) (by linarith [h.delta_lt])
  refine ⟨p,C / a,hp,by positivity,?_⟩
  intro b R hb hr
  have ht : 0 < (R : ℝ) / b := by have : 1 ≤ R := hb.trans hr; positivity
  rw [Real.rpow_neg ht.le, ← div_eq_mul_inv, div_div]
  have hA := h.criticalA_pos b
  have hB := h.criticalA_pos R
  have h₁ := (le_div_iff₀ hB).mp (hpow b R hb hr).1
  rw [div_le_div_iff₀ hA (by positivity)]
  exact (by ring : C * criticalA R * (a * ((R : ℝ) / b) ^ p) =
    C * (a * ((R : ℝ) / b) ^ p * criticalA R)).trans_le (mul_le_mul_of_nonneg_left h₁ hC.le)

/-- A bounded total length at scale R and a positive relative separation
suffice. There is no bound on the number of inactive vertices. -/
theorem survival_of_covers {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    {M K : ℝ} (hM : 1 ≤ M) (hK : 0 < K) :
    ∃ cstar t₀ : ℝ, 0 < cstar ∧ 1 ≤ t₀ ∧
      ∀ᶠ β in 𝓝[>] criticalCoupling,
        ∀ {W : Type} [Fintype W] [DecidableEq W] [LinearOrder W]
          (F : FiniteGraph W) (ι : Site → Option W) (z : Site) (R b : ℕ)
          (X Y : Finset W) (I J : Finset Site),
          IsHomogeneousInCube F ι β z (20 * R) →
          ((20 * R : ℕ) : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ) →
          1 ≤ b → t₀ ≤ (R : ℝ) / b →
          Covers ι z R b I X → Covers ι z R b J Y →
          (I.card : ℝ) ≤ K * ((R : ℝ) / b) → (J.card : ℝ) ≤ K * ((R : ℝ) / b) →
          (∀ x ∈ I, ∀ y ∈ J, (R : ℝ) ≤ M * supDist x y) →
          ∀ S : Finset W, 1 / 2 ≤ intact (activeW F) S (X ∩ S) Y := by
  obtain ⟨c,C,hc,hC,hev⟩ := patchZ_ratio_bound h.critical h.upstream.local_est M hM
  obtain ⟨p,D,hp,hD,hpow⟩ := patch_power h.critical hC
  obtain ⟨t,ht,hsize⟩ := exists_width hp hK hD
  refine ⟨c,max t (3 * M),hc,ht.trans (le_max_left _ _),?_⟩
  filter_upwards [hev] with β hβ
  intro W _ _ _ F ι z R b X Y I J hf hscale hb htR hx hy hi hj hd
  have hbp : 0 < (b : ℝ) := by positivity
  have ht₁ := (le_max_left _ _).trans htR
  have hbr : b ≤ R := Nat.cast_le.mp ((one_le_div hbp).mp (ht.trans ht₁))
  obtain ⟨A,hx',ha⟩ := hx.patches
  obtain ⟨B,hy',hb'⟩ := hy.patches
  refine intact_of_bias F X Y I J A B hx' hy' _ ?_ (hsize _ ht₁ _ _ hi hj) ?_
  · intro x hi' y hj'
    apply patches_disjoint hf (ha x) (hb' y)
    have hw := (le_div_iff₀ hbp).mp ((le_max_right _ _).trans htR)
    have hmp := zero_lt_one.trans_le hM
    have hle := hd x hi' y hj'
    have : (2 : ℝ) * b < supDist x y := by
      apply lt_of_mul_lt_mul_left _ hmp.le
      nlinarith only [hw,hle,mul_pos hmp hbp]
    exact_mod_cast this
  · intro S x hi' y hj'
    exact (hβ.pin_le _ hf (hb.trans hbr) hscale hb (hd x hi' y hj') (ha x) (hb' y)).trans
      (hpow b R hb hbr)

end IsingOrderedGap.AppAB4
