-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_B4Routes
public import IsingOrderedGap.Proofs.AppA_B4Sample

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppAB4

/-! The sampled centers serve both as comparison paths and as covers of the
reserved vertices. Separation is tested at the centers, before thickening. -/

variable {V : Type} {ι : Site → Option V} {A B : Site → Prop}
    {z u v w t : Site} {R s M n : ℕ} {x y a' b' u' v' w' t' : V}

private lemma corridor_cube {c q : Site} (hc : c ∈ closedCube z (6 * R))
    (hsR : 2 * s ≤ R) (hq : q ∈ closedCube c (2 * s)) :
    q ∈ closedCube z (8 * R) := by
  simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hc hq ⊢
  intro i
  have hci := hc i
  have hqi := hq i
  omega

/-- Sample one side and reserve exactly the images of the doubled cubes.
The second comparison path stays at the last sampled center. -/
theorem Reach.spans_cover (h : Reach A n u w)
    (hA : ∀ c, A c → c ∈ closedCube z (6 * R))
    (hs : 1 ≤ s) (hsR : 2 * s ≤ R) (hM : R ≤ M * s)
    (hu : ι u = some u') (hw : ι w = some w')
    (hout : ∀ c, A c → ∀ q ∈ closedCube c (2 * s), ι q ≠ some x ∧ ι q ≠ some a') :
    ∃ (X : Finset V) (I : Finset Site),
      Plan.Spans ι z R s (n * (16 * M + 1)) X x u' a' w' ∧
      Covers ι z R (2 * s) I X ∧ I.card ≤ n * (16 * M + 1) + 1 ∧ ∀ c ∈ I, A c := by
  have hA8 (c : Site) (hc : A c) : c ∈ closedCube z (8 * R) :=
    AppA1Local261GProof.closedCube_mono z (by omega : 6 * R ≤ 8 * R) (hA c hc)
  obtain ⟨p, k, hk, hp, hpk, hm, hstep⟩ := h.sample hA8 hs hM
  let I := (Finset.range (k + 1)).image p
  have hI (c : Site) (hc : c ∈ I) : A c := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
    exact hm j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  let X := AppAFull.embeddedFinset ι (I.biUnion fun c => closedCube c (2 * s))
  have hsurv (j : ℕ) (hj : j ≤ k) (q : Site) (hq : q ∈ closedCube (p j) (2 * s))
      (b : V) (hb : ι q = some b) : b ∈ X := by
    have hjI : p j ∈ I := Finset.mem_image_of_mem p (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    exact (AppAFull.mem_embeddedFinset ι _ b).mpr
      ⟨q, Finset.mem_biUnion.mpr ⟨p j, hjI, hq⟩, hb⟩
  refine ⟨X, I, ?_, ?_, ?_, hI⟩
  · refine ⟨p, fun _ => p k, k, hk, 0, Nat.zero_le _, ?_, ?_, rfl⟩
    · exact ⟨by rw [hp, hu], fun j hj => hA8 _ (hm j hj), hstep,
        fun j hj q hq => (hout _ (hm j hj) q hq).1, hsurv⟩
    · exact ⟨by rw [hpk, hw], fun _ _ => hA8 _ (hm k le_rfl), by simp,
        fun _ _ q hq => (hout _ (hm k le_rfl) q hq).2, fun _ _ => hsurv k le_rfl⟩
  · intro b hb
    obtain ⟨q, hq, he⟩ := (AppAFull.mem_embeddedFinset ι _ b).mp hb
    obtain ⟨c, hc, hqc⟩ := Finset.mem_biUnion.mp hq
    exact ⟨c, hc, q, corridor_cube (hA c (hI c hc)) hsR hqc, hqc, he⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_range]
    exact Nat.succ_le_succ hk

private lemma corridor_card {l : ℕ} (hs : 1 ≤ s) (hsR : 2 * s ≤ R)
    (hMs : M * s ≤ 2 * R) (hl : l ≤ 13 * (16 * M + 1) + 1) :
    (l : ℝ) ≤ 1000 * ((R : ℝ) / ↑(2 * s : ℕ)) := by
  have hnat : l * (2 * s) ≤ 1000 * R := calc
    _ ≤ (13 * (16 * M + 1) + 1) * (2 * s) := Nat.mul_le_mul_right _ hl
    _ = 416 * (M * s) + 14 * (2 * s) := by ring
    _ ≤ 1000 * R := by omega
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact_mod_cast hnat

private lemma corridor_mem {I : Finset Site} {X : Finset V}
    (h : Covers ι z R (2 * s) I X) (hI : ∀ c ∈ I, A c) :
    ∀ b ∈ X, ∃ c, A c ∧ ∃ q ∈ closedCube c (2 * s), ι q = some b := by
  intro b hb
  obtain ⟨c, hc, q, _, hq, he⟩ := h b hb
  exact ⟨c, hI c hc, q, hq, he⟩

/-- Two separated site routes give the geometric fields of `Plan.Routes`.
With witnesses `X, Y, I, J, hX, hY, paths, cover`, use `⟨s, paths⟩` and
`⟨2 * s, I, J, cover⟩`. The containments `hX` and `hY` allow the four arm
avoidance proofs to work with the original regions. -/
theorem Plan.paths_cover_of_reach {t₀ d₀ : ℝ}
    (hs : 1 ≤ s) (hsR : 2 * s ≤ R) (hM : R ≤ M * s) (hMs : M * s ≤ 2 * R)
    (ht₀ : t₀ ≤ (R : ℝ) / (2 * s))
    (hA : ∀ c, A c → c ∈ closedCube z (6 * R))
    (hB : ∀ c, B c → c ∈ closedCube z (6 * R))
    (huw : Reach A 13 u w) (hvt : Reach B 13 v t)
    (hu : ι u = some u') (hv : ι v = some v') (hw : ι w = some w') (ht : ι t = some t')
    (hsep : ∀ a, A a → ∀ b, B b → (R : ℝ) ≤ d₀ * supDist a b)
    (houtA : ∀ c, A c → ∀ q ∈ closedCube c (2 * s), ι q ≠ some x ∧ ι q ≠ some a')
    (houtB : ∀ c, B c → ∀ q ∈ closedCube c (2 * s), ι q ≠ some y ∧ ι q ≠ some b') :
    ∃ (X Y : Finset V) (I J : Finset Site),
      (∀ b ∈ X, ∃ c, A c ∧ ∃ q ∈ closedCube c (2 * s), ι q = some b) ∧
      (∀ b ∈ Y, ∃ c, B c ∧ ∃ q ∈ closedCube c (2 * s), ι q = some b) ∧
      (1 ≤ s ∧ s ≤ R ∧ (R : ℝ) ≤ (M : ℝ) * s ∧
        Plan.Spans ι z R s (13 * (16 * M + 1)) X x u' a' w' ∧
        Plan.Spans ι z R s (13 * (16 * M + 1)) Y y v' b' t') ∧
      (1 ≤ 2 * s ∧ t₀ ≤ (R : ℝ) / ↑(2 * s : ℕ) ∧
        Covers ι z R (2 * s) I X ∧ Covers ι z R (2 * s) J Y ∧
        (I.card : ℝ) ≤ 1000 * ((R : ℝ) / ↑(2 * s : ℕ)) ∧
        (J.card : ℝ) ≤ 1000 * ((R : ℝ) / ↑(2 * s : ℕ)) ∧
        ∀ i ∈ I, ∀ j ∈ J, (R : ℝ) ≤ d₀ * supDist i j) := by
  obtain ⟨X, I, hx, hcovX, hi, hI⟩ := huw.spans_cover hA hs hsR hM hu hw houtA
  obtain ⟨Y, J, hy, hcovY, hj, hJ⟩ := hvt.spans_cover hB hs hsR hM hv ht houtB
  refine ⟨X, Y, I, J, corridor_mem hcovX hI, corridor_mem hcovY hJ,
    ⟨hs, by omega, by exact_mod_cast hM, hx, hy⟩,
    by omega, ?_, hcovX, hcovY, corridor_card hs hsR hMs hi, corridor_card hs hsR hMs hj,
    fun i hᵢ j hⱼ => hsep i (hI i hᵢ) j (hJ j hⱼ)⟩
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using ht₀

end IsingOrderedGap.AppAB4
