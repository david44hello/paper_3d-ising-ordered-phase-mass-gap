-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_B4Rails
public import IsingOrderedGap.Proofs.AppA_B4Path

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppAB4

/-! Sampling rectilinear routes for the comparison cubes of Therm Lemma 8.5.
The route fixes a union of boxes before the sampling scale is chosen.
The centers along the sampled path also cover that entire union. -/

variable {A B : Site → Prop} {u v w z : Site} {i : Fin 3} {n m R s M : ℕ}

private def Sampled (A : Site → Prop) (s n : ℕ) (u v : Site) : Prop :=
  ∃ p : ℕ → Site, ∃ k ≤ n, p 0 = u ∧ p k = v ∧
    (∀ j ≤ k, A (p j)) ∧ (∀ j < k, supDist (p (j + 1)) (p j) ≤ s) ∧
    ∀ x, A x → ∃ j ≤ k, x ∈ closedCube (p j) s

/-- Concatenate at the common endpoint, counting that center only once. -/
private lemma Sampled.append (hp : Sampled A s n u v) (hq : Sampled B s m v w) :
    Sampled (fun x => A x ∨ B x) s (n + m) u w := by
  obtain ⟨p, k, hk, hp₀, hpk, hpA, hps, hpc⟩ := hp
  obtain ⟨q, l, hl, hq₀, hql, hqB, hqs, hqc⟩ := hq
  let r (j : ℕ) := if j ≤ k then p j else q (j - k)
  have left (j : ℕ) (hj : j ≤ k) : r j = p j := ite_eq_left hj
  have right (j : ℕ) (hj : k ≤ j) : r j = q (j - k) := by
    rcases hj.eq_or_lt with h | h
    · subst j
      rw [left k le_rfl, Nat.sub_self, hpk, hq₀]
    · exact ite_eq_right (by omega)
  refine ⟨r, k + l, Nat.add_le_add hk hl, (left 0 (by omega)).trans hp₀, ?_, ?_, ?_, ?_⟩
  · rw [right _ (by omega), Nat.add_sub_cancel_left, hql]
  · intro j hj
    by_cases h : j ≤ k
    · rw [left j h]
      exact Or.inl (hpA j h)
    · rw [right j (by omega)]
      exact Or.inr (hqB _ (by omega))
  · intro j hj
    by_cases h : j < k
    · rw [left _ h, left j h.le]
      exact hps j h
    · rw [right (j + 1) (by omega), right j (by omega),
        show j + 1 - k = j - k + 1 by omega]
      exact hqs _ (by omega)
  · rintro x (hx | hx)
    · obtain ⟨j, hj, hxj⟩ := hpc x hx
      exact ⟨j, by omega, by rw [left j hj]; exact hxj⟩
    · obtain ⟨j, hj, hxj⟩ := hqc x hx
      refine ⟨k + j, by omega, ?_⟩
      rw [right _ (by omega), Nat.add_sub_cancel_left]
      exact hxj

private def segmentBox (u v x : Site) : Prop :=
  ∀ j, min (u j) (v j) ≤ x j ∧ x j ≤ max (u j) (v j)

private lemma AxisSegment.in_box (h : AxisSegment A i u v) :
    AxisSegment (segmentBox u v) i u v := by
  refine ⟨h.fixed, fun x hx ht j => ?_⟩
  by_cases hj : j = i
  · subst j
    exact ht
  · rw [hx j hj]
    exact ⟨min_le_left _ _, le_max_left _ _⟩

private lemma AxisSegment.box_subset (h : AxisSegment A i u v) (x : Site)
    (hx : segmentBox u v x) : A x := by
  refine h.inside x (fun j hj => ?_) (hx i)
  have hfix := h.fixed j hj
  have hjx := hx j
  omega

/-- Advance toward the target by at most `d`, in either orientation. -/
private def advance (a b : ℤ) (d : ℕ) : ℤ :=
  max (a - (d : ℤ)) (min (a + (d : ℤ)) b)

private lemma advance_step (a b : ℤ) (d s : ℕ) :
    (advance a b (d + s) - advance a b d).natAbs ≤ s := by
  unfold advance
  omega

private lemma advance_cover {a b t : ℤ} (ht : min a b ≤ t ∧ t ≤ max a b)
    (hs : 1 ≤ s) (hd : (t - a).natAbs < n * s) :
    ∃ j ≤ n, advance a b (j * s) - (s : ℤ) ≤ t ∧ t ≤ advance a b (j * s) + (s : ℤ) := by
  let d := (t - a).natAbs
  refine ⟨d / s, ((Nat.div_lt_iff_lt_mul hs).mpr hd).le, ?_⟩
  have hmod := Nat.mod_lt d hs
  have hdiv := Nat.mod_add_div d s
  rw [Nat.mul_comm s] at hdiv
  unfold advance
  omega

private lemma AxisSegment.sample_box (h : AxisSegment A i u v)
    (hA : ∀ x, A x → x ∈ closedCube z (8 * R)) (hs : 1 ≤ s) (hM : R ≤ M * s) :
    Sampled (segmentBox u v) s (16 * M + 1) u v := by
  have hu := hA u h.source
  have hv := hA v h.target
  simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hu hv
  let p (j : ℕ) : Site := fun a => advance (u a) (v a) (j * s)
  have hp (j : ℕ) : segmentBox u v (p j) := by
    intro a
    unfold p advance
    omega
  refine ⟨p, 16 * M + 1, le_rfl, ?_, ?_, fun j _ => hp j, ?_, ?_⟩
  · funext a
    simp only [p, zero_mul, advance]
    omega
  · funext a
    have hua := hu a
    have hva := hv a
    unfold p advance
    rw [Nat.succ_mul, Nat.mul_assoc]
    omega
  · intro j _
    unfold supDist supNorm
    refine Finset.sup_le fun a _ => ?_
    simp only [Pi.sub_apply, p, Nat.succ_mul]
    exact advance_step _ _ _ _
  · intro x hx
    have hd : (x i - u i).natAbs < (16 * M + 1) * s := by
      have hui := hu i
      have hvi := hv i
      have hxi := hx i
      rw [Nat.succ_mul, Nat.mul_assoc]
      omega
    obtain ⟨j, hj, hjx⟩ := advance_cover (hx i) hs hd
    refine ⟨j, hj, ?_⟩
    simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc]
    intro a
    by_cases ha : a = i
    · subst a
      exact hjx
    · have hfix := h.fixed a ha
      have hpa := hp j a
      have hxa := hx a
      omega

/-- The same sampled path gives the comparison steps and covers the whole
route. The boxes and the route are chosen before either scale parameter. -/
theorem Reach.exists_sampled_tube (h : Reach A n u v)
    (hA : ∀ x, A x → x ∈ closedCube z (8 * R)) :
    ∃ B : Site → Prop, Reach B n u v ∧ (∀ x, B x → A x) ∧
      (∃ J : Finset (Site × Site), J.card ≤ n + 1 ∧
        ∀ x, B x ↔ ∃ b ∈ J, ∀ i, b.1 i ≤ x i ∧ x i ≤ b.2 i) ∧
      ∀ s M : ℕ, 1 ≤ s → R ≤ M * s →
        ∃ p : ℕ → Site, ∃ k ≤ n * (16 * M + 1), p 0 = u ∧ p k = v ∧
          (∀ j ≤ k, B (p j)) ∧ (∀ j < k, supDist (p (j + 1)) (p j) ≤ s) ∧
          ∀ x, B x → ∃ j ≤ k, x ∈ closedCube (p j) s := by
  induction h with
  | @refl n u hu =>
    refine ⟨fun x => x = u, .refl rfl, fun x hx => hx.symm ▸ hu, ?_, ?_⟩
    · refine ⟨{(u, u)}, by simp, fun x => ?_⟩
      simp only [Finset.mem_singleton, exists_eq_left]
      exact ⟨fun hxu j => by rw [hxu]; exact ⟨le_rfl, le_rfl⟩,
        fun hx => funext fun j => le_antisymm (hx j).2 (hx j).1⟩
    · intro s M _ _
      refine ⟨fun _ => u, 0, Nat.zero_le _, rfl, rfl, fun _ _ => rfl, by simp, ?_⟩
      rintro x rfl
      refine ⟨0, le_rfl, ?_⟩
      simp [closedCube, Fintype.mem_piFinset, Finset.mem_Icc]
  | @cons n u v w i hseg _ ih =>
    obtain ⟨B, hB, hsub, ⟨J, hJ, hbox⟩, hsamp⟩ := ih
    let C (x : Site) := segmentBox u v x ∨ B x
    refine ⟨C, .cons ⟨hseg.fixed, fun x hx ht => .inl (hseg.in_box.inside x hx ht)⟩
      (hB.mono_allowed fun _ hx => .inr hx), ?_, ?_, ?_⟩
    · exact fun x hx => hx.elim (hseg.box_subset x) (hsub x)
    · let b : Site × Site := (fun j => min (u j) (v j), fun j => max (u j) (v j))
      refine ⟨insert b J, (Finset.card_insert_le _ _).trans (by omega), fun x => ?_⟩
      rw [Finset.exists_mem_insert, ← hbox x]
      rfl
    · intro s M hs hM
      rw [Nat.succ_mul, Nat.add_comm]
      exact (hseg.sample_box hA hs hM).append (hsamp s M hs hM)

/-- Sample a rectilinear route inside its allowed region, with the step
bound used by `CenterPath`. Each segment has length at most `16 * R`. -/
theorem Reach.sample (h : Reach A n u v) (hA : ∀ x, A x → x ∈ closedCube z (8 * R))
    (hs : 1 ≤ s) (hM : R ≤ M * s) :
    ∃ p : ℕ → Site, ∃ k ≤ n * (16 * M + 1), p 0 = u ∧ p k = v ∧
      (∀ j ≤ k, A (p j)) ∧ ∀ j < k, supDist (p (j + 1)) (p j) ≤ s := by
  obtain ⟨_, _, hsub, _, hsamp⟩ := h.exists_sampled_tube hA
  obtain ⟨p, k, hk, hp, hq, hm, hstep, _⟩ := hsamp s M hs hM
  exact ⟨p, k, hk, hp, hq, fun j hj => hsub _ (hm j hj), hstep⟩

/-- Package the samples as a `CenterPath` when the doubled cubes about
allowed centers survive and exclude the row mark. The terminal site is
specified so that two paths can be joined at a common test cell. -/
theorem Reach.centerPath {V : Type} {ι : Site → Option V} {S : Finset V} {x a : V}
    (h : Reach A n u v) (hA : ∀ c, A c → c ∈ closedCube z (8 * R))
    (hs : 1 ≤ s) (hM : R ≤ M * s) (hu : ι u = some a)
    (hout : ∀ c, A c → ∀ q ∈ closedCube c (2 * s), ι q ≠ some x)
    (hsurv : ∀ c, A c → ∀ q ∈ closedCube c (2 * s), ∀ b, ι q = some b → b ∈ S) :
    ∃ p : ℕ → Site, ∃ k ≤ n * (16 * M + 1), CenterPath ι S z R s x a p k ∧ p k = v := by
  obtain ⟨p, k, hk, hp, hq, hm, hstep⟩ := h.sample hA hs hM
  exact ⟨p, k, hk, ⟨by rw [hp, hu], fun j hj => hA _ (hm j hj), hstep,
    fun j hj => hout _ (hm j hj), fun j hj => hsurv _ (hm j hj)⟩, hq⟩

/-- Choose the route once, independently of the scale. Each segment contributes
one box and the terminal site contributes a singleton. The two corner maps
for the surface estimate are `Prod.fst` and `Prod.snd`. -/
theorem Reach.exists_tube (h : Reach A n u v)
    (hA : ∀ x, A x → x ∈ closedCube z (8 * R)) :
    ∃ B : Site → Prop, Reach B n u v ∧ (∀ x, B x → A x) ∧
      (∃ J : Finset (Site × Site), J.card ≤ n + 1 ∧
        ∀ x, B x ↔ ∃ b ∈ J, ∀ i, b.1 i ≤ x i ∧ x i ≤ b.2 i) ∧
      ∀ s M : ℕ, 1 ≤ s → R ≤ M * s →
        ∃ I : Finset Site, I.card ≤ n * (16 * M + 1) + 1 ∧
          (∀ c ∈ I, B c) ∧ ∀ x, B x → ∃ c ∈ I, x ∈ closedCube c s := by
  obtain ⟨B, hB, hsub, hbox, hsamp⟩ := h.exists_sampled_tube hA
  refine ⟨B, hB, hsub, hbox, fun s M hs hM => ?_⟩
  obtain ⟨p, k, hk, _, _, hm, _, hcov⟩ := hsamp s M hs hM
  refine ⟨(Finset.range (k + 1)).image p, Finset.card_image_le.trans ?_, ?_, ?_⟩
  · rw [Finset.card_range]
    exact Nat.succ_le_succ hk
  · intro c hc
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
    exact hm j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  · intro x hx
    obtain ⟨j, hj, hxj⟩ := hcov x hx
    exact ⟨p j, Finset.mem_image_of_mem p (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)), hxj⟩

end IsingOrderedGap.AppAB4
