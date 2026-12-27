-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Prepare

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppBB10

open IsingOrderedGap.AppAFull

/-! The sequence of candidate pairs of plans is fixed before averaging
over either family. The extra clearance factor shrinks only the upper
end of the progression. -/

variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]
variable {F : FiniteGraph V} {ι : Site → Option V} {z : Site}
variable {m₀ r n d l L t T : ℕ}
variable {β H H' Δ E ν K R₀ C p q G J g t₀ : ℝ}

def Series (F : FiniteGraph V) (ι : Site → Option V) (z : Site)
    (m₀ r n l d : ℕ) (ν K R₀ C p q c g : ℝ) (P Q : ℕ → Plan V) : Prop :=
  ∀ i < n - (d+1),
    Prepared F ι z m₀ r (windowScale m₀ (i+1)) (windowScale m₀ (i+(1+l)))
      (windowScale m₀ (i+(1+d-l))) (windowScale m₀ (i+(1+d))) ν K R₀ C p q c g (P i) (Q i)

/-- The same plan may be used for every unused index. -/
theorem prepare_series (ho : WindowOffsets L l d)
    (ht : WindowWidth ((2^18)^d) t q C p) (hT : 2 ≤ T) (ht₀ : t₀ ≤ (T : ℝ) / 2)
    (hm : L ≤ m₀) (htT : t*T ≤ m₀) (hn : d+1 < n)
    (hr : ∀ j < n, 200 * windowScale m₀ j ≤ r)
    (hf : IsHomogeneousInCube F ι β z (20*r)) (hscale : ((20*r : ℕ) : ℝ) ≤ H)
    (hl : LocalCuts β H Δ K (2028*8) G L) (hΓ : GammaBounds β H J)
    (hc : let A : ℕ := (2^18)^d
          let M := 2*t*A
          let D := 2*t*T*A
          ConnectAt β H' (M : ℝ) t₀ (D : ℝ) g (13*(16*D+1)))
    (hconnect : ∀ j < n, ((20 * windowScale m₀ j : ℕ) : ℝ) ≤ H')
    (h : CriticalTheoryInputs Δ E) (hG : 0 < G) (hJ : 0 < J)
    (hν : ν ≤ 5 * protectedBandExponent Δ) (hR₀ : 0 ≤ R₀) :
    ∃ P Q, Series F ι z m₀ r n l d ν K R₀ C p q (2*(G*J)^2) g P Q := by
  have hL := ho.ratio
  have hd := ho.span
  have ht' : t ≤ m₀ := (Nat.le_mul_of_pos_right t (by omega : 0 < T)).trans htT
  let ok (i : ℕ) (P Q : Plan V) :=
    Prepared F ι z m₀ r (windowScale m₀ (i+1)) (windowScale m₀ (i+(1+l)))
      (windowScale m₀ (i+(1+d-l))) (windowScale m₀ (i+(1+d))) ν K R₀ C p q (2*(G*J)^2) g P Q
  have he (i : ℕ) (hi : i < n-(d+1)) : ∃ P Q, ok i P Q := by
    have hw := ho.bounds (by omega : 1 ≤ m₀) i
    have he := hw.prepare hL hm (hr _ (by omega)) hf hscale hl hΓ hc
      (hconnect _ (by omega)) h hG hJ hν hR₀ (hw.width ht ht')
      (hw.subdivide ht.five_le hT htT) ht₀
    rw [show i+1+l = i+(1+l) by omega, show i+1+d-l = i+(1+d-l) by omega,
      show i+1+d = i+(1+d) by omega] at he
    exact he
  obtain ⟨P₀,Q₀,_⟩ := he 0 (by omega)
  have hfam (i : ℕ) : ∃ P Q, i < n-(d+1) → ok i P Q := by
    by_cases hi : i < n-(d+1)
    · obtain ⟨P,Q,hPQ⟩ := he i hi
      exact ⟨P,Q,fun _ => hPQ⟩
    · exact ⟨P₀,Q₀,fun h => (hi h).elim⟩
  choose P Q hp using hfam
  exact ⟨P,Q,hp⟩

theorem clearance {c d : ℝ} (hd : 0 < d) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ N r m : ℕ, ((20*r : ℕ) : ℝ) ≤ c * N → M * m ≤ r →
      ((20*m : ℕ) : ℝ) ≤ d * N := by
  obtain ⟨M,hM⟩ := exists_nat_gt (max 1 (c/d))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hM
  have hm : 1 ≤ M := by exact_mod_cast h₁.le
  refine ⟨M,hm,?_⟩
  intro N r m hr hu
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hm : 0 < (M : ℝ))
  calc
    _ = ((20 * (M * m) : ℕ) : ℝ) := by push_cast; ring
    _ ≤ ((20*r : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.mul_le_mul_left _ hu)
    _ ≤ c * N := hr
    _ ≤ M * d * N := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp h₂.le) (Nat.cast_nonneg _)
    _ = _ := mul_assoc _ _ _

end IsingOrderedGap.AppAB4
