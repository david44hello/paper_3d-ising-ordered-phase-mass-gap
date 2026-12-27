-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_B4Prepared
import all IsingOrderedGap.Proofs.AppA_B4Confined

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppAB4

private lemma progression_window_range {z : Site} {m₀ r n d : ℕ}
    (hbands : ∀ j < n, 200 * windowScale m₀ j ≤ r) :
    WindowRange z m₀ r (fun i => windowScale m₀ (i + 1))
      (fun i => windowScale m₀ (i + 1 + d)) (n - (d + 1)) (d + 1) := by
  constructor
  · intro i hi
    have hbase : 4 * m₀ ≤ windowScale m₀ 1 := by
      simpa only [windowScale, pow_one] using Nat.mul_le_mul_right m₀ (by decide : 4 ≤ 2 ^ 18)
    exact ⟨hbase.trans (windowScale_mono m₀ (by omega)),
      windowScale_mono m₀ (Nat.le_add_right _ _), hbands _ (by omega)⟩
  · intro i _ j _ hij hgap
    rcases lt_or_gt_of_ne hij with h | h
    · exact Or.inl (window_separated m₀ h hgap)
    · rw [Nat.dist_comm] at hgap
      exact Or.inr (window_separated m₀ h hgap)

variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]

/-- Deficit for one family along a progression of joining windows. Use offsets
`1, 1 + l` for the near mark and `1 + d, 1 + (d - l)` for the far mark. -/
theorem family_deficit_of_progression {F : FiniteGraph V} (rc : RandomCurrentModel F)
    {ι : Site → Option V} {z : Site} {β H : ℝ} {m₀ r n d : ℕ}
    {ν K R₀ A B C C' p q W : ℝ} (t : Bool) (a b : ℕ) (plans : ℕ → Plan V)
    (ρ : Labels V) (S : ℝ) (G : Test V)
    (hd : 2 * (d + 1) ≤ n) (ha : a ≤ d + 1) (hb : b ≤ d + 1)
    (hbands : ∀ j < n, 200 * windowScale m₀ j ≤ r) (hm₀ : 1 ≤ m₀) (hR₀ : 0 ≤ R₀)
    (hf : IsHomogeneousInCube F ι β z (20 * r)) (hscale : ((20 * r : ℕ) : ℝ) ≤ H)
    (hr : RegularAt F ι z m₀ n ν A B C K R₀)
    (ht : Family.HitAt β H C' p q W R₀ (d + 1))
    (hdensity : ∀ i < n - (d + 1), (plans i).density = R₀)
    (hcov : ∀ i < n - (d + 1), ∀ u, (plans i).μ u ≠ 0 →
      Covered ι z (windowScale m₀ (i + 1)) (windowScale m₀ (i + 1 + d))
        C' p q ((plans i).tube u))
    (hρ : Family.Nonneg ρ)
    (hsum : S = ∑ x, ∑ y, ∑ u, ∑ v, ρ x y u v * rc.M y v x u)
    (hS : 0 < S)
    (hgood : 3 / 4 * S ≤ ∑ x, ∑ y, ∑ u, ∑ v, ∑ D, if G x y u v D then
      ρ x y u v * rc.compWeight y v D * F.pairDeleted D x u else 0)
    (hfit : ∀ x y u v D, G x y u v D →
      Fit F ι z (windowScale m₀) n ν A B C (keep t x u) D)
    (hsupp : ∀ x y u v, ρ x y u v ≠ 0 → Within ι z m₀ x ∧ Within ι z m₀ y ∧
      ¬ Within ι z (r / 4) u ∧ ¬ Within ι z (r / 4) v)
    (hload : Family.load F ρ (N₀ ι z m₀) (O₀ ι z r) ≤ W ^ (n - (d + 1)) * S) :
    (∑ i ∈ Finset.range (n - (d + 1)), max 0 (27 / 40 * S -
      Family.mass F ρ t (plans i) (selected F ι z (windowScale m₀) ν K R₀ t a b i))) ≤
        ((n - (d + 1) : ℕ) : ℝ) * S * (1 / 12) := by
  have hzero : windowScale m₀ 0 = m₀ := by simp [windowScale]
  refine family_deficit (rc := rc) (ι := ι) (z := z) t ρ G (windowScale m₀) ν K R₀ S
    n (d + 1) a b plans hd ha hb hρ hsum hS hgood ?_ hR₀ hdensity ?_
  · intro x y u v D hne hG
    obtain ⟨hx, _, hu, _⟩ := hsupp x y u v hne
    refine hr (keep t x u) t D ?_ (hfit x y u v D hG)
    intro j hj
    cases t
    · have h := hbands j hj
      exact mt (within_mono (by omega : 8 * windowScale m₀ j - 1 ≤ r / 4)) hu
    · exact within_mono (hzero.ge.trans (windowScale_mono m₀ (Nat.zero_le j))) hx
  · have hbase : 200 * m₀ ≤ r := by
      simpa only [hzero] using hbands 0 (by omega)
    refine ht rc ι z m₀ r (n - (d + 1)) (fun i => windowScale m₀ (i + 1))
      (fun i => windowScale m₀ (i + 1 + d)) plans ρ S hf hscale hm₀ hbase
      (progression_window_range hbands) hcov hρ ?_ hsum hload
    intro x y u v hne
    obtain ⟨_, hy, _, hv⟩ := hsupp x y u v hne
    exact ⟨hy, hv⟩

end IsingOrderedGap.AppAB4
