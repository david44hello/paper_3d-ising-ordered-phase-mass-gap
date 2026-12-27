-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_B4Apply
public import IsingOrderedGap.Proofs.AppA_B4Gamma
public import IsingOrderedGap.Proofs.AppA_B4Window
import all IsingOrderedGap.Proofs.AppA_B4Confined

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppAFull IsingOrderedGap.AppBB10

/-! The two orientations of the cuts in a fixed joining window.
Both inner cuts use the amplitude at the common bridge scale R.
The outer cuts discard near marks and keep the exterior vertices. -/

variable {V : Type} [Fintype V] [DecidableEq V]
variable {F : FiniteGraph V} {ι : Site → Option V} {z : Site}
variable {L₀ L m₀ A m n N R r : ℕ} {β H Δ E K G C ν R₀ : ℝ}

/-- The four scales in the order used by the two band plans. The middle
gap keeps the larger inner confinement cube inside the parent cube. -/
theorem WindowBounds.scaleOK (hw : WindowBounds L m₀ A m n N R)
    (hL : 30 ≤ L) (hm₀ : L ≤ m₀) (hRr : 200 * R ≤ r)
    (hscale : ((20 * r : ℕ) : ℝ) ≤ H) (hf : IsHomogeneousInCube F ι β z (20 * r)) :
    ScaleOK F ι z β H m L true ∧ ScaleOK F ι z β H n L true ∧
    ScaleOK F ι z β H R L false ∧ ScaleOK F ι z β H N L false := by
  have ok (t : ℕ) (b : Bool) (ht : L ≤ t) (hsub : confineRadius t L b ≤ 20 * r) :
      ScaleOK F ι z β H t L b := by
    have hpos : 1 ≤ confineRadius t L b := by
      unfold confineRadius
      split <;> exact Nat.mul_pos (by omega) (by omega)
    exact ⟨by omega, hL, fun _ => ht, (Nat.cast_le.mpr hsub).trans hscale,
      isHomogeneousInCube_mono hpos (AppA1Local261GProof.closedCube_mono z hsub) hf⟩
  have hLm := hw.L_le_m hm₀
  have hmn := hw.inner
  have hnN := hw.n_le_N
  have hNR := hw.N_le_R
  have hinner := hw.inner_gap
  have hmid := hw.mid_gap.trans (Nat.div_le_self N L)
  exact ⟨ok m true hLm (by change L * m ≤ 20 * r; omega),
    ok n true (by omega) (by change L * n ≤ 20 * r; omega),
    ok R false (by omega) (by change 30 * R ≤ 20 * r; omega),
    ok N false (by omega) (by change 30 * N ≤ 20 * r; omega)⟩

private lemma cut_product {u v D : ℝ} (hG : 0 < G) (hD : 0 ≤ D)
    (hv : 0 ≤ v) (huD : u ≤ D) (hvD : v ≤ D) :
    G * u * (2 * (G * v)) ≤ 2 * (G * D) ^ 2 := by
  calc
    _ ≤ G * D * (2 * (G * D)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left huD hG.le)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvD hG.le) zero_le_two)
        (by positivity) (by positivity)
    _ = _ := by ring

variable [LinearOrder V] {T : V → Finset V} {x y a b : V}

/-- Retain the two near marks. Each discarded annulus mark contributes
one factor of the same amplitude ratio, even at the second band. -/
theorem WindowBounds.inner_cut (hw : WindowBounds L m₀ A m n N R)
    (h₁ : ScaleOK F ι z β H m L true) (h₂ : ScaleOK F ι z β H n L true)
    (hL : L₀ ≤ L) (hRr : 200 * R ≤ r)
    (hscale : ((20 * r : ℕ) : ℝ) ≤ H) (hf : IsHomogeneousInCube F ι β z (20 * r))
    (hl : LocalCuts β H Δ K (2028 * 8) G L₀) (hΓ : GammaBounds β H C)
    (h : CriticalTheoryInputs Δ E) (hG : 0 < G) (hC : 0 < C)
    (hν : ν ≤ 5 * protectedBandExponent Δ) (hR₀ : 0 ≤ R₀)
    (hs : ∀ u, embeddedUniform ι (bandSet z m) u ≠ 0 → SurfaceBound ι z n (T u) (2028 * 8))
    (hx : Within ι z m₀ x) (hy : Within ι z m₀ y)
    (ha : Within ι z (2 * r) a) (ha' : ¬ Within ι z (r / 4) a)
    (hb : Within ι z (2 * r) b) (hb' : ¬ Within ι z (r / 4) b) :
    (bandPlan h₁ h₂ T hR₀).CutAt (activeW F) Finset.univ x y a b
      (Eligible F ι z m n ν K R₀ x) ((2 * (G * C) ^ 2) * (criticalA r / criticalA R) ^ 2) := by
  have hmR := hw.m_le_R
  have hnR := hw.n_le_N.trans hw.N_le_R
  have hm₀n := hw.base_le_m.trans (show m ≤ n by have := hw.inner; omega)
  refine hl.at_bands h hG h₁ h₂ hL hw.inner_gap hν hR₀ hs
    (within_mono hw.base_le_m hx) ?_ (within_mono hm₀n hy) ?_ ?_
  · exact mt (within_mono (by omega : 8 * m - 1 ≤ r / 4)) ha'
  · exact mt (within_mono (by omega : 8 * n - 1 ≤ r / 4)) hb'
  · have ga := (hΓ F ι z m R r h₁.positive hmR (by omega) (by omega) hscale hf).1 a ha ha'
    have gb := (hΓ F ι z n R r h₂.positive hnR (by omega) (by omega) hscale hf).1 b hb hb'
    have hratio := div_pos (h.criticalA_pos r) (h.criticalA_pos R)
    exact (cut_product hG (mul_nonneg hC.le hratio.le) (gamma_nn h F ι z n b) ga gb).trans_eq
      (by rw [← mul_assoc G C, mul_pow, ← mul_assoc])

/-- Retain the exterior marks. Only the near marks occur in the two
gamma factors, so the bound also applies to exterior ghosts. -/
theorem WindowBounds.outer_cut (hw : WindowBounds L m₀ A m n N R)
    (h₃ : ScaleOK F ι z β H R L false) (h₄ : ScaleOK F ι z β H N L false)
    (hL : L₀ ≤ L) (hRr : 200 * R ≤ r)
    (hscale : ((20 * r : ℕ) : ℝ) ≤ H) (hf : IsHomogeneousInCube F ι β z (20 * r))
    (hl : LocalCuts β H Δ K (2028 * 8) G L₀) (hΓ : GammaBounds β H C)
    (h : CriticalTheoryInputs Δ E) (hG : 0 < G) (hC : 0 < C)
    (hν : ν ≤ 5 * protectedBandExponent Δ) (hR₀ : 0 ≤ R₀)
    (hs : ∀ u, embeddedUniform ι (bandSet z R) u ≠ 0 → SurfaceBound ι z N (T u) (2028 * 8))
    (hx : Within ι z m₀ x) (hy : Within ι z m₀ y)
    (ha : ¬ Within ι z (2 * r) a) (hb : ¬ Within ι z (2 * r) b) :
    (bandPlan h₃ h₄ T hR₀).CutAt (activeW F) Finset.univ a b x y
      (Eligible F ι z R N ν K R₀ a) (2 * (G * C) ^ 2) := by
  have hNR := hw.N_le_R
  have hmN : m ≤ N := by have := hw.inner; have := hw.n_le_N; omega
  have hxR := within_mono (hw.base_le_m.trans hw.m_le_R) hx
  have hyN := within_mono (hw.base_le_m.trans hmN) hy
  refine hl.at_bands h hG h₃ h₄ hL hw.outer_gap hν hR₀ hs ?_ hxR ?_ hyN ?_
  · exact mt (within_mono (by omega : 8 * R - 1 ≤ 2 * r)) ha
  · exact mt (within_mono (by omega : 8 * N - 1 ≤ 2 * r)) hb
  · have gx := (hΓ F ι z R R r h₃.positive le_rfl (by omega) hRr hscale hf).2 x hxR
    have gy := (hΓ F ι z N R r h₄.positive hNR (by omega) (by omega) hscale hf).2 y hyN
    exact cut_product hG hC.le (gamma_nn h F ι z N y) gx gy

end IsingOrderedGap.AppAB4
