-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_B4Prepared
import all IsingOrderedGap.Proofs.AppA_B4Confined

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppAB4

variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]
variable {F : FiniteGraph V} {ι : Site → Option V} {z : Site}
variable {L m₀ A m n N R r w M T s D : ℕ}
variable {β H H' Δ E K G J ν R₀ C p q t₀ g : ℝ}

/-- Choose both tube maps before the marks. Each map supplies the cover,
the surface bound for its cut, and the reserve for the common routing. -/
theorem WindowBounds.prepare (hw : WindowBounds L m₀ A m n N R)
    (hL : 30 ≤ L) (hm₀ : L ≤ m₀) (hRr : 200 * R ≤ r)
    (hf : IsHomogeneousInCube F ι β z (20 * r)) (hscale : ((20 * r : ℕ) : ℝ) ≤ H)
    (hl : LocalCuts β H Δ K (2028 * 8) G L) (hΓ : GammaBounds β H J)
    (hc : ConnectAt β H' (M : ℝ) t₀ (D : ℝ) g (13 * (16 * D + 1)))
    (hconnect : ((20 * R : ℕ) : ℝ) ≤ H')
    (h : CriticalTheoryInputs Δ E) (hG : 0 < G) (hJ : 0 < J)
    (hν : ν ≤ 5 * protectedBandExponent Δ) (hR₀ : 0 ≤ R₀)
    (hw' : WindowTube m R w M q C p) (hs : WindowSubdivision R w T s D)
    (ht : t₀ ≤ (T : ℝ) / 2) :
    ∃ P Q, Prepared F ι z m₀ r m n N R ν K R₀ C p q (2 * (G * J) ^ 2) g P Q := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hw.scaleOK hL hm₀ hRr hscale hf
  have hR := h₃.positive
  have hfR : IsHomogeneousInCube F ι β z (20 * R) :=
    AppAFull.isHomogeneousInCube_mono (by omega)
      (AppA1Local261GProof.closedCube_mono z (by omega)) hf
  have hnR := hw.n_le_N.trans hw.N_le_R
  have hmR := hw.inner.trans hnR
  obtain ⟨T₁, hT₁⟩ := reserve_map (t := m) hfR hw.positive hmR (Or.inl rfl)
    h₂.positive hnR hw'
  obtain ⟨T₂, hT₂⟩ := reserve_map (t := R) hfR hw.positive hmR (Or.inr rfl)
    h₄.positive hw.N_le_R hw'
  refine ⟨bandPlan h₁ h₂ T₁ hR₀, bandPlan h₃ h₄ T₂ hR₀, rfl, rfl,
    fun u hu => (hT₁ u hu).2.2, fun u hu => (hT₂ u hu).2.2, ?_, ?_, ?_⟩
  · intro x y a b hx hy ha ha' hb hb'
    exact hw.inner_cut (T := T₁) h₁ h₂ le_rfl hRr hscale hf hl hΓ h hG hJ hν hR₀
      (fun u hu => (hT₁ u hu).2.1) hx hy ha ha' hb hb'
  · intro x y a b hx hy ha hb
    exact hw.outer_cut (T := T₂) h₃ h₄ le_rfl hRr hscale hf hl hΓ h hG hJ hν hR₀
      (fun u hu => (hT₂ u hu).2.1) hx hy ha hb
  · intro x y a b hx hy ha hb
    have hmid := hw.mid_gap.trans ((Nat.div_le_self N L).trans hw.N_le_R)
    have hpos := hw.mid_lt
    have hout : 8 * R - 1 ≤ 2 * r := by omega
    refine hc F ι z R (L * n) _ _ x y a b (by omega) (by omega) hconnect hfR ?_
    exact routed_of_reserved (T₁ := T₁) (T₂ := T₂) h₁ h₂ h₃ h₄ hR₀ hfR hw hL hw' hs ht
      (fun u hu => (hT₁ u hu).1) (fun u hu => (hT₂ u hu).1)
      (within_mono hw.base_le_m hx) (within_mono hw.base_le_m hy)
      (mt (within_mono hout) ha) (mt (within_mono hout) hb)

end IsingOrderedGap.AppAB4
