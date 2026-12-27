-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_LossMatrix

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppAFull

/-! The two applications in Appendix A. The cost of several hits is
paid using the actual mass floors and the geometric progression. For
two ghosts one also keeps the first marginal and the first estimate of
Lemma A.6 with the two marks in the indicated order. -/

def Joining (δ : ℝ) : Prop :=
  ∃ νmax cstar : ℝ, 0 < νmax ∧ 0 < cstar ∧
    ∀ (ν₀ : ℝ), 0 < ν₀ → ν₀ ≤ νmax →
      ∀ (C_L C_var : ℝ), 1 ≤ C_L → 1 ≤ C_var →
      ∀ ε D_star : ℝ, 0 < ε → ε < 1 / 10 → 1 ≤ D_star →
      ∀ cI PI P C₁ J₀ G₀ : ℝ, 0 < cI → 1 ≤ J₀ → 1 ≤ G₀ →
        ∃ (c_J : ℝ) (n_min m_min M : ℕ), 0 < c_J ∧ 1 ≤ n_min ∧ 1 ≤ m_min ∧
            ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
          let N := firstExcessScale β δ
          ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V)
            (rc : RandomCurrentModel F) (ι : Site → Option V)
            (z : Site) (C₂ r : ℕ) (H I O : ℝ) (I_bands : Finset ℕ)
            (π₁ π₂ ν₁ ν₂ α₁ α₂ : V → ℝ) (η : V → V → ℝ) (U₁ : V → ℝ),
            60 ≤ C₂ → 20 ≤ r → ((C₂ * r : ℕ) : ℝ) ≤ cstar * (N : ℝ) →
            IsHomogeneousInCube F ι β z (C₂ * r) →
            2 ≤ H → n_min ≤ I_bands.card → H ^ (D_star + 1) ≤ (r : ℝ) →
            (8 * Real.log ((2 ^ 18 : ℕ) : ℝ))⁻¹ * ε * Real.log H ≤ (I_bands.card : ℝ) →
            (∀ m ∈ I_bands, m_min ≤ m ∧ 200 * m ≤ r) →
            (∀ m₁ ∈ I_bands, ∀ m₂ ∈ I_bands, m₁ < m₂ → 2 ^ 18 * m₁ ≤ m₂) →
            (∀ m ∈ I_bands, ⌊(r : ℝ) * H ^ (-D_star)⌋₊ + 1 ≤ m ∧
              ⌊(r : ℝ) * H ^ (-ε)⌋₊ ≤ m ∧ (r : ℝ) / (m : ℝ) ≤ 2 * H) →
            (∃ m₀ ≥ m_min, I_bands = (Finset.range I_bands.card).image
              (fun i => (2 ^ 18) ^ i * m₀)) →
            (∀ m ∈ I_bands, M * m ≤ r) →
            (∀ v, 0 ≤ π₁ v ∧ 0 ≤ π₂ v ∧ 0 ≤ ν₁ v ∧ 0 ≤ ν₂ v ∧ 0 ≤ α₁ v ∧ 0 ≤ α₂ v) →
            (∀ x y, 0 ≤ η x y) →
            (∑ x : V, π₁ x) = 1 → (∑ x : V, π₂ x) = 1 →
            (∑ u : V, ν₁ u) = 1 → (∑ w : V, ν₂ w) = 1 →
            (∑ x : V, ∑ y : V, η x y) = 1 →
            I = (∑ x : V, ∑ y : V, ∑ u : V, ∑ w : V,
              π₁ x * π₂ y * ν₁ u * ν₂ w * rc.M y w x u) →
            O = (∑ x : V, ∑ y : V, ∑ a : V, ∑ b : V,
              η x y * α₁ a * α₂ b * rc.M y b x a) →
            (U₁ = (fun a => F.pairMeasure (embeddedUniform ι (closedCube z r))
                (fun v => if v = a then 1 else 0)) ∨ U₁ = (fun _ => √(criticalA r))) →
            (∀ v, (π₁ v ≠ 0 → ∀ m ∈ I_bands, ∃ x ∈ closedCube z m, ι x = some v) ∧
                  (π₂ v ≠ 0 → ∀ m ∈ I_bands, ∃ x ∈ closedCube z m, ι x = some v)) →
            (∀ x y, η x y ≠ 0 → ∀ m ∈ I_bands,
              (∃ qx ∈ closedCube z m, ι qx = some x) ∧ (∃ qy ∈ closedCube z m, ι qy = some y)) →
            (∀ v, (ν₁ v ≠ 0 ∨ ν₂ v ≠ 0) →
              (∃ x ∈ closedCube z (2 * r), ι x = some v) ∧
              (∀ x ∈ closedCube z (r / 4), ι x ≠ some v)) →
            (∀ v, (α₁ v ≠ 0 ∨ α₂ v ≠ 0) → ∀ x ∈ closedCube z (2 * r), ι x ≠ some v) →
            0 < I → 0 < O →
            cI * H ^ (-PI) * criticalA r ^ 2 ≤ I →
            ((1 / 2 : ℝ) * H ^ (-P) * F.pairMeasure (embeddedUniform ι (closedCube z r)) α₁ *
                F.pairMeasure (embeddedUniform ι (closedCube z r)) α₂ ≤ O ∨
             ∃ a b : V, α₁ = (fun v => if v = a then 1 else 0) ∧
               α₂ = (fun v => if v = b then 1 else 0) ∧
               let p := signMatchProb F a b
               let π := fun x => ∑ y, η x y
               0 < p ∧ p < 1 ∧ p * (1 - p) * (H ^ (-P) * criticalA r) ≤ O ∧
               F.pairMeasure π π ≤ J₀ * H ^ C₁ * criticalA r ∧
               (∑ D : Finset V, if b ∉ D then
                 compWeightMeasure rc π (fun v => if v = a then 1 else 0) D else 0) ≤
                 G₀ * p * (1 - p) * √(F.pairMeasure π π)) →
            -- Inner family `I` non-excluded mass `≥ (3/4) * I` and row log-variation
            (∃ Good_I : V → V → V → V → Finset V → Bool,
              (∀ x y u w D, Good_I x y u w D = true →
                0 < (F.deleteVertices D).pair x u ∧
                ∑ m ∈ I_bands, bandLoss F (F.deleteVertices D) ι z m ν₀ ≤
                  C_L * (I_bands.card : ℝ) ∧
                ∀ m ∈ I_bands,
                  let J' := F.deleteVertices D
                  let Vm := embeddedUniform ι (bandSet z m)
                  let a_m := J'.pairMeasure (fun q => if q = x then 1 else 0) Vm
                  let b_m := J'.pairMeasure (fun q => if q = u then 1 else 0) Vm
                  0 < a_m ∧ 0 < b_m ∧
                  |Real.log (a_m / criticalA r)| + |Real.log (b_m / criticalA r)| ≤
                    C_var * (1 + Real.log H + Real.log (bandLoss F J' ι z m ν₀))) ∧
              (3 / 4 : ℝ) * I ≤
                ∑ x : V, ∑ y : V, ∑ u : V, ∑ w : V, ∑ D : Finset V,
                  if Good_I x y u w D = true then
                    π₁ x * π₂ y * ν₁ u * ν₂ w * rc.compWeight y w D * F.pairDeleted D x u
                  else 0) →
            -- Outer family `O` non-excluded mass `≥ (3/4) * O` and row log-variation
            (∃ Good_O : V → V → V → V → Finset V → Bool,
              (∀ x y a b D, Good_O x y a b D = true →
                0 < U₁ a ∧
                ∑ m ∈ I_bands, bandLoss F (F.deleteVertices D) ι z m ν₀ ≤
                  C_L * (I_bands.card : ℝ) ∧
                ∀ m ∈ I_bands,
                  let J' := F.deleteVertices D
                  let Vm := embeddedUniform ι (bandSet z m)
                  let a_m := J'.pairMeasure (fun q => if q = x then 1 else 0) Vm
                  let b_m := J'.pairMeasure (fun q => if q = a then 1 else 0) Vm
                  0 < a_m ∧ 0 < b_m ∧
                  |Real.log (a_m / criticalA r)| + |Real.log (b_m / U₁ a)| ≤
                    C_var * (1 + Real.log H + Real.log (bandLoss F J' ι z m ν₀))) ∧
              (3 / 4 : ℝ) * O ≤
                ∑ x : V, ∑ y : V, ∑ a : V, ∑ b : V, ∑ D : Finset V,
                  if Good_O x y a b D = true then
                    η x y * α₁ a * α₂ b * rc.compWeight y b D * F.pairDeleted D x a
                  else 0) →
            c_J * (I * O) / criticalA r ^ 2 ≤
              ∑ x : V, ∑ y : V, ∑ a : V, ∑ b : V, π₁ x * π₂ y * α₁ a * α₂ b * rc.M x a y b

end IsingOrderedGap.AppAB4
