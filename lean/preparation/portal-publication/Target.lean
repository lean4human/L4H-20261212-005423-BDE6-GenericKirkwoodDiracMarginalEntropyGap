import Mathlib

open scoped ComplexOrder in
def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    let M := Matrix (Fin d) (Fin d) ℂ
    let unitaries : Set M := {U | U.conjTranspose * U = 1}
    let nonMub := fun (U : M) =>
      ∃ i j : Fin d, Complex.normSq (U i j) ≠ (d : ℝ)⁻¹
    let nonzeroOverlaps := fun (U : M) =>
      ∀ i j : Fin d, U i j ≠ 0
    let isDensity := fun (ρ : M) =>
      ρ.PosSemidef ∧ Matrix.trace ρ = 1
    let isUnitVector := fun (ψ : Fin d → ℂ) =>
      Finset.univ.sum (fun i => Complex.normSq (ψ i)) = 1
    let projector := fun (ψ : Fin d → ℂ) =>
      ((fun i j => ψ i * star (ψ j)) : M)
    let isKDPositive := fun (U ρ : M) =>
      ∀ i j : Fin d,
        let q := star (U i j) * Finset.univ.sum (fun k => ρ i k * U k j)
        q.im = 0 ∧ 0 ≤ q.re
    let shannon := fun (p : Fin d → ℝ) =>
      Finset.univ.sum (fun i => Real.negMulLog (p i))
    let marginalEntropy := fun (U ρ : M) =>
      shannon (fun i => (ρ i i).re) +
        shannon (fun j => ((U.conjTranspose * ρ * U) j j).re)
    let strictGap := fun (U : M) =>
      ∃ pureMin kdMin : ℝ,
        (∃ ψ : Fin d → ℂ,
          isUnitVector ψ ∧ marginalEntropy U (projector ψ) = pureMin) ∧
        (∀ ψ : Fin d → ℂ,
          isUnitVector ψ → pureMin ≤ marginalEntropy U (projector ψ)) ∧
        (∃ ρ : M, isDensity ρ ∧ isKDPositive U ρ ∧ marginalEntropy U ρ = kdMin) ∧
        (∀ ρ : M, isDensity ρ → isKDPositive U ρ → kdMin ≤ marginalEntropy U ρ) ∧
        pureMin < kdMin
    let leftTranslate (U : M) (V : Fin d → Fin d → ℂ) : Fin d → Fin d → ℂ :=
      (U * Matrix.of V : M)
    ∃ haar : MeasureTheory.Measure (Fin d → Fin d → ℂ),
      haar Set.univ = 1 ∧ haar unitaries = 1 ∧
      (∀ U ∈ unitaries, MeasureTheory.Measure.map (leftTranslate U) haar = haar) ∧
      haar {U : M | U ∈ unitaries ∧ nonzeroOverlaps U ∧ nonMub U ∧ ¬ strictGap U} = 0
