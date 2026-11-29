module

public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Map
public import ReasLib.Probability.Process.PartialSum

@[expose] public section

open MeasureTheory

noncomputable section

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The law of the normalized partial sum `n⁻¹ (X₁ + ⋯ + Xₙ)` under `P`, using the first
`n` terms of the zero-based sequence `X`. -/
def normalizedPartialSumLaw (X : ℕ → Ω → ℝ) (P : Measure Ω) (n : ℕ+) : Measure ℝ :=
  Measure.map (fun ω ↦ _root_.partialSum X (n : ℕ) ω / (n : ℝ)) P

/-- The normalized partial-sum law is the pushforward of `P` by the first `n` terms'
empirical mean. -/
theorem normalizedPartialSumLaw_eq_map (X : ℕ → Ω → ℝ) (P : Measure Ω) (n : ℕ+) :
    normalizedPartialSumLaw X P n =
      Measure.map (fun ω ↦ _root_.partialSum X (n : ℕ) ω / (n : ℝ)) P :=
  rfl

end ProbabilityTheory
