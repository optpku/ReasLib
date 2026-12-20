/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.Markov.HarmonicStopping
public import ReasLib.Probability.RandomWalk.ElectricalPotential

/-!
# Electrical potentials at first entrance

On a finite conductance network, an electrical potential is harmonic for
the weighted walk away from the boundary. If the walk starts outside the
boundary and enters it almost surely, its initial potential equals the
expected potential at the first entrance. The finite vertex set gives the
boundedness needed for the harmonic stopping argument.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 19.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

universe u v

namespace ProbabilityTheory

variable {E : Type u} [Fintype E] [MeasurableSpace E] [DiscreteMeasurableSpace E]
variable {Ω : Type v} [MeasurableSpace Ω]

variable {p C : E → E → ℝ≥0∞} {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
variable [IsRandomWalkWithWeights p C]
variable [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]

include p P X

/-- On a finite conductance network, the electrical potential at a starting point `x ∉ A`
equals its expected value at the first entrance into `A` searched from time `1`, provided
that entrance is almost surely finite. -/
theorem electricalPotential_eq_expectation_at_firstEntrance
    {A : Set E} {u : E → ℝ} {x : E}
    (hu : IsElectricalPotential C A u) (hx : x ∉ A)
    (hτ : (P x : Measure Ω) {ω | hittingAfter X A 1 ω < ⊤} = 1) :
    u x = ∫ ω, u (stoppedValue X (hittingAfter X A 1) ω) ∂(P x : Measure Ω) := by
  have hu_harmonic : IsHarmonicOutside (discreteMatrixKernel p) A u :=
    electricalPotential_isHarmonicOn_compl (p := p) (C := C) hu
  have hu_bdd : Bornology.IsBounded (Set.range u) := (Set.toFinite (Set.range u)).isBounded
  exact harmonic_eq_expectation_at_firstEntrance
    (κ := discreteMatrixKernel p) (P := P) (X := X) hu_bdd hu_harmonic hx hτ

end ProbabilityTheory
