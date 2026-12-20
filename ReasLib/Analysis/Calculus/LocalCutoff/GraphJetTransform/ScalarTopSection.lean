/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.IteratedDeriv
public import ReasLib.Analysis.Calculus.LocalCutoff.GraphJetTransform.TopSectionOperator

/-!
# Holonomic top sections from scalar derivatives

For a real curve, a continuous value field specifying the derivative of
the order-$(r-1)$ iterated scalar derivative determines an order-$r$
multilinear section. Its left currying gives the Fréchet derivative of
the predecessor Taylor section. This packages scalar derivative data as
holonomic top-section data.
-/

@[expose] public section

noncomputable section

universe u

namespace LocalCutoff.GraphTransform

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Scalar top-jet data for a real curve `ζ` at order `r` consists of a continuous
value field giving the pointwise derivative of `iteratedDeriv (r - 1) ζ`. -/
structure ScalarTopJetDerivativeData (ζ : ℝ → X) (r : ℕ) where
  value : ℝ → X
  continuous_value : Continuous value
  derivative : ∀ u, HasDerivAt (iteratedDeriv (r - 1) ζ) (value u) u

/-- A scalar predecessor derivative gives the Fréchet derivative of the corresponding
multilinear Taylor section by left currying the embedded value at the given point. -/
theorem ScalarTopJetDerivativeData.hasFDerivAt_section
    {ζ : ℝ → X} {r : ℕ}
    (data : ScalarTopJetDerivativeData ζ r) (u : ℝ) :
    HasFDerivAt
      (fun y ↦ (ftaylorSeries ℝ ζ y) (r - 1))
      (LocalInvariantGraph.topSectionValue (r - 1) (data.value u)).curryLeft u :=
  LocalInvariantGraph.hasFDerivAt_iteratedFDeriv_of_hasDerivAt
    (r - 1) ζ data.value u (data.derivative u)

/-- Scalar top-jet data yields a holonomic top section by embedding the scalar value
field pointwise, with continuity and the predecessor Taylor derivative equation. -/
def ScalarTopJetDerivativeData.toHolonomicTopSectionData
    {ζ : ℝ → X} {r : ℕ}
    (data : ScalarTopJetDerivativeData ζ r) :
    HolonomicTopSectionData ζ r :=
  { value := fun u ↦ LocalInvariantGraph.topSectionValue (r - 1) (data.value u)
    continuous_value := LocalInvariantGraph.continuous_topSectionValue
      (r - 1) data.value data.continuous_value
    derivative := data.hasFDerivAt_section }

end LocalCutoff.GraphTransform

end
