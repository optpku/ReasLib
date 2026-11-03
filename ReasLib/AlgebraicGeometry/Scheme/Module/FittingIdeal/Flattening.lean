/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Closure
public import ReasLib.AlgebraicGeometry.Scheme.Module.FittingIdeal.Blowup
public import ReasLib.AlgebraicGeometry.Scheme.Module.FittingIdeal.FinitePresentation

/-!
# Flattening by a Fitting-ideal blowup

Blowing up the Fitting ideal of a finitely presented module sheaf that has constant rank on a
scheme-theoretically dense open produces a locally free strict transform. The canonical kernel
of the pullback-to-strict-transform quotient records the remaining finite-presentation,
vanishing, perfectness, and Tor-dimension properties.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.fittingIdealSheaf.Flattening

/-- The kernel of the canonical quotient from the pullback of a module sheaf to its strict
transform under the blowup of a Fitting ideal. -/
noncomputable abbrev strictTransformKernel
    {X X' : Scheme.{u}} (b : X' ⟶ X) (ℱ : X.Modules) (r : ℕ) :
    (strictTransformAmbient b (𝟙 X)).Modules :=
  kernel (strictTransformπ b ((Scheme.fittingIdealSheaf ℱ r).comap b) (𝟙 X) ℱ)

end AlgebraicGeometry.Scheme.fittingIdealSheaf.Flattening
