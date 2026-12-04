/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Critical points of differentiable maps

A critical point of a map between normed spaces is a point where the map
is differentiable and its Fréchet derivative is zero. The equivalent
`HasFDerivAt` formulation certifies the zero continuous linear map as the
derivative.
-/

@[expose] public section

namespace ReasLib

/-- A critical point is a point of differentiability where the Fréchet derivative vanishes. -/
def IsCriticalPoint (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f : E → F) (x : E) : Prop :=
  DifferentiableAt 𝕜 f x ∧ fderiv 𝕜 f x = 0

/-- Being a critical point is equivalent to differentiability and a zero Fréchet derivative. -/
theorem isCriticalPoint_iff (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f : E → F) (x : E) :
    IsCriticalPoint 𝕜 f x ↔ DifferentiableAt 𝕜 f x ∧ fderiv 𝕜 f x = 0 :=
  Iff.rfl

end ReasLib

end
