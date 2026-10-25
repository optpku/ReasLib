/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic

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
