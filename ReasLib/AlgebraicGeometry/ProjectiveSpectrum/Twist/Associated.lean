/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.Functorial
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.Tensor
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.BasicOpen
import Mathlib.Tactic.CrossRefAttribute

/-!
# Canonical tensor-twist morphisms for associated sheaves

This file constructs the canonical morphism from the tensor twist of an associated sheaf to the
associated sheaf of the shifted graded module. Its construction is independent of the formula
on standard opens; that geometric refinement belongs to the downstream shift-comparison API.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Proj.AssociatedModule.ShiftComparison

open GradedModule.TensorProduct

variable {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M]
variable (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]
variable (ℳ : ℤ → Submodule ℤ M) [SetLike.GradedSMul 𝒜 ℳ]
variable [DirectSum.Decomposition ℳ]

end AlgebraicGeometry.Proj.AssociatedModule.ShiftComparison

end
