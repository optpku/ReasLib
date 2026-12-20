/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Module.Graded.Left
public import ReasLib.AlgebraicGeometry.GroupScheme.Action.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.ChangeOfRings.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Spec.GradedAction

/-!
# Equivariant affine tilde modules from integral gradings

This module constructs the extension-of-scalars linearization of an integer-graded module and
transports it to an equivariant quasi-coherent module on the associated affine scheme.
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry ChangeOfRings MonObj MonoidalLeftAction TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.GradedSpec

variable {A : Type u} [CommRing A] (𝒜 : ℤ → Submodule ℤ A) [GradedAlgebra 𝒜]

/-- The affine tilde quasicoherent module attached to a graded `A`-module. -/
abbrev affineTilde (M : GradedModule.Left.{0, u, u, 0} 𝒜 ℤ) :
    Scheme.QCoh (Spec (CommRingCat.of A)) :=
  ⟨tilde (@ModuleCat.of A _ M (Module.addCommMonoidToAddCommGroup A) inferInstance),
    inferInstance⟩

end AlgebraicGeometry.GradedSpec
