/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation

/-!
# Kernel pairs of algebraic space atlases

This module records the represented kernel pair `R = U ×_F U` of a relatively
representable morphism from a scheme to an algebraic space, as a pre-relation on
`U` over `S`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The represented kernel pair `R = U ×_F U` of a relatively representable morphism
`f : U ⟶ F` from a scheme to an algebraic space, as a pre-relation on `U` over `S`. -/
def kernelPair {S : Scheme.{u}} {F : AlgebraicSpace S} {U : Over S}
    (f : yoneda.obj U ⟶ F.functorOfPoints) (hf : yoneda.relativelyRepresentable f) :
    Scheme.PreRelation U :=
  Scheme.PreRelation.ofHom (prod.lift (hf.fst' f) (hf.snd f))

end AlgebraicGeometry.AlgebraicSpace
