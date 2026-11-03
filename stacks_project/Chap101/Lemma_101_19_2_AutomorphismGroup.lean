/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.AutomorphismGroup

/-!
# Automorphism group algebraic spaces of field-valued points

The field-valued automorphism constructions and their ground-field-invariant
properties are provided by the shared mathematical owner.
-/

open CategoryTheory AlgebraicGeometry
open Bicategory FiberedCategoryOver.Groupoids CategoryTheory.Limits
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

#check (AlgebraicGeometry.AlgebraicStack.IsInvariantUnderGroundFieldExtension :
    ∀ {S : Scheme.{u}} (P : MorphismProperty (AlgebraicSpace S)), Prop)

#check (AlgebraicGeometry.AlgebraicStack.IsInvariantUnderGroundFieldExtension.iff :
    ∀ {S : Scheme.{u}}
    {P : MorphismProperty (AlgebraicSpace S)}
    [IsInvariantUnderGroundFieldExtension P] {k K : Type u} [Field k]
    [Field K] [Algebra k K] {σk : Spec (.of k) ⟶ S}
    {σK : Spec (.of K) ⟶ S} (hσ : FieldExtension.specMap k K ≫ σk = σK)
    {X XK : AlgebraicSpace S} {f : X ⟶ AlgebraicSpace.ofOver (Over.mk σk)}
    {g : XK ⟶ AlgebraicSpace.ofOver (Over.mk σK)} {h : XK ⟶ X}
    (sq : IsPullback g h
      (AlgebraicSpace.ofOverHomMk (FieldExtension.specMap k K) hσ) f),
    P f ↔ P g)

end AlgebraicGeometry.AlgebraicStack
