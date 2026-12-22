/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.MorphismProperty.Local
public import Mathlib.CategoryTheory.Sites.JointlySurjective
public import Mathlib.CategoryTheory.Sites.MorphismProperty
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocallyOfFinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Syntomic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sites.FpqcPrecoverage

/-!
# Étale-smooth locality on source-and-target

A morphism property of algebraic spaces over a scheme `S` is étale-smooth local
on source-and-target when it is stable under étale precomposition and smooth
base change, and can be checked on pointwise commutative squares with a smooth
right vertical arrow and étale comparison into the fibre product.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace

/-- The comparison morphism `U ⟶ X ×_Y V` induced by a commutative square over
`f` with top arrow `h` and vertical arrows `a`, `b`. -/
def etaleSmoothSquareLift {S : Scheme.{u}} {X Y U V : AlgebraicSpace S}
    {f : X ⟶ Y} {a : U ⟶ X} {b : V ⟶ Y} {h : U ⟶ V}
    (sq : CommSq h a b f) : U ⟶ pullback f b :=
  pullback.lift a h sq.w.symm

namespace existsEtaleSmoothSquareAt

end existsEtaleSmoothSquareAt

namespace IsEtaleSmoothLocalAtSourceAndTarget

variable {S : Scheme.{u}} (P : MorphismProperty (AlgebraicSpace S))

end IsEtaleSmoothLocalAtSourceAndTarget

end AlgebraicGeometry.AlgebraicSpace

