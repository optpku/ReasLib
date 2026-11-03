/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.MorphismProperty.Local
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSmoothLocal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtalePrecoverage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocalAtTarget.BaseChange

/-!
# Étale-smooth locality implications

A morphism property of algebraic spaces that is étale-smooth local on
source-and-target is étale local on the source, smooth local on the target,
stable under postcomposition with étale morphisms, and descends along étale
postcomposition.

Conversely, étale locality on the source and smooth locality on the target,
together with stability under postcomposition with open immersions, imply
étale-smooth locality on source-and-target.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.IsEtaleSmoothLocalAtSourceAndTarget

variable {S : Scheme.{u}} {P : MorphismProperty (AlgebraicSpace S)}

end AlgebraicGeometry.AlgebraicSpace.IsEtaleSmoothLocalAtSourceAndTarget
