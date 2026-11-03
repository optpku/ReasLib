/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SmoothLocal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Precoverage
public import Mathlib.CategoryTheory.Sites.Hypercover.Zero

/-!
# Characterizations of smooth locality on source-and-target

A morphism property of algebraic spaces that is smooth local on
source-and-target may be checked on a surjective-left smooth square, on every
smooth comparison into a smooth base change, or on smooth source and target
covers.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace.IsSmoothLocalAtSourceAndTarget

variable {S : Scheme.{u}} (P : MorphismProperty (AlgebraicSpace S))

end AlgebraicGeometry.AlgebraicSpace.IsSmoothLocalAtSourceAndTarget
