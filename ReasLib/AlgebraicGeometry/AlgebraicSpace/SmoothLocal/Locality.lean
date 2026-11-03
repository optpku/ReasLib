/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Local
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Precoverage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SmoothLocal

/-!
# Smooth locality on source-and-target and source/target locality

A morphism property of algebraic spaces over a scheme `S` is smooth local on
source-and-target if and only if it is smooth local on the source, smooth local
on the target, and stable under postcomposition with smooth morphisms.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.IsSmoothLocalAtSourceAndTarget

variable {S : Scheme.{u}} {P : MorphismProperty (AlgebraicSpace S)}

end AlgebraicGeometry.AlgebraicSpace.IsSmoothLocalAtSourceAndTarget
