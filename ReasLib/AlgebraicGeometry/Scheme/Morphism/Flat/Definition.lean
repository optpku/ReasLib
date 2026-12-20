/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Flat morphisms of schemes

A morphism of schemes is flat if, at each point of the source, the local ring of
the source is a flat module over the local ring at its image via the induced
map on stalks. The predicate `AlgebraicGeometry.isFlatMorphism` is defined
using Mathlib's `Flat` predicate.
-/

universe u

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry

/-- A scheme morphism is flat when its canonical flatness predicate holds. -/
def isFlatMorphism {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop := Flat f

end AlgebraicGeometry
