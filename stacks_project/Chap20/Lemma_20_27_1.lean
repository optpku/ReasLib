/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Triangulated
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped RingedSpace.Hom RingedSpaceDerivedPullback

universe u

namespace AlgebraicGeometry.RingedSpace

/- Lemma 20.27.1
The construction above is independent of choices and defines an exact functor of
triangulated categories `L(f)^* : DerivedCategory (Modules Y) ⥤ DerivedCategory (Modules X)`.
Choice independence is through the canonical left-derived universal property and
computation on K-flat models, up to canonical isomorphism. -/

variable {X Y : AlgebraicGeometry.RingedSpace.{u}} (f : X ⟶ Y)

end AlgebraicGeometry.RingedSpace
