/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.CohStack
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Numerical
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.TensorPower
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
public import Mathlib.CategoryTheory.Subfunctor.Basic

/-! # Numerical loci of the Quot functor -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.DerivedCategory CategoryTheory.MonoidalCategory
open CategoryTheory.Limits Opposite

-- Local declaration justification (metaprogramming implementation): Exposed categorical data uses private concrete maps and named proof laws, which Lean's module visibility requires exporting internally.
set_option backward.privateInPublic true

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Quot

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.Quot
