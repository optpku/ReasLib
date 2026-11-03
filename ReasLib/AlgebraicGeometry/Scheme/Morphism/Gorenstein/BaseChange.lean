/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Gorenstein.Locus
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Gorenstein
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocallyNoetherianFibers

/-!
# Base change of Gorenstein loci
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y Y' : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Hom.gorensteinAt

end AlgebraicGeometry.Scheme.Hom.gorensteinAt
