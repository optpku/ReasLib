/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.Map
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Galois
public import ReasLib.CategoryTheory.Galois.Equivalence
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.FintypeCat

@[expose] public section

open CategoryTheory
open CategoryTheory.PreGaloisCategory
open AlgebraicGeometry
open scoped FintypeCatDiscrete

universe u

namespace AlgebraicGeometry.Scheme.GeometricPoint

variable {X Y : Scheme.{u}}

end AlgebraicGeometry.Scheme.GeometricPoint
