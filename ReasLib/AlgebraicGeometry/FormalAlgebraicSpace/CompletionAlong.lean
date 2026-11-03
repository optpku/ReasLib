/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Reduction
public import ReasLib.AlgebraicGeometry.Scheme.Reduction.Over
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Topology
public import Mathlib.Topology.Sets.Closeds
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Completion of formal algebraic spaces along closed subsets

Completion consists of sections whose reduced source maps into a prescribed
closed subset of the reduction. It commutes with inverse images under morphisms.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace TypeCat
open AlgebraicGeometry.AlgebraicSpace (Points ofOver ofOverMap)

noncomputable section

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

namespace Recompletion

variable {S : Scheme.{u}} {X : (Over S)ᵒᵖ ⥤ Type u}

variable {X' : (Over S)ᵒᵖ ⥤ Type u} 

end Recompletion

end AlgebraicGeometry.FormalAlgebraicSpace
