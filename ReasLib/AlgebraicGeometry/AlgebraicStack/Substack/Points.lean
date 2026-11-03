/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Substack
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.ClosedImmersion
public import Mathlib.Topology.Sets.Closeds

/-!
# Closed substacks with prescribed points

Closed replete object properties determine literal restricted algebraic stacks.
Their inclusions define the underlying subsets of the ambient point space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Groupoids.Hom
open FiberedCategoryOver.Groupoids (toFunctor)
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}

namespace Substack

end Substack

variable {X : GroupoidsOver S} 

namespace ClosedSubstackStructure

end ClosedSubstackStructure

end AlgebraicGeometry.AlgebraicStack
