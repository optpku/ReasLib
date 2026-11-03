/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Reduction
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Integral
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Sober

/-!
# Integral closed substacks and irreducible closed subsets

Integral closed substacks are closed replete object properties with integral
restricted stacks. Support and reduced induced structure give inverse maps
between these substacks and irreducible closed subsets of the point space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} {X : GroupoidsOver S} 

namespace ClosedSubstackStructure

end ClosedSubstackStructure

namespace IntegralClosedSubstacks



end IntegralClosedSubstacks

end AlgebraicGeometry.AlgebraicStack
