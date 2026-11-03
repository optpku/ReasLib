/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Action.Trivial
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Action
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Functoriality
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.StructureMap
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Restriction.Comparison
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.GerbeMorphism

/-!
# Gerbe morphisms of quotient stacks

The morphism of quotient stacks induced by a groupoid morphism is a gerbe when
the object map and the comparison to the restricted arrow space are locally
surjective for the fppf topology.
The quotient stack of the trivial action on the base is a gerbe over that base.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.GroupAlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

namespace Hom

end Hom

end AlgebraicGeometry.GroupoidAlgebraicSpace
