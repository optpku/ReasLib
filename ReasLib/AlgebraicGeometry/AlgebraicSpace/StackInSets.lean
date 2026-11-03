/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism
public import ReasLib.CategoryTheory.Category.ULift
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Composition
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Cartesian
public import ReasLib.CategoryTheory.Fibered.Stack.CategoryOfElements.Forward
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Hom.Equivalence

/-!
# Stacks in sets of algebraic spaces and their universe alignment

The fppf sheaf of points of an algebraic space determines a stack in sets over the scheme
base. Morphisms of algebraic spaces induce cartesian morphisms between these stacks.
Bundled two-universe lifts align their total categories with stacks in groupoids, with
explicit upward and downward comparisons and induced morphisms between the lifted stacks.
-/

@[expose] public section

-- Local declaration justification (metaprogramming implementation): exposed data definitions
-- must reference their private projection laws under Lean's module visibility rules.
set_option backward.privateInPublic true

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.CategoryOfElements Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace stackInSets

end stackInSets

namespace stackInSetsULift

end stackInSetsULift

end AlgebraicGeometry.AlgebraicSpace
