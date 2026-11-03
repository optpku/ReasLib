/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.BaseChange
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.BoundedBelow
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward.BoundedBelow
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition.BoundedBelow.Square.Exact
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded-below flat base change on ringed spaces

For a commutative square whose horizontal morphisms are flat, the underived module base-change
transformation induces a canonical natural transformation
`pullback g Rf_* ⟶ R(f')_* (g')^*` on bounded-below derived categories.  The construction is the
generic bounded-below right-derived square map; the geometric file only supplies its four
functors and the underived mate.
-/

@[expose] public section

open AlgebraicGeometry.RingedSpace.Hom

open CategoryTheory
open CategoryTheory.Functor.RightDerived.Composition.BoundedBelow.Square
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom.BoundedBaseChange

-- Use the proved injective derivability structure for the module categories, including the
-- exact pullback functors, rather than the deferred generic exact-functor existence instance.
attribute [local instance 2000] Functor.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor

variable {X X' S S' : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.Hom.BoundedBaseChange
