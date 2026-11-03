/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.HomPresheaf.Isom
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.YonedaEvaluation.Slice
public import ReasLib.CategoryTheory.Fibered.Inertia.DiagonalComparison.RelativeDiagonal.Construction
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Pair
public import ReasLib.CategoryTheory.Fibered.Setoids.Bicategory
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The isomorphism two-fibre product

For two objects `x y : X.p.Fiber U`, the source two-fibre product of Stacks Project,
Lemma 8.2.5 is the based pseudo-pullback of the relative diagonal by the pair of Yoneda maps. Its
second projection lands in `Over U`. This file also exposes the equivalent discrete Grothendieck
model of `Isom(x, y)`, which is the computationally useful canonical representative.

An ordinary categorical pullback of total categories would also admit isomorphisms covering
nonidentity base isomorphisms. The nested based pseudo-pullback below instead records the common
base and hence models the source's vertical comparison isomorphisms.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Opposite

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.TwoFibreProduct.Isomorphism

variable (X : FiberedCategoryOver C) {U : C} (x y : X.p.Fiber U)

namespace yonedaCartesianMap

end yonedaCartesianMap

namespace sourceSetoids

end sourceSetoids

namespace presheafULift

/- Data audit: `toPresheaf` stores `fiberObjectPresheaf` as its object map, so the displayed target
is definitionally the endpoint of the generic Grothendieck comparison. No equality transport is
part of this isomorphism's morphism data. -/

namespace fiberObjectIso.hom

end fiberObjectIso.hom

namespace fiberObjectIso.inv

end fiberObjectIso.inv

end presheafULift

namespace presheafIso.hom

end presheafIso.hom

namespace presheafIso.inv

end presheafIso.inv

end FiberedCategoryOver.TwoFibreProduct.Isomorphism

end CategoryTheory
