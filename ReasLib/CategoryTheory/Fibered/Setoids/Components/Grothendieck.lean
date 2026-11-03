/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.OfPresheaf
public import ReasLib.CategoryTheory.Fibered.Setoids.AssociatedSets.Basic
public import ReasLib.CategoryTheory.Fibered.Setoids.Components.Presheaf

/-!
# The fibrewise-components Grothendieck construction

Applying the discrete Grothendieck construction to the presheaf of fibrewise isomorphism classes
gives a pseudofunctor to categories fibred in sets and an ordinary functor from the homotopy
`1`-category. This file owns the construction and its concrete object and morphism API.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Opposite
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Setoids

/- Data and axiom audit (mathlib 4.32): `componentsMap` delegates its component functions to
`BasedFunctor.fiberIsoClassMap`, so no representatives of isomorphism classes are selected here.
`components.mapHom` then applies the explicit category-of-elements map to that transformation.
Their `sorryAx` dependencies are inherited from deferred naturality and based-functor laws. The
two ordinary functors have explicit object and map actions through `ConnectedComponents.liftFunctor`;
remaining `sorryAx` dependencies belong to functor laws and locally-discrete transport, not to
hidden object or morphism payload. -/

end FiberedCategoryOver.Setoids

end CategoryTheory
