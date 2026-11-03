/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.Equivalence
public import ReasLib.CategoryTheory.Fibered.FiberIsoClassPresheaf.Basic
public import ReasLib.CategoryTheory.Fibered.Setoids.ToSetoidsFiber

/-!
# Associated categories fibred in sets

This leaf realizes the fiberwise isomorphism-class presheaf as a category
fibred in sets and exposes its choice-free fiber equivalences.
-/

@[expose] public section

universe u v uS vS

namespace CategoryTheory

open Opposite
open CategoryOfElements
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Setoids

/- Proof strategy: unfold `associatedSets` and use `FiberedCategoryOver.Sets.ofFunctor.p`. -/

/- Proof strategy: unfold `associatedSets` and apply `FiberedCategoryOver.Sets.ofPresheaf.obj.total`.
This exposes the canonical category-of-elements carrier without unfolding the full-subcategory
implementation of categories fibred in sets. -/

/- Axiom audit: the forward and inverse functions are the explicit functions of
`ofPresheaf.fiberEquiv`. Any `sorryAx` dependency is confined to their Prop-valued inverse-law
fields. No representative of a quotient class is chosen. -/

/- Proof strategy: unfold `associatedSets.fiberEquiv` and apply
`FiberedCategoryOver.Sets.ofPresheaf.fiberEquiv.apply`. -/

/- Proof strategy: unfold `associatedSets.fiberEquiv` and apply
`FiberedCategoryOver.Sets.ofPresheaf.fiberEquiv.symm_apply`. -/

/- Axiom audit: this is the explicit discrete Grothendieck comparison for the concrete
presheaf `Functor.fiberIsoClassPresheaf Z.p`; its non-`Prop` components are the
fiber-value maps. -/

/- Proof strategy: apply `PresheafEquivalence.toObjIso.hom.app` to the fiberwise
isomorphism-class presheaf. -/

/- Proof strategy: apply `PresheafEquivalence.toObjIso.inv.app` to the fiberwise
isomorphism-class presheaf. -/

/- Proof strategy: specialize `FiberedCategoryOver.Sets.ofPresheaf.fiberEquiv.naturality` to
`Functor.fiberIsoClassPresheaf Z.p`, using the definition of `associatedSets` and
`FiberedCategoryOver.Sets.toPresheaf.obj` on the left. -/

end FiberedCategoryOver.Setoids

end CategoryTheory
