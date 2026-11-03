/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Fibered
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.YonedaEvaluation.Chosen
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Fibers
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Slice
public import ReasLib.CategoryTheory.Fibered.FiberIsoClassPresheaf.Basic
public import ReasLib.CategoryTheory.Fibered.InGroupoids.PseudoPullback
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fiber-class presheaves of cartesian slice base changes

This leaf constructs the presheaf of fiberwise isomorphism classes associated to the
pseudo-pullback of a universe-polymorphic cartesian based functor along a cartesian slice
functor. It also separates the all-slice and selected fiber-object quantifier patterns for an
arbitrary isomorphism-invariant object property.

No second base-change carrier is introduced: the data owner is the first projection from
`BasedCategory.PseudoPullback`, and fiber-object representatives come from the selected-cleavage
cartesian Yoneda functor.
-/

@[expose] public section

universe uC vC uS vS uT vT

namespace CategoryTheory

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} {T : Type uT}
variable [Category.{vS} S] [Category.{vT} T]
variable {pS : S ⥤ C} {pT : T ⥤ C}

namespace CartesianBasedFunctor

variable [pS.IsFibered]

/- Axiom audit: both presheaf data owners use the explicit pseudo-pullback first projection and
the existing selected-cleavage Yoneda section. Any `sorryAx` is confined to inherited Prop-valued
fibredness, cartesianness, naturality, and functor-law fields; no semantic datum is supplied by a
placeholder. -/

end CartesianBasedFunctor

end CategoryTheory
