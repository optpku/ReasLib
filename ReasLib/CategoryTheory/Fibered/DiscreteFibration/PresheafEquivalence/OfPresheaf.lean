/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Fibered.InSets.Bicategory
public import ReasLib.CategoryTheory.Fibered.InSets.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.InSets.Hom.Equivalence
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.FullSubbicategory
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Elements
import Mathlib.Tactic.CrossRefAttribute

/-!
# Discrete Grothendieck construction

This leaf contains the construction from a set-valued presheaf to a category
fibred in sets, together with its fiberwise computation API.
-/

@[expose] public section

universe w u v uS vS

namespace CategoryTheory

open Opposite
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Sets

section OfPresheafImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

end Implementation

/- Axiom audit: object and map data are the explicit category-of-elements construction. Any
`sorryAx` dependency is confined to projection equality and functor laws. -/

end OfPresheafImplementation

/- Proof strategy: unfold the object projection of `ofPresheaf` and apply `ofFunctor.p`. -/

/- Proof strategy: unfold only the map projection of `ofPresheaf`; the private owner morphism is
built from `BasedFunctor.ofFunctor (CategoryOfElements.map α).op`. -/

/- Proof strategy: unfold the object projection of `ofPresheaf`, `ofFunctor`, and
`BasedCategory.ofFunctor`; the stored total category is definitionally `F.Elementsᵒᵖ`. -/

/- Proof strategy: evaluate `ofPresheaf.map.toFunctor α` on `x`. -/

/- Proof strategy: evaluate the congruence of `ofPresheaf.map.toFunctor α` on `φ`. -/

/-- Evaluate an object of the standard fiber of the discrete Grothendieck construction as an
element of the original presheaf. The fiber equality transports its stored element to the
displayed base object. -/
@[stacks 02Y2 "Grothendieck fiber evaluation",
  stacks 04SI "Grothendieck fiber evaluation"]
def ofPresheaf.fiberToValue (F : Cᵒᵖ ⥤ Type w) (U : C) :
    ((Functor.Elements.π F).leftOp).Fiber U → F.obj (op U) :=
  fun x => F.map (eqToHom (congrArg op x.2)) x.1.unop.2

/-- Regard an element of a presheaf value as the corresponding object in the standard fiber of
its discrete Grothendieck construction. -/
@[stacks 02Y2 "presheaf value as a Grothendieck fiber object",
  stacks 04SI "presheaf value as a Grothendieck fiber object"]
def ofPresheaf.valueToFiber (F : Cᵒᵖ ⥤ Type w) (U : C) :
    F.obj (op U) → ((Functor.Elements.π F).leftOp).Fiber U :=
  fun x => ⟨op (F.elementsMk (op U) x), rfl⟩

/- Proof strategy: destruct the fiber object, eliminate its equality to `U`, and apply
`Functor.Elements.ext`; the transported element then reduces by the identity-map law of `F`. -/

/- Proof strategy: unfold the two conversion functions; all stored equalities are reflexive and
the claim reduces to `F.map_id`. -/

/- Axiom audit: the forward and inverse functions of `ofPresheaf.fiberEquiv` are explicit and use
neither choice nor `sorryAx`. Its `sorryAx` dependency is confined to the two `Prop`-valued inverse
laws. -/

/- Proof strategy: unfold only the `toFun` projection of `ofPresheaf.fiberEquiv`. -/

/- Proof strategy: unfold only the `invFun` projection of `ofPresheaf.fiberEquiv`. -/

end FiberedCategoryOver.Sets

end CategoryTheory
