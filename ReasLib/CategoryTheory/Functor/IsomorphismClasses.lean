/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Tactic.CrossRefAttribute

/-!
# Functors out of isomorphism classes

This module contains the canonical map induced by a functor from object
isomorphism classes into a discrete target category.
-/

@[expose] public section

universe w uD vD uE vE uK vK

namespace CategoryTheory.Functor

variable {D : Type uD} [Category.{vD} D]
variable {E : Type uE} [Category.{vE} E]

/-- The map on object isomorphism classes induced by a functor. Unlike
`isomorphismClasses.map`, this function allows the source and target categories to have unrelated
object and morphism universes. -/
@[stacks 02Y9 "universe-polymorphic action on object isomorphism classes",
  stacks 0CKJ "universe-polymorphic action on object isomorphism classes"]
def isoClassesMap (G : D ⥤ E) :
    isomorphismClasses.obj (Cat.of D) →
      isomorphismClasses.obj (Cat.of E) :=
  Quotient.map G.obj fun _ _ ⟨e⟩ ↦ ⟨G.mapIso e⟩

/- Axiom audit: both the quotient function and its `mapIso` well-definedness witness are explicit;
the data owner does not use `sorryAx`. -/

namespace isoClassesMap

/-- The map on isomorphism classes after lifting both sides into a common ambient universe. The
extra universe parameter lets several maps be lifted into one common universe before composing. -/
@[stacks 02Y9 "ambient-universe action on object isomorphism classes",
  stacks 0CKJ "ambient-universe action on object isomorphism classes"]
def ulift (G : D ⥤ E) :
    ULift.{max w uD uE} (isomorphismClasses.obj (Cat.of D)) →
      ULift.{max w uD uE} (isomorphismClasses.obj (Cat.of E)) :=
  fun x ↦ ULift.up (G.isoClassesMap x.down)

end isoClassesMap

/-- The canonical map from source-object isomorphism classes to target objects, when the target
category is discrete. For a groupoid source this is the induced map on `π₀`. -/
@[stacks 02Y2 "isomorphism classes into a discrete category",
  stacks 04SI "isomorphism classes into a discrete category"]
def isoClassesToObj (G : D ⥤ E) [IsDiscrete E] :
    isomorphismClasses.obj (Cat.of D) → E :=
  Quotient.lift G.obj fun _ _ ⟨e⟩ ↦
    obj_ext_of_isDiscrete (G.mapIso e).hom

/- Proof strategy: unfold `isoClassesToObj`; the computation rule for `Quotient.lift` evaluates it
on `Quotient.mk'' x` to `G.obj x`. -/

/-- The canonical map to a discrete target after placing both its source classes and target
objects in a common ambient universe. The extra universe parameter allows this map to compose
with other lifted maps without fixing a minimal universe. -/
@[stacks 02Y2 "ambient-universe discrete-target class map",
  stacks 04SI "ambient-universe discrete-target class map"]
def isoClassesToObj.ulift (G : D ⥤ E) [IsDiscrete E] :
    ULift.{max w uD uE} (isomorphismClasses.obj (Cat.of D)) →
      ULift.{max w uD uE} E :=
  fun x ↦ ULift.up (G.isoClassesToObj x.down)

namespace IsEquivalence

/- Axiom audit: `toFun` is the canonical quotient map and `invFun` uses the named mathlib
quasi-inverse. Only the two Prop-valued inverse laws remain deferred. -/

/- Proof strategy: apply `isoClassesToObj.mk` to `G`. -/

/- Proof strategy: unfold the inverse function of the explicit equivalence. -/

end IsEquivalence

/- Proof strategy: take the bijectivity of `Functor.IsEquivalence.isoClassesEquiv G`. -/

end CategoryTheory.Functor

namespace CategoryTheory.Equivalence

variable {D : Type uD} [Category.{vD} D]
variable {E : Type uE} [Category.{vE} E]

/- Axiom audit: both functions use the explicit functor and inverse stored in `e`; only the
Prop-valued inverse laws are deferred. -/

/- Proof strategy: apply `isoClassesToObj.mk` to `e.functor`. -/

/- Proof strategy: unfold the inverse function of the explicit equivalence. -/

end CategoryTheory.Equivalence
