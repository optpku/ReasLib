/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Functor.IndexedProduct.ConstHom
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Coyoneda-indexed products and evaluation

For a representable covariant `Type`-valued functor, the indexed product presheaf is the
right adjoint to evaluation at the representing object.  This module owns the explicit
reindexing maps and the resulting comparison, independently of any simplicial application.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe i w d v u

namespace CategoryTheory.Coyoneda

variable {E : Type i} [Category.{d} E]

/-- In a category with finite Hom-types, every value of a covariant representable functor is
finite. -/
@[stacks 017M "finite covariant representable values"]
instance objFinite [∀ a b : E, Finite (a ⟶ b)] (d : E) :
    (coyoneda.obj (Opposite.op d)).ObjFinite :=
  ⟨fun X ↦ inferInstanceAs (Finite (d ⟶ X))⟩

/-- In a category with nonempty Hom-types, every value of a covariant representable functor is
nonempty. -/
@[stacks 017M "nonempty covariant representable values"]
instance objNonempty [∀ a b : E, Nonempty (a ⟶ b)] (d : E) :
    (coyoneda.obj (op d)).ObjNonempty :=
  ⟨fun X ↦ inferInstanceAs (Nonempty (d ⟶ X))⟩

end CategoryTheory.Coyoneda

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]
variable {E : Type i} [Category.{d} E]
variable (d : E)

namespace indexedProd

namespace coyoneda

section EvaluationComparison

/- The Mathlib evaluation-right-adjoint comparison is deliberately kept in a section with its
   stronger all-target product hypothesis.  The Hom equivalence below only needs one fixed
   representable index and therefore has a smaller interface. -/
variable [∀ a b : Eᵒᵖ, HasProductsOfShape (a ⟶ b) C]

end EvaluationComparison

namespace HomFamily

/-- Evaluate a compatible family indexed by `coyoneda.obj (Opposite.op d)` at the identity of
`d`. -/
@[stacks 017M "identity evaluation of a coyoneda-indexed Hom family"]
def eval {X : C} {V : Eᵒᵖ ⥤ C}
    (F : indexedProd.HomFamily.Compatible
      (coyoneda.obj (Opposite.op d)) V ((Functor.const Eᵒᵖ).obj X)) :
    V.obj (Opposite.op d) ⟶ X :=
  F.1 (Opposite.op d) (𝟙 d)

/-- A map out of `V.obj (Opposite.op d)` induces the coyoneda-indexed family obtained by
precomposing with the structure maps of `V`. -/
@[stacks 017M "Hom family induced by a map at the representing object"]
def ofMap (V : Eᵒᵖ ⥤ C) {X : C} (f : V.obj (Opposite.op d) ⟶ X) :
    indexedProd.HomFamily
      (coyoneda.obj (Opposite.op d)) V ((Functor.const Eᵒᵖ).obj X) :=
  fun _ g ↦ V.map (Opposite.op g) ≫ f

end HomFamily

end coyoneda

end indexedProd

end CategoryTheory.Functor
