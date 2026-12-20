/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Composition

@[expose] public section

/-!
# Functors Preserving Morphism Properties

This leaf records the reusable relation saying that a functor maps one
morphism property into another. The same-property specialization is the
standard preservation condition for an endofunctor.
-/

open CategoryTheory

universe uC vC uD vD uE vE

namespace CategoryTheory.MorphismProperty

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {E : Type uE} [Category.{vE} E]

/-- A functor maps `W` into `W'` when every morphism satisfying `W` has image
satisfying `W'`. The field is phrased using `inverseImage`, matching the
order-theoretic API for `MorphismProperty`. -/
class IsMappedBy (W : MorphismProperty C) (F : C ⥤ D)
    (W' : MorphismProperty D) : Prop where
  /-- The source property is contained in the inverse image of the target
  property. -/
  map_mem : W ≤ W'.inverseImage F

/-- An endofunctor preserves a morphism property when it maps that property
into itself. -/
abbrev IsPreservedBy (W : MorphismProperty C) (F : C ⥤ C) : Prop :=
  W.IsMappedBy F W

namespace IsMappedBy

end IsMappedBy

namespace IsPreservedBy

end IsPreservedBy

end CategoryTheory.MorphismProperty
