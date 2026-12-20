/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Quotient
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Functors mapping relations on morphisms

This file records the reusable condition that a functor maps one relation on hom-sets into
another.  It is the relation-level analogue of `MorphismProperty.IsMappedBy`.
-/

@[expose] public section

universe uC vC uD vD uE vE

namespace CategoryTheory.HomRel

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {E : Type uE} [Category.{vE} E]

/-- A functor maps `r` into `s` when it sends every pair of `r`-related morphisms to a pair of
`s`-related morphisms. -/
@[stacks 019N "functors mapping relations on morphisms"]
class IsMappedBy (r : HomRel C) (F : C ⥤ D) (s : HomRel D) : Prop where
  /-- Related morphisms have related images. -/
  map_rel {X Y : C} {f g : X ⟶ Y} : r f g → s (F.map f) (F.map g)

/-- An endofunctor preserves a relation on morphisms when it maps that relation into itself. -/
@[stacks 019N "endofunctors preserving a relation on morphisms"]
abbrev IsPreservedBy (r : HomRel C) (F : C ⥤ C) : Prop :=
  IsMappedBy r F r

namespace IsMappedBy

end IsMappedBy

namespace IsPreservedBy

end IsPreservedBy

namespace quotientFunctor

end quotientFunctor

namespace quotientFunctor

end quotientFunctor

end CategoryTheory.HomRel
