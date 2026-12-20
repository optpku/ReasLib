/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Basic
public import ReasLib.CategoryTheory.Functor.Derived.Definedness.Domain

@[expose] public section

/-!
# Essential-Constancy Domains for Pointwise Derived Functors

Stacks' source notion of a derived functor being defined retains an essentially constant
localization-indexed diagram.  This leaf packages that stronger predicate as an object property
and a full subcategory, and provides canonical inclusions into Mathlib's weaker pointwise-existence
domains.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open ObjectProperty

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']
  (F : D ⥤ D') (S : MorphismProperty D)

/-- The object property where the right-derived indexing diagram is essentially constant.  This
is stronger than `Functor.RightDerived.Definedness.property`, which records only pointwise existence. -/
@[stacks 05SC "essential-constancy domain of a right derived functor"]
abbrev Functor.RightDerived.DefinedAt.objects : ObjectProperty D :=
  fun X ↦ Functor.RightDerived.DefinedAt F S X

/-- The object property where the left-derived indexing diagram is essentially constant.  This is
stronger than `Functor.LeftDerived.Definedness.property`, which records only pointwise existence. -/
@[stacks 05SC "essential-constancy domain of a left derived functor"]
abbrev Functor.LeftDerived.DefinedAt.objects : ObjectProperty D :=
  fun X ↦ Functor.LeftDerived.DefinedAt F S X

/-- The full subcategory on which the right-derived indexing diagram is essentially constant. -/
@[stacks 05SC "essential-constancy subcategory for right derived values"]
abbrev Functor.RightDerived.DefinedAt.Domain :=
  (Functor.RightDerived.DefinedAt.objects F S).FullSubcategory

/-- The full subcategory on which the left-derived indexing diagram is essentially constant. -/
@[stacks 05SC "essential-constancy subcategory for left derived values"]
abbrev Functor.LeftDerived.DefinedAt.Domain :=
  (Functor.LeftDerived.DefinedAt.objects F S).FullSubcategory

/-- An object of the right essential-constancy subcategory automatically supplies the stronger
source-definedness instance. -/
instance Functor.RightDerived.DefinedAt.Domain.definedAt
    (X : Functor.RightDerived.DefinedAt.Domain F S) :
    Functor.RightDerived.DefinedAt F S X.obj := X.property

/-- An object of the left essential-constancy subcategory automatically supplies the stronger
source-definedness instance. -/
instance Functor.LeftDerived.DefinedAt.Domain.definedAt
    (X : Functor.LeftDerived.DefinedAt.Domain F S) :
    Functor.LeftDerived.DefinedAt F S X.obj := X.property

namespace Functor.RightDerived.DefinedAt.Domain.toPointwise

end Functor.RightDerived.DefinedAt.Domain.toPointwise

namespace Functor.LeftDerived.DefinedAt.Domain.toPointwise

end Functor.LeftDerived.DefinedAt.Domain.toPointwise

end CategoryTheory
