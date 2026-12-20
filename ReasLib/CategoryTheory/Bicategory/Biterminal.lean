/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.PUnit
public import ReasLib.CategoryTheory.Bicategory.Equivalence.ObjectProperty

/-!
# Biterminal objects in bicategories

An object `x` is biterminal if, for every object `y`, the hom-category `y ⟶ x` is
equivalent to the terminal category `Discrete PUnit`. The module defines this condition
as an object property and provides instances expressing that there is a `1`-morphism from
every `y` to `x` and a unique `2`-morphism between any two such `1`-morphisms.

For a `(2,1)`-category, this recovers the notion of final object in the
[Stacks Project, 2-fibre products](https://stacks.math.columbia.edu/tag/003P).
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open scoped Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-
The invariant bicategorical formulation is that every hom-category into the biterminal object is
equivalent to the terminal category. Merely asking that such a hom-category have a terminal
object would be too weak in an arbitrary bicategory: it would not rule out other objects or
noninvertible `2`-morphisms. The equivalence-to-`PUnit` owner is the standard bicategorical
notion and, by `CategoryTheory.equiv_punit_iff_unique`, is exactly contractibility.

Some presentations state the definition only for a strict `(2,1)`-category. Neither strictness nor
local groupoidality is needed by the invariant owner below. On a `(2,1)`-category it specializes
to that formulation, since its unique comparison `2`-morphism is automatically invertible.
-/

/-- Definition 4.31.1 (Stacks 003P): an object `x` is biterminal if every hom-category `y ⟶ x`
is equivalent to the terminal category `Discrete PUnit`. -/
@[stacks 003P "biterminal object via contractible hom-categories"]
class Bicategory.IsBiterminal (x : B) : Prop where
  /-- The hom-category from any object to `x` is equivalent to the terminal category. -/
  homEquiv (y : B) : Nonempty ((y ⟶ x) ≌ Discrete PUnit.{v + 1})

/-- Biterminal objects as an object property on an arbitrary bicategory. -/
abbrev Bicategory.isBiterminal : ObjectProperty B :=
  fun x ↦ Bicategory.IsBiterminal x

namespace Bicategory.IsBiterminal

/-- There exists a `1`-morphism from every object to a biterminal object. -/
instance nonemptyHom {x y : B} [IsBiterminal x] : Nonempty (y ⟶ x) :=
  ((equiv_punit_iff_unique (C := y ⟶ x)).mp (IsBiterminal.homEquiv y)).1

/-- Between two `1`-morphisms into a biterminal object there is a unique
`2`-morphism. -/
noncomputable instance homUnique {x y : B} [IsBiterminal x] (f g : y ⟶ x) : Unique (f ⟶ g) :=
  Classical.choice (((equiv_punit_iff_unique (C := y ⟶ x)).mp
    (IsBiterminal.homEquiv y)).2 f g)

end Bicategory.IsBiterminal

namespace Bicategory

/- Proof strategy: apply `CategoryTheory.equiv_punit_iff_unique` pointwise, then use
`unique_iff_subsingleton_and_nonempty` to express each unique `2`-morphism as the source
existence-and-uniqueness pair. -/

end Bicategory

end CategoryTheory
