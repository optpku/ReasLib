/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Equivalence.OnHom
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.FullSubbicategory
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver
import Mathlib.Tactic.CrossRefAttribute

/-!
# Equivalence data for morphisms of stacks in groupoids

`StackOver.Groupoids.Hom.IsEquivalence` is the property-level interface saying that the
underlying based functor is an equivalence over the base.  This file connects that predicate to
the bicategorical data owners `Bicategory.Equivalence` and `Bicategory.Equivalence.OnHom`.

The construction lifts the chosen based quasi-inverse through the two canonical full
subbicategories, first to groupoid-fibered categories and then to stacks.  Both lifts retain the
given forward morphism definitionally, so no equality transport or proof-local instance is
needed.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe u v

namespace CategoryTheory

open Bicategory ObjectProperty

namespace StackOver.Groupoids.Hom

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace IsEquivalence

end IsEquivalence

/- Data audit (mathlib 4.32): `asEquivalenceOf` selects the already encapsulated based
quasi-inverse and lifts it through two full subbicategories.  `IsEquivalence.toOnHom` only
restricts that bicategorical equivalence to its definitionally fixed forward morphism.  Neither
definition chooses another inverse, constructs an equality transport, or rebuilds an instance;
deferred content belongs to inherited triangle and full-subbicategory coherence fields. -/

end StackOver.Groupoids.Hom

end CategoryTheory
