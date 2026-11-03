/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Map
public import ReasLib.Algebra.Homology.HomotopyCategory.Naturality
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Naturality

@[expose] public section

/-!
# Naturality of the bounded-above homotopy functor

Natural transformations and natural isomorphisms of additive functors restrict to the
bounded-above homotopy categories. The construction is the specialization of the neutral
full-subcategory restriction API.
-/

open CategoryTheory
open ComplexShape

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.Homotopy.Minus

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D]
  {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]

end CategoryTheory.Functor.Homotopy.Minus
