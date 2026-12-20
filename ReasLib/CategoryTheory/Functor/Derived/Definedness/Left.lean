/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.Definedness.Domain
public import ReasLib.CategoryTheory.MorphismProperty.SaturatedMultiplicativeSystem
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Left-Derived Functors on Their Domain of Definition

This leaf packages raw pointwise left-derived values into a functor on the full subcategory where
they are defined.  Its construction is dual to `Definedness.Right` and remains independent of a
global pointwise derived functor.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Localization MorphismProperty ObjectProperty

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']
  (F : D ⥤ D') (S : MorphismProperty D)

namespace Functor.LeftDerived.Definedness

/-- the pointwise left-derived value of `F`, assembled into a functor on its full
domain of definition. -/
@[stacks 05SE]
noncomputable def functor : Domain F S ⥤ D' where
  obj X := CategoryTheory.Functor.LeftDerived.Value.obj F S X.obj
  map f := CategoryTheory.Functor.LeftDerived.Value.map F S f.hom
  map_id X := CategoryTheory.Functor.LeftDerived.Value.map_id F S X.obj
  map_comp f g := CategoryTheory.Functor.LeftDerived.Value.map_comp F S f.hom g.hom

namespace facIso

end facIso

namespace localizationFactorization

end localizationFactorization

end Functor.LeftDerived.Definedness

end CategoryTheory
