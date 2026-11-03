/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening.UniversalFirstOrder

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Thickening

#check (IsUniversalFirstOrder :
  {X : Scheme.{u}} → Thickening.Over X → Prop)

#check (IsUniversalFirstOrder.existsUniqueLift :
  ∀ {X : Scheme.{u}} {T : Thickening.Over X} [IsUniversalFirstOrder T]
    (U : Thickening.Over X)
    [IsFirstOrderThickening ((CategoryTheory.Over.forget X).map U.hom)]
    (a : U.left ⟶ T.left), ∃! g : U ⟶ T, g.left = a)

#check (IsUniversalFirstOrder.instIsFirstOrderThickening :
  ∀ {X : Scheme.{u}} (T : Thickening.Over X) [IsUniversalFirstOrder T],
    IsFirstOrderThickening ((CategoryTheory.Over.forget X).map T.hom))

#check (IsUniversalFirstOrder.lift :
  ∀ {X : Scheme.{u}} {T : Thickening.Over X} [IsUniversalFirstOrder T]
    (U : Thickening.Over X)
    [IsFirstOrderThickening ((CategoryTheory.Over.forget X).map U.hom)]
    (_ : U.left ⟶ T.left), U ⟶ T)

end AlgebraicGeometry.Thickening
