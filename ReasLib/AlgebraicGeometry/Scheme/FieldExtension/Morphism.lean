/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over

/-!
# Base change of scheme morphisms along field extensions

For a field extension `L/K` and a morphism `g : T ⟶ S` of schemes over `Spec K`,
`baseChangeHom` gives the induced morphism between their pullbacks to `Spec L`.
`baseChangeHom_eq` identifies it with the underlying scheme morphism obtained by
applying the base-change functor on the over categories.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.FieldExtension

/-- The base change of `g : T ⟶ S` along `Spec L ⟶ Spec K`, as a morphism
`T_L ⟶ S_L` of field-extension pullbacks. -/
abbrev baseChangeHom (K L : Type u) [Field K] [Field L] [Algebra K L]
    {T S : Scheme.{u}} (s : S ⟶ Spec (CommRingCat.of K)) (g : T ⟶ S) :
    baseChange K L (g ≫ s) ⟶ baseChange K L s :=
  ((Over.functor K L).map
    (CategoryTheory.Over.homMk g rfl :
      CategoryTheory.Over.mk (g ≫ s) ⟶ CategoryTheory.Over.mk s)).left

/-- `baseChangeHom` is the underlying scheme morphism of the image of `g` under
`FieldExtension.Over.functor`. -/
theorem baseChangeHom_eq (K L : Type u) [Field K] [Field L] [Algebra K L]
    {T S : Scheme.{u}} (s : S ⟶ Spec (CommRingCat.of K)) (g : T ⟶ S) :
    baseChangeHom K L s g =
      ((Over.functor K L).map
        (CategoryTheory.Over.homMk g rfl :
          CategoryTheory.Over.mk (g ≫ s) ⟶ CategoryTheory.Over.mk s)).left := rfl

end AlgebraicGeometry.FieldExtension

end
