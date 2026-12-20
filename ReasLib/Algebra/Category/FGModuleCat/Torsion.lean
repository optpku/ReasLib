/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import ReasLib.Algebra.Category.ModuleCat.Localization.Torsion

/-!
# Finitely generated torsion modules as a Serre class

The Serre class of finitely generated torsion modules, obtained by pulling back
`ModuleCat.isTorsion` along `forget₂` from `FGModuleCat` to `ModuleCat`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace FGModuleCat

variable {R : Type u} [CommRing R] [Small.{v} R]

/-- The object property of finitely generated torsion modules: the inverse image of
`ModuleCat.isTorsion` along `forget₂`. -/
abbrev isTorsion : ObjectProperty (FGModuleCat.{v} R) :=
  ModuleCat.isTorsion.inverseImage
    (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R))

/-- The finitely generated torsion modules form a Serre class, as the inverse image of a
Serre class along the exact forgetful functor from `FGModuleCat`. -/
instance instIsSerreClassIsTorsion [IsNoetherianRing R] :
    (isTorsion : ObjectProperty (FGModuleCat.{v} R)).IsSerreClass :=
  inferInstance

end FGModuleCat
