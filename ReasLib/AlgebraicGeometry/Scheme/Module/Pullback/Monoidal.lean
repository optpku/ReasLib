/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Monoidal pullback of scheme modules

The pullback functor on scheme modules is the specialization of the strong-monoidal pullback
constructed for commutative ringed sites.  This file is the scheme-level owner and
exposes the unit and tensor comparisons without duplicating their data.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The presheaf-level monoidal core used to construct pullback of scheme modules. -/
abbrev pullbackPresheafCore (f : X ⟶ Y) :=
  RingedSpace.Hom.presheafCore f.toLRSHom.toShHom

end AlgebraicGeometry.Scheme.Modules
