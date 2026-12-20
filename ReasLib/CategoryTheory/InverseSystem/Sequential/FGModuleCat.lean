/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Sequential Inverse Systems of Finitely Generated Modules

For a sequential inverse system of finitely generated modules over a commutative ring `A`,
`SequentialInverseSystem.stageModule` gives the underlying `A`-module at index `n`.
`SequentialInverseSystem.stepLinearMap` expresses the transition map from stage `n + 1` to
stage `n` as an `A`-linear map.
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace CategoryTheory.SequentialInverseSystem

variable {A : Type u} [CommRing A]

/-- The underlying finite `A`-module at stage `n` of a sequential inverse system of finite
`A`-modules. -/
abbrev stageModule (F : SequentialInverseSystem (FGModuleCat A)) (n : ℕ) : Type u :=
  (F.obj (op n)).obj

/-- The successor transition map of a sequential inverse system of finite `A`-modules, viewed as
an `A`-linear map. -/
abbrev stepLinearMap (F : SequentialInverseSystem (FGModuleCat A)) (n : ℕ) :
    F.stageModule (n + 1) →ₗ[A] F.stageModule n :=
  ModuleCat.homEquiv (F.stepMap n).hom

end CategoryTheory.SequentialInverseSystem
