/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Cosimplicial.Homotopy
public import ReasLib.Algebra.Category.ModuleCat.Cosimplicial.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.Cosimplicial.AdicCompletion
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.ExteriorPower
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SymmetricPower

@[expose] public section

open CategoryTheory Opposite PresheafOfModules

universe u

namespace CosimplicialModule.Homotopic

variable {A : CosimplicialObject CommRingCat.{u}}

end CosimplicialModule.Homotopic
