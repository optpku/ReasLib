/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Action
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.CategoryTheory.InverseSystem.Cone
public import ReasLib.CategoryTheory.NatTrans.Arrow
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

/-!
# Adic limits of scheme modules

This file sets up an ideal sheaf on a scheme and a sequential inverse system
of modules on that scheme. It brings together ideal actions on sheaves of
modules, finite-type ideal sheaves, and cones over sequential inverse systems
for the study of adic limits.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open SheafOfModules.RingedSite.IdealSheaf

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.AdicLimit

variable {X : Scheme.{u}}

variable (I : X.IdealSheafData) (F : SequentialInverseSystem X.Modules)

end AlgebraicGeometry.Scheme.Modules.AdicLimit

end
