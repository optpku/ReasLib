/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.Ring.Limits
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Derived
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived

/-!
# Imports for base sections of sheaves of modules

This module gathers change of rings for presheaves of modules and limits of rings
and modules. It also re-exports derived categories of modules and sheaves of
modules, together with the construction of total right derived functors via
K-injective complexes.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u v w z

noncomputable section

namespace SheafOfModules.BaseSections

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}} {A : Type w} [Ring A]
variable [UnivLE.{u, w}] (α : A →+* (limit R.obj : RingCat.{w}))

variable [UnivLE.{u, z}]

variable [HasSheafify J AddCommGrpCat.{z}] [J.WEqualsLocallyBijective AddCommGrpCat.{z}]
variable [IsGrothendieckAbelian.{z} (SheafOfModules.{z} R)]
variable [HasDerivedCategory.{max (max (max u v) w) (z + 1)} (SheafOfModules.{z} R)]

end SheafOfModules.BaseSections
