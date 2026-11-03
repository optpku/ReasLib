/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Kunneth.SingleSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal

/-!
# Cup products and the single-sheaf Künneth map

This file relates cup products by cohomology classes to the global Künneth morphism for module
sheaves placed in degree zero.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open RingedSpace.ModuleDerived RingedSpace.Module.Derived
open RingedSite.Hom.DerivedAdjunction
open Scheme.ModuleDerived.Kunneth

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.Kunneth.SingleSheaf

variable {S X Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)

variable [MonoidalCategory (Tensor.globalSectionsDerived S.toRingedSpace)]

end AlgebraicGeometry.Scheme.Modules.Kunneth.SingleSheaf
