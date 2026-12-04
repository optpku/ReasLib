/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatOver
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Kunneth.SingleSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent

/-!
# Künneth imports for relatively flat sheaves

This module re-exports the single-sheaf Künneth imports, affine morphisms, and
quasi-coherent modules on schemes. It also re-exports relative flatness, which
views a module on the source over the inverse image of the base structure sheaf.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open CategoryTheory.MonoidalCategory ComplexShape
open RingedSpace.Module.Derived
open RingedSpace.ModuleDerived
open RingedSite.Hom.DerivedAdjunction

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.Kunneth.SingleSheaf

variable {S X Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)

variable [MonoidalCategory (Tensor.globalSectionsDerived S.toRingedSpace)]

end AlgebraicGeometry.Scheme.Modules.Kunneth.SingleSheaf

end
