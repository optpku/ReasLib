/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Monoidal.KFlat
public import ReasLib.AlgebraicGeometry.Scheme.Module.ExternalTensor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Kunneth.GlobalSections

/-!
# Künneth imports for sheaves in degree zero

This module gathers the global-sections Künneth imports, external tensor products
of sheaves of modules on a fiber product of schemes, and the construction of
derived tensor products by localizing K-flat complexes at quasi-isomorphisms.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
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
