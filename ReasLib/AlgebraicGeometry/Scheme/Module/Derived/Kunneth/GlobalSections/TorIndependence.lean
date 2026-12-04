/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Kunneth.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Kunneth.TorIndependence

/-!
# Derived global sections and Tor-independent fiber products

This module re-exports the global-sections and Tor-independence interfaces for
the derived Künneth comparison, along with affine morphisms. The comparison
relates the derived tensor product of global sections over the base to the
derived global sections of the external tensor product on the fiber product.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpace.Module.Derived
open RingedSpace.ModuleDerived
open RingedSite.Hom.DerivedAdjunction

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.Kunneth

variable {S X Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)

variable [MonoidalCategory (Tensor.globalSectionsDerived S.toRingedSpace)]

end AlgebraicGeometry.Scheme.Modules.Kunneth

end
