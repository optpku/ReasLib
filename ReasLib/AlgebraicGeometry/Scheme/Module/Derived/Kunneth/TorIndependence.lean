/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Kunneth
public import ReasLib.AlgebraicGeometry.Scheme.TorIndependence
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic

/-!
# The derived Künneth comparison and Tor independence

This module re-exports the derived Künneth comparison from the tensor product
of two derived direct images to the derived direct image of the external tensor
product on the fiber product. It also exports the stalkwise Tor-independence
condition for schemes over a common base, along with quasi-compactness,
quasi-separatedness, and the machinery for quasi-coherent cohomology.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpace.Module.Derived
open RingedSpace.ModuleDerived
open RingedSite.Hom.DerivedAdjunction

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.Kunneth

variable {S X Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)

end AlgebraicGeometry.Scheme.ModuleDerived.Kunneth

end
