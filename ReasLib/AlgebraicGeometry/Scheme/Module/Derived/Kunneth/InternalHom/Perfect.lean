/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Kunneth.InternalHom
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Kunneth.TorIndependence
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn

/-!
# Internal Homs and perfect complexes in the Künneth comparison

This module re-exports the internal-Hom Künneth comparison, which relates the
tensor product of two derived direct images of internal Homs to the derived
direct image of the internal Hom between external tensor products. It also
exports perfectness on ringed spaces, Tor independence of scheme morphisms,
and the full subcategory of derived modules with quasi-coherent cohomology.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalClosed
open RingedSite.Hom.DerivedAdjunction

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.Kunneth

variable {S X Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)

end AlgebraicGeometry.Scheme.ModuleDerived.Kunneth

end
