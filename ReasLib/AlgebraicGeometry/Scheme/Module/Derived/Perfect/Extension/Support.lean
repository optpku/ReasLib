/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Retract
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Extension
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Support
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn

/-!
# Extension and support for perfect complexes

This module collects the interfaces for extension, cohomology detection, and
support of perfect complexes. It also re-exports categorical retracts and the
full subcategory of derived modules whose cohomology sheaves are
quasi-coherent.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits RingedSpace.Hom.IsFlat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

end AlgebraicGeometry.Scheme.DerivedQCoh
