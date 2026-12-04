/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Extension.Support
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic

/-!
# Cohomology sheaves for perfect complexes with support

This module re-exports interfaces for support and extension of perfect
complexes, along with cohomology conditions on derived scheme modules.
It also exposes the cohomology sheaf in each degree and the maps on these
sheaves induced by morphisms of derived modules.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory RingedSpace.Hom.IsFlat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

end AlgebraicGeometry.Scheme.DerivedQCoh
