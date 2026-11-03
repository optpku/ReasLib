/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.BoundednessDetection

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory.TStructure
open RingedSpace.ModuleDerived RingedSpace.Module.Derived
open scoped CartesianClosed DerivedExt

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

/- Proposition 36.40.5: for a perfect weak generator `G` of `D_QCoh(𝒪_X)`, an object
`E` is bounded above if and only if the eventual shifted-Hom, Ext, derived-global-Hom,
dual-tensor hypercohomology, derived-global-sections, and corresponding universal
perfect-object criteria hold. -/

end AlgebraicGeometry.Scheme.DerivedQCoh
