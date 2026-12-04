/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CohomologyBaseChange.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Tensor.Right
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Monoidal

/-!
# Tensor products in cohomology base change

This module re-exports the coefficient-ring, affine-chart, and stalk comparisons for
cohomology base change. It also re-exports the right tensor construction for
quasi-coherent derived objects and the monoidal structure for right derived tensor products.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.DerivedCategory CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open AlgebraicGeometry.RingedSpace.ModuleDerived
open CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

variable {X' X S' S : Scheme.{u}}

variable (g' : X' ⟶ X)

end AlgebraicGeometry.Scheme.DerivedQCoh

end
