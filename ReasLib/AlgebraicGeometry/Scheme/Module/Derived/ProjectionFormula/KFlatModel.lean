/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Tensor.Instances
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.KFlat

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.MonoidalCategory CategoryTheory.DerivedCategory
open ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.ProjectionFormula

/-- The homotopy-to-derived localization used by fixed-right tensoring is the canonical
localization at quasi-isomorphisms. -/
theorem homotopyLocalization_isLocalization (X : Scheme.{u}) :
    (DerivedTensor.Right.localization (C := X.Modules)).IsLocalization
      (DerivedTensor.Right.qis (C := X.Modules)) :=
  inferInstanceAs ((DerivedCategory.Qh (C := X.Modules)).IsLocalization
    (HomotopyCategory.quasiIso X.Modules (up ℤ)))

end AlgebraicGeometry.Scheme.ModuleDerived.ProjectionFormula
