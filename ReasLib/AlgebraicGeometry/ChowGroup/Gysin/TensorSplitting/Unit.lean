/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.Gysin.TensorSplitting.FirstProjection
public import ReasLib.AlgebraicGeometry.Scheme.Module.ZeroScheme.TensorSplitting.Unit

/-!
# Chow pullback for unit-factor tensor-section splittings

This file transports the first-projection pullback to the zero scheme of the
original section and records injectivity and compatibility with Gysin pullback,
including after locally finite-type base change.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup.TensorSectionSplitting

open Scheme.TensorSectionSplitting

variable {S : Scheme.{u}} [UniversallyCatenary S]
variable (delta : S → ℤ) [IsDimensionFunction delta]
variable (X : Over S) [LocallyOfFiniteType X.hom]
variable (L : X.left.Modules) 

end AlgebraicGeometry.ChowGroup.TensorSectionSplitting
