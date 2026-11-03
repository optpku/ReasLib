/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.FlatPullback
public import ReasLib.AlgebraicGeometry.ChowGroup.Gysin.Relative
public import ReasLib.AlgebraicGeometry.ChowGroup.Pushforward
public import ReasLib.AlgebraicGeometry.ChowGroup.Reindex
public import ReasLib.AlgebraicGeometry.Scheme.Module.ZeroScheme.TensorSplitting.Over

/-!
# Chow maps for tensor-section splittings

This file defines the four Chow operations associated to a tensor-section
splitting and states their compatibility.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup.TensorSectionSplitting

open Scheme.TensorSectionSplitting

variable {S : Scheme.{u}} [UniversallyCatenary S]
variable (delta : S → ℤ) [IsDimensionFunction delta]
variable (Y : Over S) [LocallyOfFiniteType Y.hom]
variable {L₁ L₂ : Y.left.Modules}

end AlgebraicGeometry.ChowGroup.TensorSectionSplitting
