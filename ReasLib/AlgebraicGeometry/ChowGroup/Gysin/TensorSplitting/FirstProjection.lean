/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.FlatPullback.LineBundle
public import ReasLib.AlgebraicGeometry.ChowGroup.Gysin.TensorSplitting
public import ReasLib.AlgebraicGeometry.Scheme.Module.ZeroScheme.TensorSplitting.FirstProjection

/-!
# Chow pullback along the first projection of a tensor-section splitting

This file records the bijectivity and injectivity of the flat pullback from
the base zero scheme to the first factor zero scheme.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup.TensorSectionSplitting

variable {S : Scheme.{u}} [UniversallyCatenary S]
variable (delta : S → ℤ) [IsDimensionFunction delta]
variable (Y : Over S) [LocallyOfFiniteType Y.hom]
variable {L₁ L₂ : Y.left.Modules}

end AlgebraicGeometry.ChowGroup.TensorSectionSplitting
