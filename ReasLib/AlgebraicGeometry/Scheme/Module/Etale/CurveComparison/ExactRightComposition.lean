/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.MappedResolutionComparison
public import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# Exact functors applied to injective resolutions

This module reexports the construction that applies an exact additive functor
degreewise to the cochain complex of an injective resolution. It also exposes
right-derived functors for computing the derived values of additive functors.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits
noncomputable section

namespace ActualExactRightComposition
variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
variable [Abelian A] [Abelian B] [Abelian C] [HasInjectiveResolutions A] [HasInjectiveResolutions B]
variable (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive]
variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

end ActualExactRightComposition
