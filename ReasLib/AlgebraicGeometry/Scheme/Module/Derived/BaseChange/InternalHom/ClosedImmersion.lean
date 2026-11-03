/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.ClosedImmersion.InternalHom
public import ReasLib.CategoryTheory.Monoidal.Closed.PullbackComparison

@[expose] public section

/-!
# Internal-Hom base change for closed immersions

This module relates right-adjoint base change for a closed immersion to the corresponding
pullback/internal-Hom comparison.
-/

open AlgebraicGeometry CategoryTheory RingedSite.Hom RingedSpace.ModuleDerived

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.TorIndependentBaseChange

end AlgebraicGeometry.Scheme.TorIndependentBaseChange
