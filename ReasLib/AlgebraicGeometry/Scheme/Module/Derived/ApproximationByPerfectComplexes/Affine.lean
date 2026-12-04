/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.ApproximationByPerfectComplexes
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.AffineCover

/-!
# Background for approximation by perfect complexes on affine schemes

This module re-exports the framework for approximating derived objects by
perfect complexes, together with cohomology for affine covers.
-/

@[expose] public section

open CategoryTheory
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.HasPerfectApproximation

end AlgebraicGeometry.Scheme.HasPerfectApproximation

namespace AlgebraicGeometry.Scheme.HasApproximationByPerfectComplexes

end AlgebraicGeometry.Scheme.HasApproximationByPerfectComplexes
