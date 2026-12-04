/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.PseudoCoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PerfectApproximation

/-!
# Approximation by perfect complexes on schemes

This module collects the scheme API for approximation by perfect complexes
and the ringed-space API for pseudo-coherent derived modules.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

namespace HasApproximationByPerfectComplexes

end HasApproximationByPerfectComplexes

end AlgebraicGeometry.Scheme
