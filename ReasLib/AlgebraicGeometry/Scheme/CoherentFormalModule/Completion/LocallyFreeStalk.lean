/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion.Local
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.FiniteLocallyFreeStage
public import ReasLib.RingTheory.Flatness.LocallyFree

/-!
# Completed stalk rings and locally free modules

This module re-exports the local rings and their adic completions from affine
algebraization, alongside the finite locally free stage interface for coherent
formal modules. It also exports the algebraic notions of local freeness, finite
local freeness, and constant rank defined using standard-open covers.
-/

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

end AlgebraicGeometry.Scheme.CoherentFormalModules
