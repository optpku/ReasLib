/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.FiniteLocallyFreeStage
public import ReasLib.AlgebraicGeometry.Scheme.AffineAlgebraization
public import ReasLib.AlgebraicGeometry.Scheme.Noetherian.Open
public import ReasLib.RingTheory.Depth.NormalLocal
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Intrinsic.Existence

/-!
# Formal algebraization over normal local rings

This module gathers the affine algebraization setup and finite local freeness at
stages of a coherent formal module. Its public imports also cover depth over normal
local rings, Noetherian open subschemes, and existence of intrinsic dualizing
complexes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open scoped ENat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

end AlgebraicGeometry.Scheme.CoherentFormalModules
