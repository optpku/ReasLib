/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.FlatPullback
public import ReasLib.AlgebraicGeometry.BivariantClass.Gysin.Factorization
public import ReasLib.AlgebraicGeometry.ChowGroup.Codimension
public import ReasLib.AlgebraicGeometry.ChowGroup.Relative.Cycle
public import Mathlib.Data.Part

/-!
# Imports for descent of Gysin maps

This module re-exports the bivariant flat pullback and Gysin factorization modules
alongside relative cycles and Chow groups graded by codimension. Codimension
grading uses a clopen stratification by generic relative dimension.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopCat

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass.Gysin

open Scheme.Hom.VirtualNormalBundle

end AlgebraicGeometry.BivariantClass.Gysin
