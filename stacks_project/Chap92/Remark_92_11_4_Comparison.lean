/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CotangentComplex.NaiveComparison.Explicit

/-!
# Standard-resolution comparison formulas
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicTopology
open CommRingCat.Under.CotangentComplex
open CommRingCat.Under.FreeAlgebra
open scoped Simplicial ZeroObject TensorProduct ChangeOfRings

universe u

noncomputable section

