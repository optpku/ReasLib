/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CotangentComplex.NaiveComparison.Explicit
import StacksCheckRecall

/-!
# Explicit comparison map to the naive cotangent complex

The standard resolution gives the face-difference comparison and its compatibility
with the inverse of the canonical derived comparison.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicTopology
open CommRingCat.Under.CotangentComplex
open CommRingCat.Under.FreeAlgebra
open DerivedCategory.TStructure
open scoped Simplicial ZeroObject TensorProduct ChangeOfRings

universe u

noncomputable section

/- Remark 92.11.4. The explicit comparison of the standard resolution. -/

