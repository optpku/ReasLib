/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.Kunneth
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open Scheme.Modules
open TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 33.29.1: for quasi-compact schemes over a field whose absolute diagonals are affine,
the cohomology of an external tensor product is the coproduct of tensor products of the
cohomology objects in complementary degrees. -/

