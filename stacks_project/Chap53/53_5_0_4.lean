/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Intersection.Whole.CurveDegree

@[expose] public section

open CategoryTheory
open TopologicalSpace
open AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open Intersection
open scoped AlgebraicGeometry

noncomputable section

universe u

/- 53.5.0.4: If `X` is a proper scheme of topological dimension at most one over a field and
`L` is invertible, then its numerical intersection `(L · X)` equals its degree `deg(L)`. -/

