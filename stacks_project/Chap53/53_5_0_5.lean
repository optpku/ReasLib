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

/- 53.5.0.5 (1): In dimension one, whole-scheme intersection degree is the one-factor
intersection number; this item does not assert the same equality in dimension zero. -/

/- 53.5.0.5 (2): In dimension one, the one-factor intersection number is the curve degree of
the ample invertible module; this item does not assert a dimension-zero comparison. -/

