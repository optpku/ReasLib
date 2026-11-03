/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Normalization.Curve.Nagata.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.Stalk.Completion
public import ReasLib.RingTheory.Completion.LocalRing

@[expose] public section

/-!
# Completed normalization data of reduced Nagata curves

This leaf owns completion-specific consequences and comparison maps for
normalization of reduced Nagata curves.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry nonZeroDivisors

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Normalization.Curve.Nagata

variable {X : Scheme.{u}} [IsReduced X] [Nagata X]

namespace Completion

end Completion

end AlgebraicGeometry.Scheme.Normalization.Curve.Nagata
