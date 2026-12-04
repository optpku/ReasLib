/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.Map
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Geometric point maps and pullbacks

This module re-exports postcomposition of a geometric point with a scheme
morphism together with Mathlib's categorical pullback API. These are the
operations used to map a geometric point to the base and to form a geometric
fiber by pulling back along a geometric point.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {Y X T S : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom
