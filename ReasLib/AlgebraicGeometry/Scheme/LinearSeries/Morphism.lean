/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.LinearSeries
public import ReasLib.AlgebraicGeometry.Scheme.Regular
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Twist.Coordinate

/-!
# Tools for morphisms from linear series

This module brings together the theory of regular schemes and curves over a
field with line-bundle degrees and global sections. It also re-exports
projective-space coordinates and twists, which provide the target-side
constructions for studying maps to projective space from linear series.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.LinearSeries

end AlgebraicGeometry.LinearSeries
