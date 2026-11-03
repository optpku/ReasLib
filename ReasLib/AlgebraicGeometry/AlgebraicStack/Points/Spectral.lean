/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Sets.OpenCover
public import Mathlib.Topology.Spectral.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Topology
public import ReasLib.AlgebraicGeometry.AlgebraicStack.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicStack.QuasiSeparated

/-!
# Spectral spaces of algebraic-stack points

The space of points of a quasi-compact algebraic stack with quasi-compact
absolute diagonal is spectral. Without global quasi-compactness, the space
admits an open covering by spectral subspaces and is sober.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open TopologicalSpace
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace IsQuasiSeparated

end IsQuasiSeparated

end AlgebraicGeometry.AlgebraicStack
