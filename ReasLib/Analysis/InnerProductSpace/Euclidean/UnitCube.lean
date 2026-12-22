/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/
/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coordinate cubes in Euclidean space

The cube is centered at zero. In every coordinate its endpoints are
`−1` and `1`. This is the box in diagonal quadratic programming and the
coordinate domain for charts in width estimates.
-/

@[expose] public section

namespace EuclideanSpace

/-- The closed unit cube, defined by bounds on all coordinates. -/
def closedUnitCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, |x i| ≤ 1}

/-- The open unit cube, defined by strict coordinate bounds. -/
def openUnitCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, |x i| < 1}

/-- Membership in the closed unit cube amounts to an absolute value bound. -/
@[simp] theorem mem_closedUnitCube_iff {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ closedUnitCube n ↔ ∀ i, |x i| ≤ 1 :=
  Iff.rfl

/-- Each strict coordinate bound implies its weak counterpart. -/
theorem openUnitCube_subset_closedUnitCube (n : ℕ) :
    openUnitCube n ⊆ closedUnitCube n :=
  fun _ hx i ↦ (hx i).le

end EuclideanSpace
