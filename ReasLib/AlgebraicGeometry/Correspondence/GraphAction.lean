/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Correspondence.Chow
public import ReasLib.AlgebraicGeometry.Correspondence.Graph
public import ReasLib.AlgebraicGeometry.Correspondence.Transpose.Graph
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Proper

/-!
# Degrees for actions of transposed graphs

The lemmas record the degree conversions for the pushforward and pullback
actions of a transposed graph under Poincaré duality. They convert the input
Chow degree `s` to the dual degree `d - s` in dimension `d` and show how
the graph's degree shift gives the output dual degree `e - s` in
dimension `e`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Correspondence

variable {k : Type u} [Field k]

/-- The grading identification used after applying Poincare duality to transposed-graph pushforward. -/
theorem transposedPushforwardDegree (d e : ℕ) (s : ℤ) :
    (d : ℤ) - (s + ((d : ℤ) - (e : ℤ) + 0)) = (e : ℤ) - s := by
  omega

/-- The grading identification placing a Poincare-dual class in the input of transposed-graph pullback. -/
theorem transposedPullbackInputDegree (d : ℕ) (s : ℤ) :
    (d : ℤ) - s = -(s - (d : ℤ)) := by
  omega

/-- The grading identification used after transposed-graph pullback. -/
theorem transposedPullbackOutputDegree (d e : ℕ) (s : ℤ) :
    -((d : ℤ) - (e : ℤ) + 0 + (s - (d : ℤ))) = (e : ℤ) - s := by
  omega

end AlgebraicGeometry.Correspondence
