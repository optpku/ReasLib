/-
Copyright (c) 2024 Wanyi He, Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanyi He, Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/
/- Subdifferential API; see docs/subdifferential.md for representation and topology conventions. -/
module
public import ReasLib.Analysis.Convex.Subdifferential.Within.Real
public import ReasLib.Analysis.Convex.Subdifferential.Within.Basic
public import ReasLib.Analysis.Convex.Subdifferential.InnerProduct

/-!
# Vector subdifferentials within a set

A vector lies in `innerProductSubdifferentialWithinAt` when its inner-product
functional lies in the continuous-dual subdifferential within the set. This
preimage description works in any real inner product space. For the whole space,
it recovers `innerProductSubdifferentialAt`.
-/

@[expose] public section

open Set InnerProductSpace

/-- The vector support set is the Riesz-map preimage of the continuous-dual within support set.
Completeness is not needed in this direction. -/
@[expose] def innerProductSubdifferentialWithinAt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (s : Set E) (x : E) : Set E :=
  (toDualMap ℝ E) ⁻¹' subdifferentialWithinAt f s x

@[simp]
theorem mem_innerProductSubdifferentialWithinAt_iff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {s : Set E} {x z : E} :
    z∈innerProductSubdifferentialWithinAt f s x ↔ toDualMap ℝ E z∈subdifferentialWithinAt f s x := Iff.rfl

/-- The whole-space vector support set agrees with the existing real-valued Euclidean view. -/
theorem innerProductSubdifferentialWithinAt_univ {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : E → ℝ) (x : E) :
    innerProductSubdifferentialWithinAt f univ x = innerProductSubdifferentialAt f x := by
  simp only [innerProductSubdifferentialWithinAt,subdifferentialWithinAt_univ]
