/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Logarithmic homogeneity on convex cones

`IsLogarithmicallyHomogeneousOnWith` describes a real-valued function on
the interior of a closed convex cone with nonempty interior. The function
is twice continuously differentiable there, and scaling the argument by
a positive scalar `τ` subtracts `ν log τ` from its value, for a real
parameter `ν`. The cone contains zero and is closed under nonnegative
scalar multiplication.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization* (2004), Chapter 5.
-/

public section

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function `F : E → ℝ` is logarithmically homogeneous on a closed convex
cone `K` with nonempty interior and logarithmic homogeneity parameter `ν` when `F` is twice
continuously differentiable on `interior K` and `F (τ • x) = F x - ν log τ` for every
`x ∈ interior K` and every `τ > 0`. The cone structure itself is carried by the canonical owner
`K : ConvexCone ℝ E`. Closedness is part of this property, and the real parameter `ν` has
no sign restriction. -/
class IsLogarithmicallyHomogeneousOnWith (K : ConvexCone ℝ E) (ν : ℝ) (F : E → ℝ) : Prop
    extends Fact (IsClosed (K : Set E)) where
  /-- The cone `K` has nonempty interior. -/
  interior_nonempty : (interior (K : Set E)).Nonempty
  /-- The function `F` is twice continuously differentiable on `interior K`. -/
  contDiffOn : ContDiffOn ℝ 2 F (interior (K : Set E))
  /-- The logarithmic scaling identity holds on `interior K` for every positive scalar. -/
  logarithmic_scaling {x : E} (hx : x ∈ interior (K : Set E)) {τ : ℝ} (hτ : 0 < τ) :
    F (τ • x) = F x - ν * Real.log τ

attribute [instance] IsLogarithmicallyHomogeneousOnWith.toFact

namespace IsLogarithmicallyHomogeneousOnWith

/-- A logarithmic-homogeneity hypothesis canonically supplies the closedness of its cone. -/
theorem isClosed
    {K : ConvexCone ℝ E} {ν : ℝ} {F : E → ℝ} (h : IsLogarithmicallyHomogeneousOnWith K ν F) :
    IsClosed (K : Set E) :=
  h.toFact.out

/-- A logarithmic-homogeneity hypothesis canonically supplies the owner property `K.Pointed`. -/
theorem pointed
    {K : ConvexCone ℝ E} {ν : ℝ} {F : E → ℝ} (h : IsLogarithmicallyHomogeneousOnWith K ν F) :
    K.Pointed :=
  ConvexCone.Pointed.of_nonempty_of_isClosed (h.interior_nonempty.mono interior_subset) h.isClosed

/-- A logarithmic-homogeneity hypothesis gives the usual real-scalar cone-closure statement for
nonnegative scalars. -/
theorem smul_mem
    {K : ConvexCone ℝ E} {ν : ℝ} {F : E → ℝ}
    (h : IsLogarithmicallyHomogeneousOnWith K ν F)
    {x : E} (hx : x ∈ K) {τ : ℝ} (hτ : 0 ≤ τ) :
    τ • x ∈ K := by
  rcases lt_or_eq_of_le hτ with hτ' | rfl
  · exact K.smul_mem hτ' hx
  · simpa [ConvexCone.Pointed] using h.pointed

end IsLogarithmicallyHomogeneousOnWith

end
