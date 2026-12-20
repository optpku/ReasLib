/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Geometry.Convex.Cone.Basic

/-!
# Feasibility under composition with a cone order

The set `coneCompositionFeasibleSet Q₁ K ξ Q₂` consists of pairs `(x, z)`
with `x ∈ Q₁` for which some `(y, z) ∈ Q₂` satisfies `ξ x - y ∈ K`.
Thus `ξ x` dominates the first coordinate of a feasible pair in the order
induced by `K`, with the second coordinate fixed.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, second edition (2018), Chapter 5.
-/

@[expose] public section

universe u v w uR

variable {R : Type uR}
variable {E₁ : Type u} {E₂ : Type v} {E₃ : Type w}
variable [Semiring R] [PartialOrder R]
variable [AddCommGroup E₂] [SMul R E₂]

/-- The feasible set obtained by composing `Q₂` with the cone-order domination relation
induced by `ξ` and `K` on the domain `Q₁`. -/
def coneCompositionFeasibleSet
    (Q₁ : Set E₁) (K : ConvexCone R E₂) (ξ : E₁ → E₂)
    (Q₂ : Set (E₂ × E₃)) : Set (E₁ × E₃) :=
  { p | ∃ y : E₂, p.1 ∈ Q₁ ∧ ξ p.1 - y ∈ K ∧ (y, p.2) ∈ Q₂ }

/-- A pair `p` lies in `coneCompositionFeasibleSet Q₁ K ξ Q₂` exactly when there exists
`y : E₂` with `p.1 ∈ Q₁`, `ξ p.1 - y ∈ K`, and `(y, p.2) ∈ Q₂`. -/
@[simp] theorem mem_coneCompositionFeasibleSet_iff
    (Q₁ : Set E₁) (K : ConvexCone R E₂) (ξ : E₁ → E₂)
    (Q₂ : Set (E₂ × E₃)) {p : E₁ × E₃} :
    p ∈ coneCompositionFeasibleSet Q₁ K ξ Q₂ ↔
      ∃ y : E₂, p.1 ∈ Q₁ ∧ ξ p.1 - y ∈ K ∧ (y, p.2) ∈ Q₂ :=
  Iff.rfl
