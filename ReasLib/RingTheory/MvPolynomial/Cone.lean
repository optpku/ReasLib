/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Basic.Complex.Basic

/-!
# Cones in classical affine space

Scalar-stable sets of affine points and homogeneous generators of their ideals.
-/

@[expose] public section

noncomputable section

universe u v

namespace MvPolynomial

variable {k : Type u} {σ : Type v} [Field k]

/-- A subset of affine space is a cone if it is closed under scalar multiplication. -/
def IsCone (X : Set (σ → k)) : Prop :=
  ∀ x ∈ X, ∀ c : k, c • x ∈ X

end MvPolynomial
