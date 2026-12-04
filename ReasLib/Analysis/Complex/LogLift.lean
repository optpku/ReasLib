/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Continuous logarithms and normalized roots

The complex exponential covering gives a unique continuous logarithm of
a zero-free continuous function on a simply connected, locally
path-connected space once its value is fixed at a basepoint. On a
preconnected space, a continuous positive-integer root of `exp ∘ H`
normalized to be one at a basepoint where `H` vanishes is
`exp (H / n)` pointwise. The quotient of the two roots is continuous
with values in the finite set of roots of unity and hence is constant.
-/

public section

open scoped Topology

namespace Complex

/-- A continuous zero-free complex-valued function on a simply connected, locally
path-connected space has a unique continuous logarithm taking a prescribed value
at a basepoint, provided the exponential of that value agrees with the function
at the basepoint. -/
theorem existsUnique_continuous_log_lift {X : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {φ : X → ℂ}
    (hφc : Continuous φ) (hφne : ∀ x, φ x ≠ 0) (x₀ : X) (z₀ : ℂ)
    (h₀ : Complex.exp z₀ = φ x₀) :
    ∃! Ψ : C(X, ℂ), Ψ x₀ = z₀ ∧ ∀ x, Complex.exp (Ψ x) = φ x := by
  let f : C(X, {z : ℂ // z ≠ 0}) :=
    ⟨fun x ↦ ⟨φ x, hφne x⟩, hφc.subtype_mk _⟩
  have he : (⟨Complex.exp z₀, z₀.exp_ne_zero⟩ : {z : ℂ // z ≠ 0}) = f x₀ :=
    Subtype.ext h₀
  rcases Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f x₀ z₀ he with
    ⟨Ψ, ⟨hΨ₀, hΨexp⟩, hΨuniq⟩
  refine ⟨Ψ, ⟨hΨ₀, ?_⟩, ?_⟩
  · intro x
    exact congrArg (fun z : {z : ℂ // z ≠ 0} ↦ z.val) (congr_fun hΨexp x)
  · rintro Ψ' ⟨hΨ'₀, hΨ'exp⟩
    apply hΨuniq
    refine ⟨hΨ'₀, ?_⟩
    funext x
    change (⟨Complex.exp (Ψ' x), (Ψ' x).exp_ne_zero⟩ : {z : ℂ // z ≠ 0}) = f x
    exact Subtype.ext (hΨ'exp x)

end Complex
