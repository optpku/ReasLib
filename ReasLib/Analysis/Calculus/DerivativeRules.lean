/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Differentiation rules for real functions

This module gives pointwise derivative formulas for squares, affine maps,
and the square root at positive points. It also records both differentiability
and derivative formulas for constant multiples, sums, products, quotients, and
compositions. The quotient rule uses nonvanishing of the denominator on a
set containing the point, and the chain rule also has a `HasDerivAt` formulation.
-/

@[expose] public section
namespace Real

/-- The derivative of the square function at a real point. -/
lemma hasDerivAt_sq (c : ℝ) : HasDerivAt (fun x => x ^ 2) (2 * c) c := by
  simpa [pow_two, two_mul] using (_root_.hasDerivAt_pow 2 c)

/-- The derivative of an affine real function is its linear coefficient. -/
lemma hasDerivAt_affine (a b c : ℝ) : HasDerivAt (fun x => a * x + b) a c := by
  have h_linear : HasDerivAt (fun x => a * x) a c := by
    simpa [mul_one] using (_root_.hasDerivAt_id c).const_mul a
  simpa using h_linear.add_const b

/-- The derivative of the real square-root function at a positive point. -/
lemma hasDerivAt_sqrt_pos {c : ℝ} (hc : 0 < c) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt c)) c := by
  have hc' : c ≠ 0 := ne_of_gt hc
  simpa using Real.hasDerivAt_sqrt hc'

/-- Differentiability and the derivative of a constant multiple. -/
theorem deriv_const_mul_at {f : ℝ → ℝ} {c α : ℝ}
    (hf : DifferentiableAt ℝ f c) :
    DifferentiableAt ℝ (fun x => α * f x) c ∧
      deriv (fun x => α * f x) c = α * deriv f c := by
  classical
  have h := (hf.hasDerivAt.const_mul α : HasDerivAt (fun x => α * f x) (α * deriv f c) c)
  exact ⟨h.differentiableAt, h.deriv⟩

/-- Differentiability and the derivative of a sum. -/
theorem deriv_add_at {f g : ℝ → ℝ} {c : ℝ}
    (hf : DifferentiableAt ℝ f c) (hg : DifferentiableAt ℝ g c) :
    DifferentiableAt ℝ (fun x => f x + g x) c ∧
      deriv (fun x => f x + g x) c = deriv f c + deriv g c := by
  classical
  have h := (hf.hasDerivAt.add hg.hasDerivAt : HasDerivAt (fun x => f x + g x) (deriv f c + deriv g c) c)
  exact ⟨h.differentiableAt, h.deriv⟩

/-- Differentiability and the derivative of a product, with an interval-membership parameter. -/
theorem deriv_mul_at {I : Set ℝ} {f g : ℝ → ℝ} {c : ℝ}
    (_hc : c ∈ I) (hf : DifferentiableAt ℝ f c) (hg : DifferentiableAt ℝ g c) :
    DifferentiableAt ℝ (fun x => f x * g x) c ∧
      deriv (fun x => f x * g x) c = f c * deriv g c + deriv f c * g c := by
  classical
  have h := (hf.hasDerivAt.mul hg.hasDerivAt : HasDerivAt (fun x => f x * g x) (deriv f c * g c + f c * deriv g c) c)
  refine ⟨h.differentiableAt, ?_⟩
  change deriv (f * g) c = _
  simpa [add_comm] using h.deriv

/-- Differentiability and the quotient-rule derivative under nonvanishing on a set. -/
theorem deriv_div_at {I : Set ℝ} {f g : ℝ → ℝ} {c : ℝ}
    (hc : c ∈ I) (hf : DifferentiableAt ℝ f c) (hg : DifferentiableAt ℝ g c)
    (hgnz : ∀ x ∈ I, g x ≠ 0) :
    DifferentiableAt ℝ (fun x => f x / g x) c ∧
      deriv (fun x => f x / g x) c = (deriv f c * g c - f c * deriv g c) / (g c) ^ 2 := by
  classical
  have hgnz' : g c ≠ 0 := hgnz c hc
  have h : HasDerivAt (fun x => f x / g x) ((deriv f c * g c - f c * deriv g c) / (g c) ^ 2) c := by
    change HasDerivAt (f / g) _ c
    simpa using (hf.hasDerivAt.div hg.hasDerivAt hgnz')
  exact ⟨h.differentiableAt, h.deriv⟩

/-- The scalar chain rule in `HasDerivAt` form. -/
lemma hasDerivAt_comp_at {f g : ℝ → ℝ} {c : ℝ}
    (hgd : DifferentiableAt ℝ g c) (hfd : DifferentiableAt ℝ f (g c)) :
    HasDerivAt (fun x => f (g x)) (deriv f (g c) * deriv g c) c := by
  classical
  simpa [Function.comp_def] using (hfd.hasDerivAt.comp c hgd.hasDerivAt)

/-- Differentiability and the derivative of a composition. -/
theorem deriv_comp_at {f g : ℝ → ℝ} {c : ℝ}
    (hgd : DifferentiableAt ℝ g c) (hfd : DifferentiableAt ℝ f (g c)) :
    DifferentiableAt ℝ (fun x => f (g x)) c ∧
      deriv (fun x => f (g x)) c = deriv f (g c) * deriv g c := by
  classical
  have h := hasDerivAt_comp_at hgd hfd
  exact ⟨h.differentiableAt, h.deriv⟩

end Real
