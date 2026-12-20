/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SeminormSmooth.Hessian
public import ReasLib.Analysis.InnerProductSpace.GramSeminorm

/-!
# Gradient bounds in a Gram seminorm

If a `C²` function on Euclidean space has Hessian quadratic form between
zero and `2p - 1` times the squared Gram seminorm, the difference of two
gradients pairs against each vector in the Gram unit ball with an upper
bound of `2p - 1` times the Gram seminorm of the displacement. This yields
an extended dual seminorm bound even in the degenerate case, and a real
dual norm bound when the Gram seminorm is a norm.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 7.
-/

public section

open scoped Gradient

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι]
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]

/-- If the Hessian quadratic form of `f` is nonnegative and bounded above by
`(2 * p - 1)` times the squared Gram seminorm of `A`, then each gradient difference has
a controlled pairing with every vector in the closed Gram unit ball. -/
theorem gradient_pairing_le_of_hessian_le_gram
    {f : EuclideanSpace ℝ ι → ℝ} {p : ℝ} {A : ι → M}
    (hf_C2 : ContDiff ℝ 2 f)
    (hquad : ∀ y h : EuclideanSpace ℝ ι,
      0 ≤ inner ℝ (hessian f y h) h ∧
        inner ℝ (hessian f y h) h ≤ (2 * p - 1) * gramSeminorm A h ^ (2 : ℕ))
    {y z u : EuclideanSpace ℝ ι} (hu : gramSeminorm A u ≤ 1) :
    inner ℝ (∇ f y - ∇ f z) u ≤ (2 * p - 1) * gramSeminorm A (y - z) :=
  gradient_pairing_le_of_hessian_quadratic_form_bounded (gramSeminorm A) hf_C2 hquad hu

/-- For a globally `C²` function with Hessian quadratic form between zero and
`(2 * p - 1)` times the squared Gram seminorm, the extended dual of a gradient difference
is at most `(2 * p - 1)` times the Gram seminorm of the input difference.
The Gram seminorm may be degenerate and `p` is arbitrary. -/
theorem gradient_gramDualSeminorm_le_of_hessian_bound
    {f : EuclideanSpace ℝ ι → ℝ} {p : ℝ} {A : ι → M}
    (hf_C2 : ContDiff ℝ 2 f)
    (hquad : ∀ y h : EuclideanSpace ℝ ι,
      0 ≤ inner ℝ (hessian f y h) h ∧
        inner ℝ (hessian f y h) h ≤ (2 * p - 1) * gramSeminorm A h ^ (2 : ℕ)) :
    ∀ y z : EuclideanSpace ℝ ι,
      gramDualSeminorm A (∇ f y - ∇ f z) ≤
        (↑((2 * p - 1) * gramSeminorm A (y - z) : ℝ) : EReal) := by
  intro y z
  exact (gramSeminorm A).extendedDual_le_of_unit_ball_pairing_bound
    (fun u hu ↦ gradient_pairing_le_of_hessian_le_gram hf_C2 hquad hu)

/-- For a separated Gram seminorm, the same Hessian quadratic-form bounds control the
real dual norm of each gradient difference by `(2 * p - 1)` times the Gram norm of
the input difference. -/
theorem gradient_gram_dualNorm_le_of_hessian_bound
    {f : EuclideanSpace ℝ ι → ℝ} {p : ℝ} {A : ι → M}
    [(gramSeminorm A).IsNorm]
    (hf_C2 : ContDiff ℝ 2 f)
    (hquad : ∀ y h : EuclideanSpace ℝ ι,
      0 ≤ inner ℝ (hessian f y h) h ∧
        inner ℝ (hessian f y h) h ≤ (2 * p - 1) * gramSeminorm A h ^ (2 : ℕ)) :
    ∀ y z : EuclideanSpace ℝ ι,
      (gramSeminorm A).dualNorm (∇ f y - ∇ f z) ≤
        (2 * p - 1) * gramSeminorm A (y - z) := by
  intro y z
  have hbound := gradient_gramDualSeminorm_le_of_hessian_bound hf_C2 hquad y z
  rw [gramDualSeminorm_eq_dualNorm] at hbound
  exact EReal.coe_le_coe_iff.mp hbound

end EuclideanSpace
