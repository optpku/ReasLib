/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gradient.QuadraticAffine
public import ReasLib.Analysis.Convex.SelfConcordance
import Mathlib.Tactic.NormNum

/-!
# Self-concordance of quadratic-affine functions

A quadratic-affine function with positive semidefinite Hessian is
self-concordant with constant zero, since its third derivative
vanishes. Adding such a term preserves the self-concordance constant
of an objective. The barrier inequality additionally constrains the
gradient in directions of zero curvature, so an affine function on
the real line with nonzero slope violates it.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic
  Course* (2004), Chapter 5.
-/

public section

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- If the bounded operator `A` is positive, the quadratic-affine objective
`x ↦ α + ⟪a, x⟫ + (1 / 2) ⟪A x, x⟫` is self-concordant with constant zero on the whole
real Hilbert space. -/
theorem quadraticAffineObjective_isSelfConcordantOnWith_zero
    (α : ℝ) (a : E) (A : E →L[ℝ] E) (hA : A.IsPositive) :
    IsSelfConcordantOnWith (Set.univ : Set E) 0 (quadraticAffineObjective α a A) := by
  have hC3 := quadraticAffineObjective_contDiff α a A
  have hC2 : ContDiffOn ℝ 2 (quadraticAffineObjective α a A) (Set.univ : Set E) :=
    (hC3.of_le (by norm_num)).contDiffOn
  refine ⟨isOpen_univ, hC3.contDiffOn, ?_, ?_⟩
  · -- The constant positive Hessian gives convexity on the whole space.
    apply (Hessian.convexOn_iff_hessian_isPositive isOpen_univ convex_univ hC2).2
    intro x hx
    simpa only [quadraticAffineObjective_hessian_eq α a A hA.isSelfAdjoint x] using hA
  · intro x hx u
    -- The diagonal third Fréchet derivative agrees with the vanishing third line derivative.
    change |iteratedFDeriv ℝ 3 (quadraticAffineObjective α a A) x (fun _ ↦ u)| ≤ _
    rw [← thirdDirectionalDerivative_eq_iteratedFDeriv hC3.contDiffAt,
      quadraticAffineObjective_thirdDirectionalDerivative_eq_zero]
    simp

namespace IsSelfConcordantOnWith

/-- If `f` is self-concordant on the open convex domain `dom` with constant `Mf` and
the bounded operator `A` is positive semidefinite, then adding the quadratic-affine
objective `x ↦ α + ⟪a, x⟫ + (1 / 2) ⟪A x, x⟫` preserves self-concordance on `dom`
with the same constant `Mf`. -/
theorem add_quadraticAffineObjective
    {dom : Set E} {Mf : NNReal} {f : E → ℝ}
    (hf : IsSelfConcordantOnWith dom Mf f)
    (α : ℝ) (a : E) (A : E →L[ℝ] E) (hA : A.IsPositive) :
    IsSelfConcordantOnWith dom Mf (quadraticAffineObjective α a A + f) := by
  simpa using (quadraticAffineObjective_isSelfConcordantOnWith_zero α a A hA).add hf

end IsSelfConcordantOnWith

open scoped Gradient

/-- For any nonnegative parameter `ν`, an affine function `x ↦ α + a * x` with nonzero
slope `a` cannot be a `ν`-self-concordant barrier on all of `ℝ`. Its Hessian vanishes
and its gradient is constant, so the directional term in the barrier inequality is
unbounded. This includes the nonconstant linear case `α = 0`. -/
theorem affine_not_isSelfConcordantBarrierOnWith
    (α a : ℝ) (ν : NNReal) (ha : a ≠ 0) :
    ¬ IsSelfConcordantBarrierOnWith (Set.univ : Set ℝ) ν (fun x : ℝ ↦ α + a * x) := by
  intro h
  let A : ℝ →L[ℝ] ℝ := 0
  have hobj : quadraticAffineObjective α a A = fun x : ℝ ↦ α + a * x := by
    simpa only [RCLike.inner_apply', RCLike.conj_to_real] using
      (quadraticAffineObjective_zero_operator α a)
  have hbarrier :
      IsSelfConcordantBarrierOnWith (Set.univ : Set ℝ) ν (quadraticAffineObjective α a A) := by
    rw [hobj]
    exact h
  have hA : IsSelfAdjoint A := ContinuousLinearMap.isPositive_zero.isSelfAdjoint
  have hgrad : ∇ (quadraticAffineObjective α a A) 0 = a := by
    simpa [A] using congrFun (quadraticAffineObjective_gradient_eq α a A hA) 0
  have hhess : hessian (quadraticAffineObjective α a A) 0 = A :=
    quadraticAffineObjective_hessian_eq α a A hA 0
  have hzero : inner ℝ (1 : ℝ) (hessian (quadraticAffineObjective α a A) 0 1) = 0 := by
    simp only [hhess, A, zero_apply, inner_zero_right]
  have hpair := hbarrier.inner_gradient_eq_zero_of_hessian_quadratic_eq_zero
    (Set.mem_univ (0 : ℝ)) (1 : ℝ) hzero
  apply ha
  simpa only [hgrad, RCLike.inner_apply', RCLike.conj_to_real, mul_one] using hpair

end ConvexAnalysis
