/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SelfConcordance
public import ReasLib.Analysis.Calculus.Gradient.DirectionalSlice
import ReasLib.Analysis.Convex.BarrierExponential

/-!
# Directional slice bounds for self-concordant barriers

A univariate barrier on an open interval around zero gives a nonnegative
second derivative, a cubic bound on the third derivative, and a squared
first-derivative bound at zero. For a `C³` function on an open subset of a
real Hilbert space, such inequalities on all line slices yield the
corresponding pointwise Hessian, third directional derivative, and gradient
bounds. The slice inequalities can be supplied by barriers agreeing with
each slice near zero.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 5.
-/

public section

open scoped Gradient

namespace ConvexAnalysis

/-- A self-concordant barrier on a symmetric open interval of positive radius is `C³` at
zero. Its second derivative is nonnegative, the cubic bound uses the square root of the
second derivative, and the first derivative squared is controlled by the barrier parameter. -/
theorem IsSelfConcordantBarrierOnWith.deriv_bounds_at_zero
    {ε : ℝ} (hεpos : 0 < ε) {ν : NNReal} {ψ : ℝ → ℝ}
    (hbarrier : IsSelfConcordantBarrierOnWith (Set.Ioo (-ε) ε) ν ψ) :
    ContDiffAt ℝ 3 ψ 0 ∧
      0 ≤ iteratedDeriv 2 ψ 0 ∧
      |iteratedDeriv 3 ψ 0| ≤ 2 * (Real.sqrt (iteratedDeriv 2 ψ 0)) ^ (3 : ℕ) ∧
      (deriv ψ 0) ^ (2 : ℕ) ≤ (ν : ℝ) * iteratedDeriv 2 ψ 0 := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-ε) ε := by
    exact ⟨neg_neg_of_pos hεpos, hεpos⟩
  have hcont :
      ContDiffAt ℝ 3 ψ 0 := by
    exact hbarrier.toIsStandardSelfConcordantOn.contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds h0)
  have hPos : (hessian ψ 0).IsPositive :=
    hbarrier.toIsStandardSelfConcordantOn.hessian_isPositive h0
  have hquad :
      0 ≤ inner ℝ (1 : ℝ) (hessian ψ 0 (1 : ℝ)) :=
    hbarrier.toIsStandardSelfConcordantOn.hessian_posSemidef h0 1
  have hthirdBound :
      |thirdDirectionalDerivative ψ 0 (1 : ℝ)| ≤
        2 * hessianLocalNorm ψ 0 (1 : ℝ) ^ (3 : ℕ) :=
    by
      rw [thirdDirectionalDerivative_eq_iteratedFDeriv hcont]
      simpa only [ReasLib.thirdDirectionalFDeriv, NNReal.coe_one, mul_one] using
        hbarrier.toIsStandardSelfConcordantOn.third_deriv_bound h0 1
  have hgradSq :
      (inner ℝ (∇ ψ 0) (1 : ℝ)) ^ (2 : ℕ) ≤
        (ν : ℝ) * inner ℝ (1 : ℝ) (hessian ψ 0 (1 : ℝ)) := by
    exact
      (_root_.IsSelfConcordantBarrierOnWith.gradient_sq_le_mul_hessian_iff_barrier_bound
          (F := ψ) (x := 0) (μ := ν) hPos).1
        (fun u ↦ hbarrier.barrier_parameter_bound h0 u) 1
  rcases
    directionalSliceDerivativesAtZero_eq_ambientOwners
      (F := ψ) (x := (0 : ℝ)) (u := (1 : ℝ)) hcont with
    ⟨hderiv, hsecond, hthirdEq⟩
  have hsliceId : directionalSlice ψ (0 : ℝ) (1 : ℝ) = ψ := by
    funext t
    simp [directionalSlice]
  rw [hsliceId] at hderiv hsecond hthirdEq
  refine ⟨hcont, ?_, ?_, ?_⟩
  · -- Rewrite the interval Hessian positivity to the raw second derivative at `0`.
    rwa [← hsecond] at hquad
  · -- Rewrite the owner cubic bound to the scalar third-derivative inequality at `0`.
    calc
      |iteratedDeriv 3 ψ 0| = |thirdDirectionalDerivative ψ 0 (1 : ℝ)| := by
        rw [hthirdEq]
      _ ≤ 2 * hessianLocalNorm ψ 0 (1 : ℝ) ^ (3 : ℕ) := hthirdBound
      _ = 2 * (Real.sqrt (iteratedDeriv 2 ψ 0)) ^ (3 : ℕ) := by
        rw [hessianLocalNorm_def, ← hsecond]
  · -- The barrier parameter inequality becomes the scalar gradient-square bound at `0`.
    calc
      (deriv ψ 0) ^ (2 : ℕ) = (inner ℝ (∇ ψ 0) (1 : ℝ)) ^ (2 : ℕ) := by
        rw [hderiv]
      _ ≤ (ν : ℝ) * inner ℝ (1 : ℝ) (hessian ψ 0 (1 : ℝ)) := hgradSq
      _ = (ν : ℝ) * iteratedDeriv 2 ψ 0 := by
        rw [← hsecond]

/-- For a field that is pointwise `C³` on an open set, the scalar directional-slice
inequalities at zero yield nonnegativity of the Hessian quadratic form, the cubic local-norm
bound, and the gradient-square bound throughout that set. -/
theorem pointwise_bounds_of_directionalSlice_bounds
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {dom : Set E} {F : E → ℝ} {ν : NNReal} (hdom : IsOpen dom)
    (hcontAt :
      ∀ x ∈ dom, ContDiffAt ℝ 3 F x)
    (hslice :
      ∀ x ∈ dom, ∀ u,
        let φ := directionalSlice F x u
        0 ≤ iteratedDeriv 2 φ 0 ∧
          |iteratedDeriv 3 φ 0| ≤ 2 * (Real.sqrt (iteratedDeriv 2 φ 0)) ^ (3 : ℕ) ∧
          (deriv φ 0) ^ (2 : ℕ) ≤ (ν : ℝ) * iteratedDeriv 2 φ 0) :
    ContDiffOn ℝ 3 F dom ∧
      (∀ x ∈ dom, ∀ u,
        0 ≤ inner ℝ u (hessian F x u)) ∧
      (∀ x ∈ dom, ∀ u,
        |thirdDirectionalDerivative F x u| ≤
          2 * hessianLocalNorm F x u ^ (3 : ℕ)) ∧
      (∀ x ∈ dom, ∀ u,
        (inner ℝ (∇ F x) u) ^ (2 : ℕ) ≤
          (ν : ℝ) * inner ℝ u (hessian F x u)) := by
  have hpointwise (x : E) (hx : x ∈ dom) (u : E) :
      0 ≤ inner ℝ u (hessian F x u) ∧
      |thirdDirectionalDerivative F x u| ≤ 2 * hessianLocalNorm F x u ^ (3 : ℕ) ∧
      (inner ℝ (∇ F x) u) ^ (2 : ℕ) ≤ (ν : ℝ) * inner ℝ u (hessian F x u) := by
    obtain ⟨hderiv, hsecond, hthird⟩ :=
      directionalSliceDerivativesAtZero_eq_ambientOwners (u := u) (hcontAt x hx)
    simpa only [hderiv, hsecond, hthird, hessianLocalNorm_def] using hslice x hx u
  exact ⟨hdom.contDiffOn_iff.mpr hcontAt, fun x hx u ↦ (hpointwise x hx u).1,
    fun x hx u ↦ (hpointwise x hx u).2.1, fun x hx u ↦ (hpointwise x hx u).2.2⟩

/-- If each directional slice of a pointwise `C³` field on an open set agrees near zero
with a self-concordant barrier of parameter `ν` on a symmetric open interval of positive radius,
the field is `C³` on the set and satisfies the Hessian, cubic local-norm, and gradient-square
bounds there. -/
theorem pointwise_bounds_of_directionalSlice_barriers
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {dom : Set E} {F : E → ℝ} {ν : NNReal} (hdom : IsOpen dom)
    (hcontAt :
      ∀ x ∈ dom, ContDiffAt ℝ 3 F x)
    (hsliceBarrier :
      ∀ x ∈ dom, ∀ u,
        ∃ ε > 0, ∃ ψ : ℝ → ℝ,
          directionalSlice F x u =ᶠ[nhds (0 : ℝ)] ψ ∧
          IsSelfConcordantBarrierOnWith (Set.Ioo (-ε) ε) ν ψ) :
    ContDiffOn ℝ 3 F dom ∧
      (∀ x ∈ dom, ∀ u,
        0 ≤ inner ℝ u (hessian F x u)) ∧
      (∀ x ∈ dom, ∀ u,
        |thirdDirectionalDerivative F x u| ≤
          2 * hessianLocalNorm F x u ^ (3 : ℕ)) ∧
      (∀ x ∈ dom, ∀ u,
        (inner ℝ (∇ F x) u) ^ (2 : ℕ) ≤
          (ν : ℝ) * inner ℝ u (hessian F x u)) := by
  apply pointwise_bounds_of_directionalSlice_bounds hdom hcontAt
  intro x hx u
  obtain ⟨ε, hεpos, ψ, heq, hbarrier⟩ := hsliceBarrier x hx u
  obtain ⟨_, hsecond, hthird, hgradSq⟩ :=
    IsSelfConcordantBarrierOnWith.deriv_bounds_at_zero hεpos hbarrier
  dsimp only
  rw [heq.deriv_eq, heq.iteratedDeriv_eq 2, heq.iteratedDeriv_eq 3]
  exact ⟨hsecond, hthird, hgradSq⟩

end ConvexAnalysis
