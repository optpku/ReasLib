module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Algebra.BigOperators.Telescoping
import ReasLib.Analysis.Series.SummationByParts
public import ReasLib.Optimization.Algorithms.GradientDescent.Iteration
public import ReasLib.Optimization.Algorithms.GradientDescent.Armijo
import ReasLib.Optimization.Algorithms.GradientDescent.Descent
public import ReasLib.Optimization.LineSearch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
public import ReasLib.Optimization.BestValue.GradientNorm
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sufficient decrease and gradient norms

When each step decreases the objective by a fixed positive multiple
of the squared gradient norm, telescoping bounds the sum of squared
norms by the initial gap to a lower bound. This implies that the
gradients tend to zero and gives an inverse-square-root bound on
the smallest gradient norm in a finite prefix.

For a smooth objective, the module establishes sufficient decrease
for fixed steps strictly between zero and `2 / L`, exact line search,
and two-sided Armijo backtracking with the specified minimal exponent.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Chapter 1.
-/

public section

open scoped BigOperators Gradient

namespace GradientDescent

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} {L ω fStar : ℝ}
variable (stepSize : ℕ → ℝ) (x0 : E)

/-- Under sufficient decrease with coefficient `ω / L`, the scaled sum of squared gradient
norms through iterate `N` is at most the objective drop to iterate `N + 1`. That drop
is at most the initial objective gap to any lower bound `fLower`. -/
theorem sum_grad_norm_sq_le_gap_of_lower_bound
    {fLower : ℝ}
    (hdesc :
      ∀ k : ℕ,
        (ω / L) * ‖∇ f (gradient_method f stepSize x0 k)‖ ^ (2 : ℕ) ≤
          f (gradient_method f stepSize x0 k) - f (gradient_method f stepSize x0 (k + 1)))
    (hfLower : fLower ∈ lowerBounds (Set.range f))
    (N : ℕ) :
    ((ω / L) * ∑ k ∈ Finset.range (N + 1), ‖∇ f (gradient_method f stepSize x0 k)‖ ^ (2 : ℕ)) ≤
        f x0 - f (gradient_method f stepSize x0 (N + 1)) ∧
      f x0 - f (gradient_method f stepSize x0 (N + 1)) ≤ f x0 - fLower := by
  constructor
  · rw [Finset.mul_sum]
    simpa only [gradient_method_zero] using
      (Finset.sum_range_le_of_term_le_sub
        (a := fun k ↦ (ω / L) * ‖∇ f (gradient_method f stepSize x0 k)‖ ^ (2 : ℕ))
        (b := fun k ↦ f (gradient_method f stepSize x0 k)) (N := N + 1)
        (fun k _ ↦ hdesc k))
  · exact sub_le_sub_left (hfLower ⟨_, rfl⟩) _

/-- Under sufficient decrease with coefficient `ω / L`, the scaled sum of squared gradient
norms through iterate `N` is at most the objective drop to iterate `N + 1`, which is
at most the initial objective gap to the exact infimum `fStar`. -/
theorem sum_grad_norm_sq_le_gap_of_isGLB
    (hdesc :
      ∀ k : ℕ,
        (ω / L) * ‖∇ f (gradient_method f stepSize x0 k)‖ ^ (2 : ℕ) ≤
          f (gradient_method f stepSize x0 k) - f (gradient_method f stepSize x0 (k + 1)))
    (hfStar : IsGLB (Set.range f) fStar)
    (N : ℕ) :
    ((ω / L) * ∑ k ∈ Finset.range (N + 1), ‖∇ f (gradient_method f stepSize x0 k)‖ ^ (2 : ℕ)) ≤
        f x0 - f (gradient_method f stepSize x0 (N + 1)) ∧
      f x0 - f (gradient_method f stepSize x0 (N + 1)) ≤ f x0 - fStar := by
  -- Specialize the lower-bound telescope to the exact infimum witness `hfStar.1`.
  simpa using
    sum_grad_norm_sq_le_gap_of_lower_bound
      (stepSize := stepSize) (x0 := x0) (f := f) (L := L) (ω := ω) hdesc
      hfStar.1 N

/-- If the objective is bounded below and the gradient method has sufficient decrease with
coefficient `ω / L` for positive `ω` and `L`, the gradient vectors converge to zero.
The scaled squared gradient norms are summable by telescoping the objective decreases. -/
theorem tendsto_gradient_zero_of_sufficient_decrease
    (hL : 0 < L) (hω : 0 < ω)
    (hdesc :
      ∀ k : ℕ,
        (ω / L) * ‖∇ f (gradient_method f stepSize x0 k)‖ ^ (2 : ℕ) ≤
          f (gradient_method f stepSize x0 k) - f (gradient_method f stepSize x0 (k + 1)))
    (hbelow : BddBelow (Set.range f)) :
    Filter.Tendsto (fun k : ℕ ↦ ∇ f (gradient_method f stepSize x0 k)) Filter.atTop (nhds 0) := by
  rcases hbelow with ⟨fLower, hfLower⟩
  let a : ℕ → ℝ := fun k ↦ (ω / L) * ‖∇ f (gradient_method f stepSize x0 k)‖ ^ (2 : ℕ)
  have ha_nonneg : ∀ k, 0 ≤ a k := by
    intro k
    dsimp [a]
    positivity
  have hsummable_a : Summable a :=
    Real.summable_of_nonneg_of_le_sub (V := fun k ↦ f (gradient_method f stepSize x0 k))
      (fun k ↦ hfLower ⟨_, rfl⟩) ha_nonneg hdesc
  have hsummable_sq : Summable (fun k : ℕ ↦ ‖∇ f (gradient_method f stepSize x0 k)‖ ^ (2 : ℕ)) := by
    -- Remove the positive constant factor from the summable sequence.
    exact
      (summable_mul_left_iff (show ω / L ≠ 0 by exact div_ne_zero (ne_of_gt hω) (ne_of_gt hL))).1
        hsummable_a
  have hsq_zero :
      Filter.Tendsto (fun k : ℕ ↦ ‖∇ f (gradient_method f stepSize x0 k)‖ ^ (2 : ℕ)) Filter.atTop (nhds 0) :=
    hsummable_sq.tendsto_atTop_zero
  have hnorm_zero :
      Filter.Tendsto (fun k : ℕ ↦ ‖∇ f (gradient_method f stepSize x0 k)‖) Filter.atTop (nhds 0) := by
    -- Taking square roots converts convergence of squared norms into convergence of norms.
    have hsqrt_zero :
        Filter.Tendsto (fun k : ℕ ↦ Real.sqrt (‖∇ f (gradient_method f stepSize x0 k)‖ ^ (2 : ℕ)))
          Filter.atTop (nhds (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using hsqrt_zero
  exact (tendsto_zero_iff_norm_tendsto_zero).2 hnorm_zero

/-- The minimum gradient norm over iterates `0` through `N` is nonnegative because it
is attained by a sampled gradient norm. -/
lemma min_grad_norm_nonneg
    (N : ℕ) :
    0 ≤ minGradientNormAlongIterates f (gradient_method f stepSize x0) 0 N (Nat.zero_le N) := by
  rcases minGradientNormAlongIterates.exists_eq f (gradient_method f stepSize x0)
    (Nat.zero_le N) with ⟨i, -, -, hEq⟩
  rw [hEq]
  exact norm_nonneg _

/-- The square of the minimum gradient norm over iterates `0` through `N`, multiplied by
`N + 1`, is at most the sum of the squared gradient norms over that prefix. -/
lemma mul_min_grad_norm_sq_le_sum
    (N : ℕ) :
    (N + 1 : ℝ) *
        minGradientNormAlongIterates f (gradient_method f stepSize x0) 0 N (Nat.zero_le N) ^ (2 : ℕ) ≤
      ∑ k ∈ Finset.range (N + 1), ‖∇ f (gradient_method f stepSize x0 k)‖ ^ (2 : ℕ) := by
  let m := minGradientNormAlongIterates f (gradient_method f stepSize x0) 0 N (Nat.zero_le N)
  have hmin_nonneg : 0 ≤ m :=
    min_grad_norm_nonneg (stepSize := stepSize) (x0 := x0) (f := f) N
  have hpointwise :
      ∀ k ∈ Finset.range (N + 1),
        m ^ (2 : ℕ) ≤ ‖∇ f (gradient_method f stepSize x0 k)‖ ^ (2 : ℕ) := by
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hle :
        m ≤ ‖∇ f (gradient_method f stepSize x0 k)‖ :=
      minGradientNormAlongIterates.le f (gradient_method f stepSize x0) (Nat.zero_le N)
        (Nat.zero_le k) hkN
    exact (sq_le_sq₀ hmin_nonneg (norm_nonneg _)).2 hle
  -- Sum the pointwise squared bounds over the whole window.
  have hsum :
      ∑ k ∈ Finset.range (N + 1), m ^ (2 : ℕ) ≤
        ∑ k ∈ Finset.range (N + 1), ‖∇ f (gradient_method f stepSize x0 k)‖ ^ (2 : ℕ) :=
    Finset.sum_le_sum hpointwise
  simpa [m] using hsum

/-- Under sufficient decrease with coefficient `ω / L` for positive `ω` and `L`, the
minimum gradient norm through iterate `N` is bounded by the square root of
`L * (f x0 - fLower) / (ω * (N + 1))` for any objective lower bound `fLower`.
The squared minimum is at most the average of the squared norms, and telescoping
bounds that average. -/
theorem min_grad_norm_le_sqrt_of_lower_bound
    {fLower : ℝ}
    (hL : 0 < L) (hω : 0 < ω)
    (hdesc :
      ∀ k : ℕ,
        (ω / L) * ‖∇ f (gradient_method f stepSize x0 k)‖ ^ (2 : ℕ) ≤
          f (gradient_method f stepSize x0 k) - f (gradient_method f stepSize x0 (k + 1)))
    (hfLower : fLower ∈ lowerBounds (Set.range f))
    (N : ℕ) :
    minGradientNormAlongIterates f (gradient_method f stepSize x0) 0 N (Nat.zero_le N) ≤
      Real.sqrt ((L * (f x0 - fLower)) / (ω * (N + 1 : ℝ))) := by
  let m := minGradientNormAlongIterates f (gradient_method f stepSize x0) 0 N (Nat.zero_le N)
  have hgap_nonneg : 0 ≤ f x0 - fLower := by
    exact sub_nonneg.mpr (hfLower ⟨x0, by simp⟩)
  have hpair :=
    sum_grad_norm_sq_le_gap_of_lower_bound
      (stepSize := stepSize) (x0 := x0) (f := f) (L := L) (ω := ω) hdesc
      hfLower N
  have hsum_sq_le :
      ∑ k ∈ Finset.range (N + 1), ‖∇ f (gradient_method f stepSize x0 k)‖ ^ (2 : ℕ) ≤
        (L / ω) * (f x0 - fLower) := by
    have hscaled : (ω / L) * ∑ k ∈ Finset.range (N + 1), ‖∇ f (gradient_method f stepSize x0 k)‖ ^ (2 : ℕ) ≤
        f x0 - fLower :=
      hpair.1.trans hpair.2
    have hdiv :
        ∑ k ∈ Finset.range (N + 1), ‖∇ f (gradient_method f stepSize x0 k)‖ ^ (2 : ℕ) ≤
          (f x0 - fLower) / (ω / L) := by
      exact (le_div_iff₀ (div_pos hω hL)).2 (by simpa only [mul_comm] using hscaled)
    have hrewrite : (f x0 - fLower) / (ω / L) = (L / ω) * (f x0 - fLower) := by
      field_simp [ne_of_gt hL, ne_of_gt hω]
    rwa [hrewrite] at hdiv
  have hsq :
      m ^ (2 : ℕ) ≤ ((L * (f x0 - fLower)) / ω) / (N + 1 : ℝ) := by
    apply (le_div_iff₀ (by positivity : 0 < (N + 1 : ℝ))).2
    calc
      m ^ (2 : ℕ) * (N + 1 : ℝ) = (N + 1 : ℝ) * m ^ (2 : ℕ) := by ring
      _ ≤ ∑ k ∈ Finset.range (N + 1), ‖∇ f (gradient_method f stepSize x0 k)‖ ^ (2 : ℕ) :=
        mul_min_grad_norm_sq_le_sum
          (stepSize := stepSize) (x0 := x0) (f := f) N
      _ ≤ (L / ω) * (f x0 - fLower) := hsum_sq_le
      _ = (L * (f x0 - fLower)) / ω := by
        field_simp [ne_of_gt hω]
  have hsq' :
      m ^ (2 : ℕ) ≤ (L * (f x0 - fLower)) / (ω * (N + 1 : ℝ)) := by
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hsq
  have hmin_nonneg : 0 ≤ m :=
    min_grad_norm_nonneg (stepSize := stepSize) (x0 := x0) (f := f) N
  have hrhs_nonneg : 0 ≤ (L * (f x0 - fLower)) / (ω * (N + 1 : ℝ)) := by
    positivity
  -- Apply the square-root monotonicity step to the squared estimate.
  exact (Real.le_sqrt hmin_nonneg hrhs_nonneg).2 hsq'

/-- Under sufficient decrease with coefficient `ω / L` for positive `ω` and `L`, the
minimum gradient norm through iterate `N` is bounded by the square root of
`L * (f x0 - fStar) / (ω * (N + 1))`, where `fStar` is the exact infimum. -/
theorem min_grad_norm_le_sqrt_of_isGLB
    (hfStar : IsGLB (Set.range f) fStar)
    (hL : 0 < L) (hω : 0 < ω)
    (hdesc :
      ∀ k : ℕ,
        (ω / L) * ‖∇ f (gradient_method f stepSize x0 k)‖ ^ (2 : ℕ) ≤
          f (gradient_method f stepSize x0 k) - f (gradient_method f stepSize x0 (k + 1)))
    (N : ℕ) :
    minGradientNormAlongIterates f (gradient_method f stepSize x0) 0 N (Nat.zero_le N) ≤
      Real.sqrt ((L * (f x0 - fStar)) / (ω * (N + 1 : ℝ))) := by
  -- The exact-infimum rate bound is the lower-bound companion theorem with the GLB witness.
  simpa using
    min_grad_norm_le_sqrt_of_lower_bound
      (stepSize := stepSize) (x0 := x0) (f := f) (L := L) (ω := ω) hL hω hdesc hfStar.1 N

end GradientDescent

namespace GradientDescent

section SmoothObjective

open InnerProductSpace

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {L : NNReal} {f : E → ℝ} {x0 : E}

/-- Each reciprocal-step iterate of an objective with an everywhere witnessed
`L`-Lipschitz gradient decreases the objective by at least `(1/2)/L` times the
squared gradient norm at that iterate, provided `L > 0`. -/
theorem value_drop_ge_of_inv_step
    (hgrad : ∀ x : E, HasGradientAt f (∇ f x) x)
    (hgrad_lipschitz : LipschitzWith L (∇ f)) (x0 : E) (hL : 0 < (L : ℝ)) (k : ℕ) :
    let traj := gradient_method f (fun _ ↦ 1 / (L : ℝ)) x0
    ((1 / 2 : ℝ) / (L : ℝ)) * ‖∇ f (traj k)‖ ^ 2 ≤ f (traj k) - f (traj (k + 1)) := by
  dsimp only
  rw [gradient_method_succ]
  have h := gradient_step_value_descent_of_lipschitzGradient f hL
    (fun x ↦ (hgrad x).differentiableAt) hgrad_lipschitz
    (gradient_method f (fun _ ↦ 1 / (L : ℝ)) x0 k)
  rw [div_div]
  linarith

/-- For a C¹ objective with an `L`-Lipschitz gradient, gradient descent with any real
constant step `h` has objective drop at least `h * (1 - L * h / 2)` times the squared
gradient norm at each iterate. -/
theorem value_drop_ge_of_const_step (h : ℝ)
    (hf : ContDiff ℝ 1 f)
    (hgrad : LipschitzWith L (∇ f))
    (k : ℕ) :
    f (gradient_method f (fun _ ↦ h) x0 k) -
      f (gradient_method f (fun _ ↦ h) x0 (k + 1)) ≥
      (h * (1 - ((L : ℝ) * h) / 2)) * ‖∇ f (gradient_method f (fun _ ↦ h) x0 k)‖ ^ (2 : ℕ) := by
  apply le_sub_comm.mp
  rw [gradient_method_succ]
  exact gradient_step_value_decrease_of_contDiffOne_withLipschitzGradient
    hf hgrad (gradient_method f (fun _ ↦ h) x0 k) h

/-- The descent coefficient is nonnegative for a constant step in the inclusive range
`0 ≤ α ≤ 2 / L`. -/
private lemma step_factor_nonneg {α : ℝ}
    (hα_nonneg : 0 ≤ α) (hα_le : α ≤ 2 / (L : ℝ)) :
    0 ≤ α * (1 - ((L : ℝ) * α) / 2) := by
  by_cases hL0 : (L : ℝ) = 0
  · have hα_nonpos : α ≤ 0 := by
      simpa [hL0] using hα_le
    have hα_eq : α = 0 := le_antisymm hα_nonpos hα_nonneg
    simp [hα_eq]
  · have hL_pos : 0 < (L : ℝ) := lt_of_le_of_ne L.2 (Ne.symm hL0)
    have hmul : (L : ℝ) * α ≤ 2 := by
      simpa only [mul_comm] using (le_div_iff₀ hL_pos).mp hα_le
    have hscale_nonneg : 0 ≤ 1 - ((L : ℝ) * α) / 2 := by
      nlinarith
    exact mul_nonneg hα_nonneg hscale_nonneg

/-- For a C¹ objective `f` with an `L`-Lipschitz gradient, the objective values along
gradient descent from `x0` with constant step `0 ≤ α ≤ 2 / L` form an antitone sequence. -/
theorem value_antitone_of_const_step (f : E → ℝ) {L : NNReal} {α : ℝ} (x0 : E)
    (hf_C1 : ContDiff ℝ 1 f) (hgrad : LipschitzWith L (∇ f))
    (hα_nonneg : 0 ≤ α) (hα_le : α ≤ 2 / (L : ℝ)) :
    Antitone (fun k ↦ f (gradient_method f (fun _ ↦ α) x0 k)) := by
  refine antitone_nat_of_succ_le ?_
  intro k
  have hdrop := value_drop_ge_of_const_step (x0 := x0) α hf_C1 hgrad k
  have hterm_nonneg :
      0 ≤ (α * (1 - ((L : ℝ) * α) / 2)) *
        ‖∇ f (gradient_method f (fun _ ↦ α) x0 k)‖ ^ (2 : ℕ) :=
    mul_nonneg (step_factor_nonneg hα_nonneg hα_le) (by positivity)
  exact sub_nonneg.mp (hterm_nonneg.trans hdrop)

/-- For a C¹ objective `f` with an `L`-Lipschitz gradient and constant step
`0 ≤ α ≤ 2 / L`, the objective at iterate `k + 1` is at most its value at iterate `k`. -/
theorem value_nonincreasing_step_of_const_step (f : E → ℝ) {L : NNReal} {α : ℝ} (x0 : E)
    (hf_C1 : ContDiff ℝ 1 f) (hgrad : LipschitzWith L (∇ f))
    (hα_nonneg : 0 ≤ α) (hα_le : α ≤ 2 / (L : ℝ)) (k : ℕ) :
    f (gradient_method f (fun _ ↦ α) x0 (k + 1)) ≤
      f (gradient_method f (fun _ ↦ α) x0 k) :=
  value_antitone_of_const_step f x0 hf_C1 hgrad hα_nonneg hα_le (Nat.le_succ k)

/-- For a C¹ objective with an `L`-Lipschitz gradient and constant step `0 < h < 2 / L`,
one positive `ω` works at every iterate: the objective drop is at least `ω / L` times
the squared gradient norm. -/
theorem exists_sufficient_decrease_of_const_step (h : ℝ)
    (hf : ContDiff ℝ 1 f)
    (hgrad : LipschitzWith L (∇ f))
    (hh0 : 0 < h)
    (hh1 : h < 2 / (L : ℝ)) :
    ∃ ω > 0, ∀ k : ℕ,
      (ω / (L : ℝ)) * ‖∇ f (gradient_method f (fun _ ↦ h) x0 k)‖ ^ (2 : ℕ) ≤
        f (gradient_method f (fun _ ↦ h) x0 k) -
          f (gradient_method f (fun _ ↦ h) x0 (k + 1)) := by
  have hL : 0 < (L : ℝ) := by
    refine lt_of_le_of_ne L.2 ?_
    intro hzero
    simp [← hzero] at hh1
    exact (not_lt_of_ge hh0.le) hh1
  have hhL := (lt_div_iff₀ hL).mp hh1
  have hcoeff : 0 < 1 - (L : ℝ) * h / 2 := by nlinarith
  refine ⟨(L : ℝ) * h * (1 - (L : ℝ) * h / 2), mul_pos (mul_pos hL hh0) hcoeff, ?_⟩
  intro k
  have hω : ((L : ℝ) * h * (1 - (L : ℝ) * h / 2)) / (L : ℝ) =
      h * (1 - (L : ℝ) * h / 2) := by
    field_simp [hL.ne']
  rw [hω]
  exact value_drop_ge_of_const_step (x0 := x0) h hf hgrad k

/-- For a C¹ objective with an `L`-Lipschitz gradient, the constant schedule `2 * α / L`
has objective drop at least `(2 / L) * α * (1 - α)` times the squared gradient norm
at each iterate, for any real `α`. -/
theorem value_drop_ge_of_scaled_inv_step {α : ℝ}
    (hf : ContDiff ℝ 1 f)
    (hgrad : LipschitzWith L (∇ f))
    (k : ℕ) :
    f (gradient_method f (fun _ ↦ (2 * α) / (L : ℝ)) x0 k) -
      f (gradient_method f (fun _ ↦ (2 * α) / (L : ℝ)) x0 (k + 1)) ≥
      (((2 : ℝ) / (L : ℝ)) * α * (1 - α)) *
        ‖∇ f (gradient_method f (fun _ ↦ (2 * α) / (L : ℝ)) x0 k)‖ ^ (2 : ℕ) := by
  have hconst :=
    value_drop_ge_of_const_step (x0 := x0) ((2 * α) / (L : ℝ)) hf hgrad k
  by_cases hL : (L : ℝ) = 0
  · simpa [hL] using hconst
  · have hcoeff :
        ((2 * α) / (L : ℝ)) * (1 - (L : ℝ) * ((2 * α) / (L : ℝ)) / 2) =
          (2 / (L : ℝ)) * α * (1 - α) := by
      field_simp [hL]
    rwa [hcoeff] at hconst

/-- For a C¹ objective with an `L`-Lipschitz gradient, exact minimization along the
negative-gradient ray over nonnegative steps gives objective drop at least
`1 / (2 * L)` times the squared gradient norm at each iterate. -/
theorem value_drop_ge_of_exact_line_search {stepSize : ℕ → ℝ}
    (hf : ContDiff ℝ 1 f)
    (hgrad : LipschitzWith L (∇ f))
    (hexact : SatisfiesExactLineSearchAlong f (gradient_method f stepSize x0)
      ((∇ f) ∘ gradient_method f stepSize x0) stepSize)
    (k : ℕ) :
    f (gradient_method f stepSize x0 k) -
      f (gradient_method f stepSize x0 (k + 1)) ≥
      (1 / (2 * (L : ℝ))) * ‖∇ f (gradient_method f stepSize x0 k)‖ ^ (2 : ℕ) := by
  let x := gradient_method f stepSize x0 k
  have hmin := hexact.isMinOn k
  rw [isMinOn_iff] at hmin
  change (1 / (2 * (L : ℝ))) * ‖∇ f x‖ ^ (2 : ℕ) ≤
    f x - f (gradient_method f stepSize x0 (k + 1))
  rw [gradient_method_succ]
  change _ ≤ f x - f (x - stepSize k • ∇ f x)
  by_cases hL : (L : ℝ) = 0
  · have hcmp : f (x - stepSize k • ∇ f x) ≤ f x := by
      simpa only [Function.comp_apply, zero_smul, sub_zero] using
        hmin 0 (Set.mem_Ici.mpr le_rfl)
    simpa [hL] using sub_nonneg.mpr hcmp
  · have htrial : 1 / (L : ℝ) ∈ Set.Ici (0 : ℝ) :=
      Set.mem_Ici.mpr (one_div_nonneg.mpr L.2)
    have hcmp : f (x - stepSize k • ∇ f x) ≤ f (x - (1 / (L : ℝ)) • ∇ f x) :=
      hmin _ htrial
    have hstep :=
      gradient_step_value_decrease_of_contDiffOne_withLipschitzGradient hf hgrad x (1 / (L : ℝ))
    have hcoeff : (1 / (L : ℝ)) * (1 - (L : ℝ) * (1 / (L : ℝ)) / 2) =
        1 / (2 * (L : ℝ)) := by
      field_simp [hL]
      ring
    rw [hcoeff] at hstep
    exact le_sub_comm.mp (hcmp.trans hstep)

/-- For a C¹ objective with an `L`-Lipschitz gradient, exact minimization along the
negative-gradient ray over nonnegative steps gives a uniform sufficient-decrease
coefficient `ω / L` with `ω > 0`. The choice `ω = 1 / 2` works at every iterate. -/
theorem exists_sufficient_decrease_of_exact_line_search {stepSize : ℕ → ℝ}
    (hf : ContDiff ℝ 1 f)
    (hgrad : LipschitzWith L (∇ f))
    (hexact : SatisfiesExactLineSearchAlong f (gradient_method f stepSize x0)
      ((∇ f) ∘ gradient_method f stepSize x0) stepSize) :
    ∃ ω > 0, ∀ k : ℕ,
      (ω / (L : ℝ)) * ‖∇ f (gradient_method f stepSize x0 k)‖ ^ (2 : ℕ) ≤
        f (gradient_method f stepSize x0 k) -
          f (gradient_method f stepSize x0 (k + 1)) := by
  refine ⟨(1 / 2 : ℝ), by norm_num, ?_⟩
  intro k
  have hcoeff : (1 / 2 : ℝ) / (L : ℝ) = 1 / (2 * (L : ℝ)) := by rw [div_div]
  rw [hcoeff]
  exact value_drop_ge_of_exact_line_search hf hgrad hexact k

/-- For a C¹ objective with an `L`-Lipschitz gradient, a schedule satisfying the
two-sided Armijo rule has step at least `(2 / L) * (1 - β)` at each iterate where
the gradient is nonzero. The upper Armijo comparison and the quadratic descent
estimate give the lower bound on the accepted step. -/
theorem step_lower_bound_of_armijo {t : ℕ → ℝ} {α β : ℝ}
    (hf : ContDiff ℝ 1 f)
    (hgrad : LipschitzWith L (∇ f))
    (hArmijo : SatisfiesArmijoRule f t x0 α β)
    (k : ℕ)
    (hgradk : ∇ f (gradient_method f t x0 k) ≠ 0) :
    (2 / (L : ℝ)) * (1 - β) ≤ t k := by
  have hpos := hArmijo.stepSize_pos k
  by_cases hL : (L : ℝ) = 0
  · simpa [hL] using hpos.le
  · let x := gradient_method f t x0 k
    have hdisp : x - gradient_method f t x0 (k + 1) = t k • ∇ f x := by
      rw [gradient_method_succ]
      exact sub_sub_cancel _ _
    have hupp := hArmijo.upperBound k
    change f x - f (gradient_method f t x0 (k + 1)) ≤
      β * inner ℝ (∇ f x) (x - gradient_method f t x0 (k + 1)) at hupp
    rw [hdisp, inner_smul_right, real_inner_self_eq_norm_sq, ← mul_assoc] at hupp
    have hdrop : (t k * (1 - (L : ℝ) * t k / 2)) * ‖∇ f x‖ ^ (2 : ℕ) ≤
        f x - f (gradient_method f t x0 (k + 1)) := by
      apply le_sub_comm.mp
      rw [gradient_method_succ]
      exact gradient_step_value_decrease_of_contDiffOne_withLipschitzGradient hf hgrad x (t k)
    have hnormsq : 0 < ‖∇ f x‖ ^ (2 : ℕ) :=
      pow_pos (norm_pos_iff.mpr hgradk) _
    have hscaled := le_of_mul_le_mul_right (hdrop.trans hupp) hnormsq
    rw [mul_comm β (t k)] at hscaled
    have hcoeff := le_of_mul_le_mul_left hscaled hpos
    have hLpos : 0 < (L : ℝ) := lt_of_le_of_ne L.2 (Ne.symm hL)
    rw [div_mul_eq_mul_div, div_le_iff₀ hLpos]
    linarith only [hcoeff]

/-- For a C¹ objective with an `L`-Lipschitz gradient, suppose the steps
`β ^ armijoIndex k` satisfy the two-sided Armijo rule with `0 < α < β < 1` and
each smaller exponent fails the lower Armijo comparison. The objective drop is at
least `(2 / L) * α * (1 - β)` times the squared gradient norm at each iterate.
The upper comparison bounds the accepted step at a nonstationary iterate, and the
lower comparison then gives the objective-drop bound. These comparisons already
suffice for the estimate. -/
theorem value_drop_ge_of_armijo_backtracking {α β : ℝ} (armijoIndex : ℕ → ℕ)
    (hf : ContDiff ℝ 1 f)
    (hgrad : LipschitzWith L (∇ f))
    (hArmijo : SatisfiesArmijoRule f (fun k ↦ β ^ armijoIndex k) x0 α β)
    (hminimal :
      ∀ ⦃k j : ℕ⦄, j < armijoIndex k →
        let x := gradient_method f (fun i ↦ β ^ armijoIndex i) x0 k
        f (x - β ^ j • ∇ f x) > f x - α * β ^ j * ‖∇ f x‖ ^ (2 : ℕ))
    (k : ℕ) :
    f (gradient_method f (fun k ↦ β ^ armijoIndex k) x0 k) -
      f (gradient_method f (fun k ↦ β ^ armijoIndex k) x0 (k + 1)) ≥
      (((2 : ℝ) / (L : ℝ)) * α * (1 - β)) *
        ‖∇ f (gradient_method f (fun k ↦ β ^ armijoIndex k) x0 k)‖ ^ (2 : ℕ) := by
  -- The two-sided accepted-step comparisons already suffice for this bound.
  let _ := hminimal
  let t : ℕ → ℝ := fun j ↦ β ^ armijoIndex j
  let x := gradient_method f t x0 k
  change ((2 / (L : ℝ)) * α * (1 - β)) * ‖∇ f x‖ ^ (2 : ℕ) ≤
    f x - f (gradient_method f t x0 (k + 1))
  by_cases hgradk : ∇ f x = 0
  · rw [gradient_method_succ]
    change _ ≤ f x - f (x - t k • ∇ f x)
    simp [hgradk]
  · have hstep := step_lower_bound_of_armijo hf hgrad hArmijo k hgradk
    have hdisp : x - gradient_method f t x0 (k + 1) = t k • ∇ f x := by
      rw [gradient_method_succ]
      exact sub_sub_cancel _ _
    have hlow := hArmijo.lowerBound k
    change α * inner ℝ (∇ f x) (x - gradient_method f t x0 (k + 1)) ≤
      f x - f (gradient_method f t x0 (k + 1)) at hlow
    rw [hdisp, inner_smul_right, real_inner_self_eq_norm_sq, ← mul_assoc] at hlow
    have hcoeff := mul_le_mul_of_nonneg_left hstep hArmijo.alpha_pos.le
    have hscaled := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖∇ f x‖)
    exact (by simpa only [mul_assoc, mul_left_comm, mul_comm] using hscaled :
      ((2 / (L : ℝ)) * α * (1 - β)) * ‖∇ f x‖ ^ (2 : ℕ) ≤
        (α * t k) * ‖∇ f x‖ ^ (2 : ℕ)).trans hlow

/-- For a C¹ objective with an `L`-Lipschitz gradient, geometric steps
`β ^ armijoIndex k` satisfying the two-sided Armijo rule with `0 < α < β < 1`
and rejecting every smaller exponent give uniform sufficient decrease with
coefficient `ω / L`. The choice `ω = 2 * α * (1 - β)` is positive and works
at every iterate. -/
theorem exists_sufficient_decrease_of_armijo_backtracking {α β : ℝ} (armijoIndex : ℕ → ℕ)
    (hf : ContDiff ℝ 1 f)
    (hgrad : LipschitzWith L (∇ f))
    (hArmijo : SatisfiesArmijoRule f (fun k ↦ β ^ armijoIndex k) x0 α β)
    (hminimal :
      ∀ ⦃k j : ℕ⦄, j < armijoIndex k →
        let x := gradient_method f (fun i ↦ β ^ armijoIndex i) x0 k
        f (x - β ^ j • ∇ f x) > f x - α * β ^ j * ‖∇ f x‖ ^ (2 : ℕ)) :
    ∃ ω > 0, ∀ k : ℕ,
      (ω / (L : ℝ)) * ‖∇ f (gradient_method f (fun k ↦ β ^ armijoIndex k) x0 k)‖ ^ (2 : ℕ) ≤
        f (gradient_method f (fun k ↦ β ^ armijoIndex k) x0 k) -
          f (gradient_method f (fun k ↦ β ^ armijoIndex k) x0 (k + 1)) := by
  refine ⟨2 * α * (1 - β), mul_pos (mul_pos (by norm_num) hArmijo.alpha_pos)
    (sub_pos.mpr hArmijo.beta_lt_one), ?_⟩
  intro k
  have hcoeff : (2 * α * (1 - β)) / (L : ℝ) = (2 / (L : ℝ)) * α * (1 - β) := by
    simp only [div_eq_mul_inv]
    ring
  rw [hcoeff]
  exact value_drop_ge_of_armijo_backtracking armijoIndex hf hgrad hArmijo hminimal k

end SmoothObjective

end GradientDescent
