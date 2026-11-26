module

/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Algebra.BigOperators.Telescoping
import ReasLib.Analysis.Series.SummationByParts
public import ReasLib.Optimization.Algorithms.GradientDescent.Iteration
public import ReasLib.Optimization.BestValue.GradientNorm
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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
