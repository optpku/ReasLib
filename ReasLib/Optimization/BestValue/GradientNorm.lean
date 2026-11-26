module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

open scoped Gradient

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The minimum of `‖∇ f (x i)‖` along the iterate sequence `x` over the inclusive window
`k ≤ i ≤ T`, which is nonempty by `h`. The total gradient agrees with the ordinary gradient
at differentiable sample points and is zero at nondifferentiable sample points. -/
def minGradientNormAlongIterates (f : E → ℝ) (x : ℕ → E)
    (k T : ℕ) (h : k ≤ T) : ℝ :=
  (Finset.Icc k T).inf' (Finset.nonempty_Icc.2 h) (fun i ↦ ‖∇ f (x i)‖)

/-- The minimum sampled gradient norm is the finite infimum over the closed index interval
`Finset.Icc k T`. -/
@[simp] theorem minGradientNormAlongIterates_def (f : E → ℝ) (x : ℕ → E) (k T : ℕ)
    (h : k ≤ T) :
    minGradientNormAlongIterates f x k T h =
      (Finset.Icc k T).inf' (Finset.nonempty_Icc.2 h) (fun i ↦ ‖∇ f (x i)‖) := rfl

namespace minGradientNormAlongIterates

/-- The window minimum is bounded above by the gradient norm sampled at any index `i`
with `k ≤ i ≤ T`. -/
theorem le (f : E → ℝ) (x : ℕ → E)
    {k T i : ℕ} (h : k ≤ T) (hki : k ≤ i) (hiT : i ≤ T) :
    minGradientNormAlongIterates f x k T h ≤ ‖∇ f (x i)‖ := by
  rw [minGradientNormAlongIterates_def]
  exact Finset.inf'_le (fun j ↦ ‖∇ f (x j)‖) (Finset.mem_Icc.mpr ⟨hki, hiT⟩)

/-- Some index `i` in the window `k ≤ i ≤ T` attains the minimum sampled gradient norm. -/
theorem exists_eq (f : E → ℝ) (x : ℕ → E)
    {k T : ℕ} (h : k ≤ T) :
    ∃ i, k ≤ i ∧ i ≤ T ∧
      minGradientNormAlongIterates f x k T h = ‖∇ f (x i)‖ := by
  rcases (Finset.Icc k T).exists_mem_eq_inf' (Finset.nonempty_Icc.2 h)
      (fun i ↦ ‖∇ f (x i)‖) with ⟨i, hi, hmin⟩
  rcases Finset.mem_Icc.mp hi with ⟨hki, hiT⟩
  exact ⟨i, hki, hiT, hmin⟩

/-- The minimum sampled gradient norm over a nonempty window is nonnegative, since it
is attained by a gradient norm. -/
theorem nonneg (f : E → ℝ) (x : ℕ → E)
    {k T : ℕ} (h : k ≤ T) :
    0 ≤ minGradientNormAlongIterates f x k T h := by
  rcases exists_eq f x h with ⟨i, -, -, hi_eq⟩
  rw [hi_eq]
  exact norm_nonneg _

end minGradientNormAlongIterates
