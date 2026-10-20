module

public import ReasLib.Analysis.Calculus.LSmooth
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Definition 5.1: a real-valued function is `L`-smooth on `D` when it is differentiable at
 every point of `D` and its Fréchet derivative is `L`-Lipschitz on `D`. -/
#check (is_l_smooth_on : (E → ℝ) → Set E → NNReal → Prop)

/- Definition 5.1: L-smoothness is equivalent to differentiability and the operator-norm
 estimate for the difference of the Fréchet derivatives at every pair of points in `D`. -/
#check (is_l_smooth_on_iff : ∀ {f : E → ℝ} {D : Set E} {L : NNReal},
    is_l_smooth_on f D L ↔
      (∀ x ∈ D, DifferentiableAt ℝ f x) ∧
        ∀ x ∈ D, ∀ y ∈ D, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ (L : ℝ) * ‖x - y‖)

end

section

open scoped Gradient

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- Definition 5.1: in a real Hilbert space, L-smoothness is equivalent to differentiability
 at every point of `D` and L-Lipschitz continuity of the canonical gradient on `D`. -/
#check (is_l_smooth_on_iff_lipschitzOnWith_gradient : ∀ {f : E → ℝ} {D : Set E} {L : NNReal},
    is_l_smooth_on f D L ↔
      (∀ x ∈ D, DifferentiableAt ℝ f x) ∧ LipschitzOnWith L (∇ f) D)

/- Definition 5.1: in a real Hilbert space, L-smoothness is equivalent to differentiability
 and the gradient norm difference estimate for every pair of points in `D`. -/
#check (is_l_smooth_on_iff_forall_norm_sub_le : ∀ {f : E → ℝ} {D : Set E} {L : NNReal},
    is_l_smooth_on f D L ↔
      (∀ x ∈ D, DifferentiableAt ℝ f x) ∧
        ∀ x ∈ D, ∀ y ∈ D,
          ‖∇ f x - ∇ f y‖ ≤ (L : ℝ) * ‖x - y‖)

end
