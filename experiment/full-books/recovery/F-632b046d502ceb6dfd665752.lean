import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_632b046d502ceb6dfd665752



-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Definition 5.1 is `source-facing`: it introduces the chapter smoothness-on-a-set predicate.
Domain sampling shows that the `core/canonical` owners are mathlib's `DifferentiableAt`,
`LipschitzOnWith`, and `fderiv`. The gradient formulation is an inner-product `bridge/view`,
derived from this owner abstraction rather than stored as primitive data. -/

/-  Definition 5.1: a real-valued function is `L`-smooth on `D` when it is differentiable at every
point of `D` and its Fréchet derivative is `L`-Lipschitz on `D`. -/

def recovered_0 (f : E → ℝ) (D : Set E) (L : NNReal) : Prop :=
  (∀ x ∈ D, DifferentiableAt ℝ f x) ∧ LipschitzOnWith L (fderiv ℝ f) D

-- Proof sketch: unfold `is_l_smooth_on`, then rewrite `LipschitzOnWith` using
-- `lipschitzOnWith_iff_norm_sub_le`; the metric on continuous linear maps is induced by the
-- operator norm, so the Lipschitz condition becomes the displayed derivative estimate.
/-  An `L`-smooth function on `D` is equivalently differentiable at every point of `D` and
satisfies the textbook estimate `‖f'(x) - f'(y)‖ ≤ L ‖x - y‖` for all `x, y ∈ D`. -/

example : @recovered_0 = @_root_.is_l_smooth_on := rfl
#print axioms recovered_0

theorem recovered_1 {f : E → ℝ} {D : Set E} {L : NNReal} :
    is_l_smooth_on f D L ↔
      (∀ x ∈ D, DifferentiableAt ℝ f x) ∧
        ∀ x ∈ D, ∀ y ∈ D, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ (L : ℝ) * ‖x - y‖ := by
  first
  | exact _root_.is_l_smooth_on_iff
  | solve | apply _root_.is_l_smooth_on_iff <;> assumption

#print axioms recovered_1
end

section

open scoped Gradient

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- Proof sketch: combine `is_l_smooth_on_iff` with `DifferentiableAt.hasGradientAt`, which
-- identifies `fderiv ℝ f x` with `toDual ℝ E (∇ f x)` at differentiability points. Since
-- `gradient f = (toDual ℝ E).symm ∘ fderiv ℝ f` and `toDual ℝ E` is a linear isometry
-- equivalence, Lipschitz control of `fderiv ℝ f` on `D` is equivalent to Lipschitz control of the
-- canonical gradient field on `D`.
/-  In a real Hilbert space, `is_l_smooth_on` is equivalently differentiability on `D` together
with `L`-Lipschitz control of the canonical gradient field on `D`. -/

theorem recovered_2 {f : E → ℝ} {D : Set E} {L : NNReal} :
    is_l_smooth_on f D L ↔
      (∀ x ∈ D, DifferentiableAt ℝ f x) ∧ LipschitzOnWith L (∇ f) D := by
  first
  | exact _root_.is_l_smooth_on_iff_lipschitzOnWith_gradient
  | solve | apply _root_.is_l_smooth_on_iff_lipschitzOnWith_gradient <;> assumption

#print axioms recovered_2

theorem recovered_3 {f : E → ℝ} {D : Set E} {L : NNReal} :
    is_l_smooth_on f D L ↔
      (∀ x ∈ D, DifferentiableAt ℝ f x) ∧
        ∀ x ∈ D, ∀ y ∈ D,
          ‖∇ f x - ∇ f y‖ ≤ (L : ℝ) * ‖x - y‖ := by
  first
  | exact _root_.is_l_smooth_on_iff_forall_norm_sub_le
  | solve | apply _root_.is_l_smooth_on_iff_forall_norm_sub_le <;> assumption

#print axioms recovered_3
end


end


end Recovery_F_632b046d502ceb6dfd665752
