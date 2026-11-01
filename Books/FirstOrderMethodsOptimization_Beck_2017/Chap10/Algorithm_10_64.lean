import ReasLib.Optimization.Algorithms.GradientDescent.AffineGradientMethod
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7

-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

#check (affine_gradient_step :
  (A : E →ₗ[ℝ] E) → (b : E) → (Lf2 : PosReal) → E →ᵃ[ℝ] E)

/- Algorithm 10.64: evaluating the affine-gradient step at `x` gives
`x - (1 / L_f^{(2)}) (A x + b)`. -/
#check (affine_gradient_step_apply :
  ∀ (A : E →ₗ[ℝ] E) (b : E) (Lf2 : PosReal) (x : E),
    affine_gradient_step A b Lf2 x = x - (Lf2⁻¹ : ℝ) • (A x + b))

#check (affine_gradient_method :
  (A : E →ₗ[ℝ] E) → (b : E) → (Lf2 : PosReal) → (x0 : E) → ℕ → E)

#check (affine_gradient_method_def :
  ∀ (A : E →ₗ[ℝ] E) (b : E) (Lf2 : PosReal) (x0 : E),
    affine_gradient_method A b Lf2 x0 =
      fun k ↦ Nat.iterate (affine_gradient_step A b Lf2) k x0)

#check (affine_gradient_method_zero :
  ∀ (A : E →ₗ[ℝ] E) (b : E) (Lf2 : PosReal) (x0 : E),
    affine_gradient_method A b Lf2 x0 0 = x0)

#check (affine_gradient_method_succ :
  ∀ (A : E →ₗ[ℝ] E) (b : E) (Lf2 : PosReal) (x0 : E) (k : ℕ),
    affine_gradient_method A b Lf2 x0 (k + 1) =
      affine_gradient_step A b Lf2 (affine_gradient_method A b Lf2 x0 k))

#check (affine_gradient_method_update :
  ∀ (A : E →ₗ[ℝ] E) (b : E) (Lf2 : PosReal) (x0 : E) (k : ℕ),
    affine_gradient_method A b Lf2 x0 (k + 1) =
      affine_gradient_method A b Lf2 x0 k -
        (Lf2⁻¹ : ℝ) • (A (affine_gradient_method A b Lf2 x0 k) + b))

end
