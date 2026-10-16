import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.ProxGradientLinearizationDefect
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_9714cdf729713ce4c5a0e93a



-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- This support owner extracts the reusable source-facing residual from Remark 10.17 so nearby
Chapter 10 items can depend on `ℓ[f, x, y]` without creating an import cycle with the downstream
gap theorem owner `fundamental_prox_grad_inequality`. -/

/-  The first-order linearization defect
`ℓ_f(x, y) = f(x) - f(y) - ⟪∇ f(y), x - y⟫` of the smooth term `f` at the base point `y`,
viewed as a totalized `EReal` expression on `E × interior (effective_domain f)`. -/

def recovered_0 (f : E → EReal) (x : E)
    (y : interior (effective_domain f)) : EReal :=
  f x - f (y : E) -
    (inner ℝ (∇ (fun z ↦ (f z).toReal) (y : E)) (x - (y : E)) : EReal)

/- Textbook bracket notation for the first-order residual `ℓ_f(x, y)`. -/

/-  Evaluating `ℓ[f, x, y]` expands to `f(x) - f(y) - ⟪∇ f(y), x - y⟫`. -/

example : @recovered_0 = @_root_.prox_gradient_linearization_defect := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (f : E → EReal) (x : E) (y : interior (effective_domain f)) :
    ℓ[f, x, y] =
      f x - f (y : E) -
        (inner ℝ (∇ (fun z ↦ (f z).toReal) (y : E)) (x - (y : E)) : EReal) := by
  first
  | exact _root_.prox_gradient_linearization_defect_eq
  | exact _root_.prox_gradient_linearization_defect_eq (f := f) (x := x) (y := y)
  | solve | apply _root_.prox_gradient_linearization_defect_eq <;> assumption

#print axioms recovered_1
end

end



end Recovery_F_9714cdf729713ce4c5a0e93a
