import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_3
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_18b94172e13fbba6d4d13492



-- Declarations for this item will be appended below by the statement pipeline.

universe u

open Filter
open scoped Topology

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]

/- Definition 8.3 is `source-facing` at the standard right-limit owner data
`Tendsto (𝓝[>] 0)`. In this item-file setting the notion is stated directly in those canonical
terms, rather than through an extra wrapper around auxiliary data. -/

/-  Definition 8.3: a nonzero vector `d` is a descent direction of `f` at `x` when the
directional derivative of `f` at `x` along `d` exists and is strictly negative. -/

def recovered_0 (f : E → EReal) (x d : E) : Prop :=
  d ≠ 0 ∧
    ∃ ℓ : EReal,
      Tendsto (fun α : ℝ ↦ (f (x + α • d) - f x) / (α : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 ℓ) ∧
        ℓ < 0

-- Proof sketch: unfold `is_descent_direction_at`; the statement is exactly the defining
-- right-limit characterization of a descent direction.
/-  A descent direction is equivalently a nonzero direction admitting a negative right-limit for
the directional difference quotient. -/

example : @recovered_0 = @_root_.is_descent_direction_at := rfl
#print axioms recovered_0

theorem recovered_1
    {f : E → EReal} {x d : E} :
    is_descent_direction_at f x d ↔
      d ≠ 0 ∧
        ∃ ℓ : EReal,
          Tendsto (fun α : ℝ ↦ (f (x + α • d) - f x) / (α : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 ℓ) ∧
            ℓ < 0 := by
  first
  | exact _root_.is_descent_direction_at_iff
  | solve | apply _root_.is_descent_direction_at_iff <;> assumption

#print axioms recovered_1
end



end Recovery_F_18b94172e13fbba6d4d13492
