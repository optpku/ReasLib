import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_3
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_0629575f1d2d8aa46734bae7



-- Declarations for this item will be appended below by the statement pipeline.

universe u v

noncomputable section

section

variable {E : Type u} {Y : Type v}
variable [AddCommMonoid E] [Module ℝ E]
variable [AddCommGroup Y] [Module ℝ Y]

/- Definition 12.3 is `source-facing`: it introduces the equality-constrained Lagrangian for the
split model from Definition 12.2.

Domain sampling in the surrounding chapter/project identifies the relevant owners:
- `composite_model_objective` from Definition 10.2 as the canonical pointwise-sum owner, used here
  as the product objective `(x, z) ↦ f x + g z`;
- `fenchel_split_lagrangian` from Definition 4.8 as the nearby same-shape split-Lagrangian owner,
  confirming that the Chapter 12 Lagrangian itself should remain the source-facing primitive while
  its transpose/separation formulas stay derived bridge API;
- `dual_based_proximal_gradient_primal_optimal_value_eq_split_infimum` from Definition 12.2 as
  the source-facing bridge that identifies the same split reformulation at the primal-value level;
- `LinearMap.dualMap` together with the canonical dual evaluation pairing for the transpose term
  `Aᵀ y`.

Primitive data are therefore only the product objective and the constraint residual pairing. The
Lagrangian should therefore reuse the canonical product objective
`composite_model_objective (f ∘ Prod.fst) (g ∘ Prod.snd)` rather than rebuilding `f x + g z`
locally, while the transpose presentation remains a derived `bridge/view` theorem. -/

/-  Definition 12.3: the Lagrangian for the split model `min_{x,z} f x + g z` with constraint
`A x - z = 0` and dual variable `y ∈ Y*` is
`L(x, z; y) = f x + g z - ⟪y, A x - z⟫`, expressed using the canonical dual evaluation pairing. -/

def recovered_0
    (f : E → EReal) (g : Y → EReal) (A : E →ₗ[ℝ] Y)
    (x : E) (z : Y) (y : Module.Dual ℝ Y) : EReal :=
  composite_model_objective (f ∘ Prod.fst) (g ∘ Prod.snd) (x, z) - (y (A x - z) : EReal)

-- Proof sketch: unfold `dual_based_proximal_gradient_lagrangian`; the displayed formula is exactly
-- the defining split objective minus the equality-constraint pairing.
/-  Evaluating the Chapter 12 Lagrangian gives the split objective value minus the dual pairing of
the residual `A x - z`. -/

example : @recovered_0 = @_root_.dual_based_proximal_gradient_lagrangian := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (f : E → EReal) (g : Y → EReal) (A : E →ₗ[ℝ] Y)
    (x : E) (z : Y) (y : Module.Dual ℝ Y) :
    dual_based_proximal_gradient_lagrangian f g A x z y =
      composite_model_objective (f ∘ Prod.fst) (g ∘ Prod.snd) (x, z) -
        (y (A x - z) : EReal) := by
  first
  | exact _root_.dual_based_proximal_gradient_lagrangian_apply
  | exact _root_.dual_based_proximal_gradient_lagrangian_apply (f := f) (g := g) (A := A) (x := x) (z := z) (y := y)
  | solve | apply _root_.dual_based_proximal_gradient_lagrangian_apply <;> assumption

#print axioms recovered_1

theorem recovered_2
    (f : E → EReal) (g : Y → EReal) (A : E →ₗ[ℝ] Y)
    (x : E) (z : Y) (y : Module.Dual ℝ Y) :
    dual_based_proximal_gradient_lagrangian f g A x z y =
      (f x - ((A.dualMap y) x : EReal)) + (g z + (y z : EReal)) := by
  first
  | exact _root_.dual_based_proximal_gradient_lagrangian_eq_affine_split
  | exact _root_.dual_based_proximal_gradient_lagrangian_eq_affine_split (f := f) (g := g) (A := A) (x := x) (z := z) (y := y)
  | solve | apply _root_.dual_based_proximal_gradient_lagrangian_eq_affine_split <;> assumption

#print axioms recovered_2

theorem recovered_3
    (f : E → EReal) (g : Y → EReal) (A : E →ₗ[ℝ] Y)
    (x : E) (z : Y) (y : Module.Dual ℝ Y) :
    dual_based_proximal_gradient_lagrangian f g A x z y =
      f x + g z - ((A.dualMap y) x : EReal) + (y z : EReal) := by
  first
  | exact _root_.dual_based_proximal_gradient_lagrangian_eq_dualMap_form
  | exact _root_.dual_based_proximal_gradient_lagrangian_eq_dualMap_form (f := f) (g := g) (A := A) (x := x) (z := z) (y := y)
  | solve | apply _root_.dual_based_proximal_gradient_lagrangian_eq_dualMap_form <;> assumption

#print axioms recovered_3
end


end


end Recovery_F_0629575f1d2d8aa46734bae7
