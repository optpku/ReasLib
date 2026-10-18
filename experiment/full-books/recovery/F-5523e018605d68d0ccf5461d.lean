import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Proposition_6_2_3
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_5523e018605d68d0ccf5461d





-- Declarations for this item will be appended below by the statement pipeline.

open Matrix
open scoped RealInnerProductSpace

noncomputable section

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "E" => EuclideanSpace ℝ ι

/- Proposition 6.2.3 is `source-facing` in the Euclidean proximal domain.

- `core/canonical`: the Chapter 6 proximal owner `prox[...]`;
- `bridge/view`: the Chapter 5 coordinate owner `quadratic_affine_function_on_lp (2 : ENNReal)`
  and mathlib's Euclidean matrix action `Matrix.toEuclideanLin`;
- primitive data: the matrix `A`, the Euclidean linear coefficient `b`, and the base point `x`.

The coordinate model from Chapter 5 remains the canonical construction of the quadratic-affine
function, but the public proposition should expose only the intrinsic Euclidean surface.
The bridge lemma `quadratic_affine_function_on_lp_two_apply_eq` keeps the coordinate realization
internal by rewriting
`quadratic_affine_function_on_lp (2 : ENNReal) A b.ofLp 0` as the Euclidean quadratic
`y ↦ (1 / 2) ⟪A.toEuclideanLin y, y⟫ + ⟪b, y⟫`. -/

/-  Helper for Proposition 6.2.3: the candidate proximal point obtained by solving the shifted
normal equation `(A + I) u = x - b`. -/

noncomputable def recovered_0 (A : Matrix ι ι ℝ) (b x : E) : E :=
  ((A + 1)⁻¹).toEuclideanLin (x - b)

/-  Helper for Proposition 6.2.3: the real-valued proximal objective of the quadratic
`y ↦ (1 / 2) ⟪A y, y⟫ + ⟪b, y⟫` at the base point `x`. -/

example : @recovered_0 = @_root_.quadratic_prox_center := rfl
#print axioms recovered_0

def recovered_1 (A : Matrix ι ι ℝ) (b x y : E) : ℝ :=
  (1 / 2 : ℝ) * ⟪A.toEuclideanLin y, y⟫ + ⟪b, y⟫ + (1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ)

/-  Helper for Proposition 6.2.3: the nonnegative quadratic error term produced by recentering the
proximal objective at the canonical point `quadratic_prox_center A b x`. -/

example : @recovered_1 = @_root_.quadratic_penalized_value := rfl
#print axioms recovered_1

def recovered_2 (A : Matrix ι ι ℝ) (z : E) : ℝ :=
  (1 / 2 : ℝ) * ⟪A.toEuclideanLin z, z⟫ + (1 / 2 : ℝ) * ‖z‖ ^ (2 : ℕ)

-- The inverse formula is the textbook normal equation `(A + I) u = x - b`, transported through
-- `Matrix.toEuclideanLin`.
/-  Helper for Proposition 6.2.3: the shifted inverse point solves the normal equation
`(A + I) u = x - b`. -/

example : @recovered_2 = @_root_.quadratic_prox_error := rfl
#print axioms recovered_2

lemma recovered_3
    (A : Matrix ι ι ℝ) (hA : A.PosSemidef) (b x : E) :
    (A + 1).toEuclideanLin (quadratic_prox_center A b x) = x - b := by
  first
  | exact _root_.shifted_inverse_solves_quadratic_normal_equation
  | exact _root_.shifted_inverse_solves_quadratic_normal_equation (A := A) (hA := hA) (b := b) (x := x)
  | solve | apply _root_.shifted_inverse_solves_quadratic_normal_equation <;> assumption

#print axioms recovered_3

lemma recovered_4
    (A : Matrix ι ι ℝ) (hA : A.PosSemidef) (b x z : E) :
    quadratic_penalized_value A b x (quadratic_prox_center A b x + z) =
      quadratic_penalized_value A b x (quadratic_prox_center A b x) + quadratic_prox_error A z := by
  first
  | exact _root_.quadratic_penalized_value_center_add_error
  | exact _root_.quadratic_penalized_value_center_add_error (A := A) (hA := hA) (b := b) (x := x) (z := z)
  | solve | apply _root_.quadratic_penalized_value_center_add_error <;> assumption

#print axioms recovered_4

lemma recovered_5
    (A : Matrix ι ι ℝ) (hA : A.PosSemidef) (z : E) :
    0 ≤ quadratic_prox_error A z := by
  first
  | exact _root_.quadratic_prox_error_nonneg
  | exact _root_.quadratic_prox_error_nonneg (A := A) (hA := hA) (z := z)
  | solve | apply _root_.quadratic_prox_error_nonneg <;> assumption

#print axioms recovered_5

theorem recovered_6
    (A : Matrix ι ι ℝ) (hA : A.PosSemidef) (b x : E) :
    prox[fun y : E ↦ (((1 / 2 : ℝ) * ⟪A.toEuclideanLin y, y⟫ + ⟪b, y⟫ : ℝ) : EReal)] x =
      {((A + 1)⁻¹).toEuclideanLin (x - b)} := by
  first
  | exact _root_.prox_quadratic_affine_function_eq_singleton
  | exact _root_.prox_quadratic_affine_function_eq_singleton (A := A) (hA := hA) (b := b) (x := x)
  | solve | apply _root_.prox_quadratic_affine_function_eq_singleton <;> assumption

#print axioms recovered_6
end


end


end Recovery_F_5523e018605d68d0ccf5461d
