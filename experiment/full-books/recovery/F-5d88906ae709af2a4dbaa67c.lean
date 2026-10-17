import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_64
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_5d88906ae709af2a4dbaa67c




-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/- Algorithm 10.64 is `source-facing`: the textbook writes the affine iteration on `ℝ^n`, but the
primitive data are only a real linear self-map `A`, a translation vector `b`, a positive scalar
`L_f^{(2)}`, and an initial point. Domain sampling in mathlib/project shows that affine updates on
real modules are already organized around the owner declarations `LinearMap.toAffineMap`,
`AffineMap.id`, and `AffineMap.const`, while autonomous one-step recursions are most canonically
viewed through `Nat.iterate`. The faithful public API here is therefore the affine one-step
self-map together with the source-facing iterate sequence and its canonical autonomous-iterate
view. The normed/continuous layer is only a later bridge for analytic results and is not primitive
for this algorithmic definition. -/

/-  The affine one-step update `x ↦ x - (1 / L_f^{(2)}) (A x + b)` used by Algorithm G2, viewed
as an affine self-map of a real module. -/

def recovered_0
    (A : E →ₗ[ℝ] E) (b : E) (Lf2 : PosReal) : E →ᵃ[ℝ] E :=
  AffineMap.id ℝ E - (Lf2⁻¹ : ℝ) • A.toAffineMap +
    AffineMap.const ℝ E (-((Lf2⁻¹ : ℝ) • b))

-- Proof sketch: unfold `affine_gradient_step`; evaluation at `x` is definitionally the displayed
-- affine update formula.
/-  Evaluating `affine_gradient_step` at `x` gives the formula
`x - (1 / L_f^{(2)}) (A x + b)`. -/

example : @recovered_0 = @_root_.affine_gradient_step := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (A : E →ₗ[ℝ] E) (b : E) (Lf2 : PosReal) (x : E) :
    affine_gradient_step A b Lf2 x =
      x - (Lf2⁻¹ : ℝ) • (A x + b) := by
  first
  | exact _root_.affine_gradient_step_apply
  | exact _root_.affine_gradient_step_apply (A := A) (b := b) (Lf2 := Lf2) (x := x)
  | solve | apply _root_.affine_gradient_step_apply <;> assumption

#print axioms recovered_1

def recovered_2
    (A : E →ₗ[ℝ] E) (b : E) (Lf2 : PosReal) (x0 : E) : ℕ → E
  | 0 => x0
  | k + 1 => affine_gradient_step A b Lf2 (affine_gradient_method A b Lf2 x0 k)

/-  The affine-gradient sequence agrees with the autonomous iterate view
`x^k = (affine_gradient_step A b L_f^{(2)})^[k] (x^0)`. -/

example : @recovered_2 = @_root_.affine_gradient_method := by
  funext E instAdd instModule A b L x0 k
  cases k <;> rfl
#print axioms recovered_2

theorem recovered_3
    (A : E →ₗ[ℝ] E) (b : E) (Lf2 : PosReal) (x0 : E) :
    affine_gradient_method A b Lf2 x0 =
      fun k ↦ Nat.iterate (affine_gradient_step A b Lf2) k x0 := by
  first
  | exact _root_.affine_gradient_method_def
  | exact _root_.affine_gradient_method_def (A := A) (b := b) (Lf2 := Lf2) (x0 := x0)
  | solve | apply _root_.affine_gradient_method_def <;> assumption

#print axioms recovered_3

@[simp] theorem recovered_4
    (A : E →ₗ[ℝ] E) (b : E) (Lf2 : PosReal) (x0 : E) :
    affine_gradient_method A b Lf2 x0 0 = x0 := by
  first
  | exact _root_.affine_gradient_method_zero
  | exact _root_.affine_gradient_method_zero (A := A) (b := b) (Lf2 := Lf2) (x0 := x0)
  | solve | apply _root_.affine_gradient_method_zero <;> assumption

#print axioms recovered_4

@[simp] theorem recovered_5
    (A : E →ₗ[ℝ] E) (b : E) (Lf2 : PosReal) (x0 : E) (k : ℕ) :
    affine_gradient_method A b Lf2 x0 (k + 1) =
      affine_gradient_step A b Lf2 (affine_gradient_method A b Lf2 x0 k) := by
  first
  | exact _root_.affine_gradient_method_succ
  | exact _root_.affine_gradient_method_succ (A := A) (b := b) (Lf2 := Lf2) (x0 := x0) (k := k)
  | solve | apply _root_.affine_gradient_method_succ <;> assumption

#print axioms recovered_5

theorem recovered_6
    (A : E →ₗ[ℝ] E) (b : E) (Lf2 : PosReal) (x0 : E) (k : ℕ) :
    affine_gradient_method A b Lf2 x0 (k + 1) =
      affine_gradient_method A b Lf2 x0 k -
        (Lf2⁻¹ : ℝ) • (A (affine_gradient_method A b Lf2 x0 k) + b) := by
  first
  | exact _root_.affine_gradient_method_update
  | exact _root_.affine_gradient_method_update (A := A) (b := b) (Lf2 := Lf2) (x0 := x0) (k := k)
  | solve | apply _root_.affine_gradient_method_update <;> assumption

#print axioms recovered_6
end


end


end Recovery_F_5d88906ae709af2a4dbaa67c
