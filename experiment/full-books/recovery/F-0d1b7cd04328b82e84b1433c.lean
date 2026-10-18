import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_0d1b7cd04328b82e84b1433c




-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u v

section

variable {E : Type u} {V : Type v}
variable [AddCommMonoid E] [Module ℝ E]
variable [NormedAddCommGroup V] [Module ℝ V]

/- Algorithm 12.2 is `source-facing` in the Chapter 12 dual proximal-gradient API.

Domain sampling against the surrounding project and mathlib points to:
- `prox[...]` from Chapter 6 as the canonical owner for the set-valued proximal update in step
  (b);
- `IsMaxOn` as the canonical owner for the step-(a) argmax condition;
- `DualBasedProximalGradientDualStepsizeParameter` from Algorithm 12.1, applied to
  `A.toContinuousLinearMap`, as the canonical owner for the admissible bound `‖A‖² / σ ≤ L`;
- `LinearMap.adjoint` together with `LinearMap.toContinuousLinearMap` as the natural Hilbert-space
  realization of `Aᵀ` and `‖A‖`.

Because both the primal argmax in step (a) and the proximal point in step (b) are naturally
set-valued at statement stage, the faithful public API is a trajectory predicate on a pair of
sequences `(x^k, y^k)` rather than a recursive chosen-update function. -/

/-  The admissible dual updates in step (b) of the dual proximal-gradient method--primal
representation. A next dual iterate `y⁺` is obtained from a proximal point
`p ∈ prox_{L g}(A x - L y)` by the affine correction
`y⁺ = y - (1 / L) A x + (1 / L) p`. -/

def recovered_0
    (g : V → EReal) (A : E →ₗ[ℝ] V) (x : E) (y : V) (L : PosReal) : Set V :=
  (fun p : V ↦ y - (1 / L : ℝ) • A x + (1 / L : ℝ) • p) ''
    prox[((L : EReal) • g)] (A x - (L : ℝ) • y)

-- Proof sketch: unfold `dual_proximal_gradient_primal_y_step`; membership in the image set is
-- exactly the existence of a proximal point `p` with the displayed affine update formula.
/-  Membership in `dual_proximal_gradient_primal_y_step g A x y L` is equivalent to the existence
of a proximal point `p ∈ prox_{L g}(A x - L y)` producing the updated dual iterate
`y - (1 / L) A x + (1 / L) p`. -/

example : @recovered_0 = @_root_.dual_proximal_gradient_primal_y_step := rfl
#print axioms recovered_0

theorem recovered_1
    {g : V → EReal} {A : E →ₗ[ℝ] V} {x : E} {y yNext : V} {L : PosReal} :
    yNext ∈ dual_proximal_gradient_primal_y_step g A x y L ↔
      ∃ p ∈ prox[((L : EReal) • g)] (A x - (L : ℝ) • y),
        yNext = y - (1 / L : ℝ) • A x + (1 / L : ℝ) • p := by
  first
  | exact _root_.mem_dual_proximal_gradient_primal_y_step_iff
  | exact _root_.mem_dual_proximal_gradient_primal_y_step_iff (g := g) (A := A) (x := x) (y := y) (yNext := yNext) (L := L)
  | solve | apply _root_.mem_dual_proximal_gradient_primal_y_step_iff <;> assumption

#print axioms recovered_1
end

section

variable {E : Type u} {V : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-  The admissible primal points in step (a) of the dual proximal-gradient method: `x` belongs to
this set exactly when it maximizes the affine-minus-`f` objective
`x' ↦ ⟪x', Aᵀ y⟫ - f(x')` over the whole primal space. -/

def recovered_2
    (f : E → EReal) (A : E →ₗ[ℝ] V) (y : V) : Set E :=
  {x | IsMaxOn (fun x' : E ↦ (((inner ℝ x' (A.adjoint y) : ℝ) : EReal) - f x')) Set.univ x}

-- Proof sketch: unfold `dual_proximal_gradient_primal_x_argmax`; membership is definitionally the
-- `IsMaxOn` argmax condition for the affine-minus-`f` objective on `Set.univ`.
/-  Membership in `dual_proximal_gradient_primal_x_argmax f A y` means that `x` is an argmax of
`x' ↦ ⟪x', Aᵀ y⟫ - f(x')`. -/

example : @recovered_2 = @_root_.dual_proximal_gradient_primal_x_argmax := rfl
#print axioms recovered_2

@[simp] theorem recovered_3
    {f : E → EReal} {A : E →ₗ[ℝ] V} {y : V} {x : E} :
    x ∈ dual_proximal_gradient_primal_x_argmax f A y ↔
      IsMaxOn (fun x' : E ↦ (((inner ℝ x' (A.adjoint y) : ℝ) : EReal) - f x')) Set.univ x := by
  first
  | exact _root_.mem_dual_proximal_gradient_primal_x_argmax_iff
  | exact _root_.mem_dual_proximal_gradient_primal_x_argmax_iff (f := f) (A := A) (y := y) (x := x)
  | solve | apply _root_.mem_dual_proximal_gradient_primal_x_argmax_iff <;> assumption

#print axioms recovered_3

end


end


end Recovery_F_0d1b7cd04328b82e84b1433c
