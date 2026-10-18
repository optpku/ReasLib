import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_4
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b4f28d1cbd4f75fea6e1d87c




-- Declarations for this item will be appended below by the statement pipeline.

universe u v

noncomputable section

-- The minimization-view bridge below follows the Chapter 4 owner shape
-- `fenchel_dual_objective_eq_sInf_split_lagrangian`: the relevant data is the dual objective,
-- the split Lagrangian, and properness of the two extended-real functions.

section

variable {E : Type u} {Y : Type v}
variable [AddCommGroup E] [Module ℝ E]
variable [AddCommGroup Y] [Module ℝ Y]

/- Definition 12.4 is `source-facing`: it introduces the Lagrange dual maximization model attached
to the split Lagrangian formula from equation (12.3). The `core/canonical` owners already present
in the project are Chapter 4's `conjugate_function` for Fenchel conjugates and `LinearMap.dualMap`
for the transpose pullback `Aᵀ y`, so the dual-space formulation below is the owner-level Chapter
12 realization, while the primal-space version on `Y` is a `bridge/view` through the Riesz map. -/

/-  Helper for Definition 12.4: the canonical dual-space realization of the Lagrange dual
objective, written with the Chapter 4 conjugate owner and the pullback `A.dualMap`. -/

def recovered_0
    (f : E → EReal) (g : Y → EReal) (A : E →ₗ[ℝ] Y) : Module.Dual ℝ Y → EReal :=
  fun y ↦ -conjugate_function f (A.dualMap y) - conjugate_function g (-y)

-- Proof sketch: unfold `dual_based_proximal_gradient_lagrange_dual_objective`; this is exactly
-- the textbook formula `q(y) = -f*(Aᵀ y) - g*(-y)` with `Aᵀ y` realized by `A.dualMap y`.
/-  Evaluating the Lagrange dual objective at `y` gives `-f*(Aᵀ y) - g*(-y)`. -/

example : @recovered_0 = @_root_.dual_based_proximal_gradient_lagrange_dual_objective := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (f : E → EReal) (g : Y → EReal) (A : E →ₗ[ℝ] Y) (y : Module.Dual ℝ Y) :
    dual_based_proximal_gradient_lagrange_dual_objective f g A y =
      -conjugate_function f (A.dualMap y) - conjugate_function g (-y) := by
  first
  | exact _root_.dual_based_proximal_gradient_lagrange_dual_objective_apply
  | exact _root_.dual_based_proximal_gradient_lagrange_dual_objective_apply (f := f) (g := g) (A := A) (y := y)
  | solve | apply _root_.dual_based_proximal_gradient_lagrange_dual_objective_apply <;> assumption

#print axioms recovered_1
end

section

variable {E : Type u} {Y : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-  The source-space Lagrange dual objective for Definition 12.4 is
`q(y) = -f*(Aᵀ y) - g*(-y)`, with `Aᵀ y` realized by `A.adjoint y` under the chapter's
inner-product identifications. -/

abbrev recovered_2
    (f : E → EReal) (g : Y → EReal) (A : E →ₗ[ℝ] Y) : Y → EReal :=
  fun y ↦ -(f∗) (A.adjoint y) - (g∗) (-y)


example : @recovered_2 = @_root_.dual_based_proximal_gradient_lagrange_dual_objective_primal := rfl
#print axioms recovered_2
end

section

variable {E : Type u} {Y : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-  Evaluating the Chapter 12 dual objective on the primal-space variable `y` gives the source
formula `q(y) = -f*(Aᵀ y) - g*(-y)`. -/

@[simp] theorem recovered_3
    (f : E → EReal) (g : Y → EReal) (A : E →ₗ[ℝ] Y) (y : Y) :
    dual_based_proximal_gradient_lagrange_dual_objective_primal f g A y =
      -(f∗) (A.adjoint y) - (g∗) (-y) := by
  first
  | exact _root_.dual_based_proximal_gradient_lagrange_dual_objective_primal_apply
  | exact _root_.dual_based_proximal_gradient_lagrange_dual_objective_primal_apply (f := f) (g := g) (A := A) (y := y)
  | solve | apply _root_.dual_based_proximal_gradient_lagrange_dual_objective_primal_apply <;> assumption

#print axioms recovered_3
end

section

variable {E : Type u} {Y : Type v}
variable [AddCommGroup E] [Module ℝ E]
variable [AddCommGroup Y] [Module ℝ Y]

end

section

variable {E : Type u} {Y : Type v}
variable [AddCommGroup E] [Module ℝ E]
variable [AddCommGroup Y] [Module ℝ Y]

/-  Definition 12.4: for proper extended-real-valued `f` and `g`, minimizing the Definition 12.3
Lagrangian over `(x, z)` yields the dual objective `q(y)`. This is the Chapter 12 analogue of the
Chapter 4 split Fenchel identity `q(y) = inf_{x,z} L(x, z; y)`. -/

theorem recovered_4
    (f : E → EReal) (g : Y → EReal) (A : E →ₗ[ℝ] Y) (y : Module.Dual ℝ Y)
    (hf_proper : IsProperExtendedRealFunction f) (hg_proper : IsProperExtendedRealFunction g) :
    dual_based_proximal_gradient_lagrange_dual_objective f g A y =
      sInf (Set.range fun xz : E × Y ↦
        dual_based_proximal_gradient_lagrangian f g A xz.1 xz.2 y) := by
  first
  | exact _root_.lagrange_dual_objective_eq_sInf_lagrangian
  | exact _root_.lagrange_dual_objective_eq_sInf_lagrangian (f := f) (g := g) (A := A) (y := y) (hf_proper := hf_proper) (hg_proper := hg_proper)
  | solve | apply _root_.lagrange_dual_objective_eq_sInf_lagrangian <;> assumption

#print axioms recovered_4
end

section

variable {E : Type u} {Y : Type v}
variable [AddCommGroup E] [Module ℝ E]
variable [AddCommGroup Y] [Module ℝ Y]

/-  The optimal value `q_opt` of the Lagrange dual problem is the supremum of the range of the
dual objective `q`. -/

def recovered_5
    (f : E → EReal) (g : Y → EReal) (A : E →ₗ[ℝ] Y) : EReal :=
  sSup (Set.range (dual_based_proximal_gradient_lagrange_dual_objective f g A))

/-  Expanding `q_opt` gives the supremum of the attained values of the dual objective `q`. -/

example : @recovered_5 = @_root_.dual_based_proximal_gradient_lagrange_dual_problem_value := rfl
#print axioms recovered_5

@[simp] theorem recovered_6
    (f : E → EReal) (g : Y → EReal) (A : E →ₗ[ℝ] Y) :
    dual_based_proximal_gradient_lagrange_dual_problem_value f g A =
      sSup (Set.range (dual_based_proximal_gradient_lagrange_dual_objective f g A)) := by
  first
  | exact _root_.dual_based_proximal_gradient_lagrange_dual_problem_value_eq_sSup
  | exact _root_.dual_based_proximal_gradient_lagrange_dual_problem_value_eq_sSup (f := f) (g := g) (A := A)
  | solve | apply _root_.dual_based_proximal_gradient_lagrange_dual_problem_value_eq_sSup <;> assumption

#print axioms recovered_6
end


end


end Recovery_F_b4f28d1cbd4f75fea6e1d87c
