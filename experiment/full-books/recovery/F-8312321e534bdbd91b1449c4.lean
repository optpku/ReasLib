import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Assumption_8_41
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_8312321e534bdbd91b1449c4



-- Declarations for this item will be appended below by the statement pipeline.

open scoped BigOperators

universe u

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]

/- Assumption 8.41 is `source-facing`: it fixes the standing hypotheses for the convex
inequality-constrained primal problem used by the dual projected subgradient method. The
source-facing data are the ambient set `X`, the objective `f`, the constraint family `g`, the
optimal set `XStar`, and the optimal value `fOpt`. The public API records these assumptions
directly with mathlib's `Convex`, `ConvexOn`, `IsMinOn`, and `IsGLB`, using only the canonical
feasible set and Lagrangian as auxiliary owners. -/

/-  The feasible set for the primal problem underlying the dual projected subgradient method is
the intersection of the ambient convex set `X` with the inequality-feasible set cut out by the
constraint family `g`. -/

def recovered_0 {m : ℕ}
    (X : Set E) (g : Fin m → E → ℝ) : Set E :=
  {x | x ∈ X ∧ ∀ i : Fin m, g i x ≤ 0}

-- Proof sketch: unfold `dual_projected_subgradient_feasible_set`; membership is exactly
-- membership in `X` together with the coordinatewise inequalities `g i x ≤ 0`.
/-  Membership in `dual_projected_subgradient_feasible_set X g` means belonging to `X` and
satisfying every inequality constraint `g i x ≤ 0`. -/

example : @recovered_0 = @_root_.dual_projected_subgradient_feasible_set := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 {m : ℕ}
    {X : Set E} {g : Fin m → E → ℝ} {x : E} :
    x ∈ dual_projected_subgradient_feasible_set X g ↔ x ∈ X ∧ ∀ i : Fin m, g i x ≤ 0 := by
  first
  | exact _root_.mem_dual_projected_subgradient_feasible_set
  | solve | apply _root_.mem_dual_projected_subgradient_feasible_set <;> assumption

#print axioms recovered_1

def recovered_2 {m : ℕ}
    (f : E → ℝ) (g : Fin m → E → ℝ) (lam : Fin m → NNReal) : E → ℝ :=
  fun x ↦ f x + ∑ i, (lam i : ℝ) * g i x

-- Proof sketch: unfold `dual_projected_subgradient_lagrangian`; evaluation at `x` is the
-- objective value plus the finite weighted sum of the constraint values with multipliers
-- `lam i`.
/-  Evaluating `dual_projected_subgradient_lagrangian f g lam` at `x` gives
`f x + ∑ i, lam i * g i x`. -/

example : @recovered_2 = @_root_.dual_projected_subgradient_lagrangian := rfl
#print axioms recovered_2

@[simp] theorem recovered_3 {m : ℕ}
    (f : E → ℝ) (g : Fin m → E → ℝ) (lam : Fin m → NNReal) (x : E) :
    dual_projected_subgradient_lagrangian f g lam x =
      f x + ∑ i, (lam i : ℝ) * g i x := by
  first
  | exact _root_.dual_projected_subgradient_lagrangian_apply
  | solve | apply _root_.dual_projected_subgradient_lagrangian_apply <;> assumption

#print axioms recovered_3


instance recovered_5
    {m : ℕ} {X XStar : Set E} {f : E → ℝ} {g : Fin m → E → ℝ} {fOpt : ℝ}
    [h : IsDualProjectedSubgradientProblem X XStar f g fOpt] :
    Fact
      (XStar.Nonempty ∧
        IsGLB (f '' dual_projected_subgradient_feasible_set X g) fOpt) where
  out := ⟨h.optimal_set_nonempty, h.optimal_value_isGLB⟩


example : @recovered_5 = @_root_.instFactDualProjectedSubgradientOptimalSetNonemptyAndOptimalValueIsGLB := rfl
#print axioms recovered_5
end



end Recovery_F_8312321e534bdbd91b1449c4
