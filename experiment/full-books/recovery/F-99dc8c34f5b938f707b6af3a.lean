import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_8
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_99dc8c34f5b938f707b6af3a




-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

section

variable {n p : ℕ}

/- Definition 12.8 is `source-facing`: it introduces the polyhedral feasible region cut out by
`A x ≤ b` in `ℝ^n` and then reuses the chapter owner `projectionPoint` for orthogonal projection
onto that set.

Domain sampling for this file identifies the relevant owner abstractions as follows.
- `inequality_feasible_set` from Chapter 3 is the canonical owner for finitely many inequality
  constraints;
- orthogonal projection onto a nonempty closed convex set is already owned upstream in Chapter 3
  by `projectionPoint` and its derived API.

Primitive data are therefore only the matrix-induced constraint family
`(i, x) ↦ A.toEuclideanLin x i - b i`; the feasible set is derived from the Chapter 3 owner, and
the projection/minimizer facts stay upstream at that owner level rather than being repackaged as
parallel local theorems here. -/

/-  Definition 12.8. The polyhedral feasible set `S = {x ∈ ℝ^n | A x ≤ b}` associated to the
matrix inequality system `A x ≤ b`. -/

def recovered_0
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  inequality_feasible_set (fun i x ↦ A.toEuclideanLin x i - b i)

/-  Helper for Definition 12.8: membership in the polyhedral feasible set means satisfying each
row inequality `A x ≤ b`. -/

example : @recovered_0 = @_root_.polyhedral_projection_feasible_set := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p))
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ polyhedral_projection_feasible_set A b ↔
      ∀ i : Fin p, A.toEuclideanLin x i ≤ b i := by
  first
  | exact _root_.mem_polyhedral_projection_feasible_set
  | exact _root_.mem_polyhedral_projection_feasible_set (A := A) (b := b) (x := x)
  | solve | apply _root_.mem_polyhedral_projection_feasible_set <;> assumption

#print axioms recovered_1

theorem recovered_2
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) :
    polyhedral_projection_feasible_set A b =
      {x | ∀ i : Fin p, A.toEuclideanLin x i ≤ b i} := by
  first
  | exact _root_.polyhedral_projection_feasible_set_eq_setOf
  | exact _root_.polyhedral_projection_feasible_set_eq_setOf (A := A) (b := b)
  | solve | apply _root_.polyhedral_projection_feasible_set_eq_setOf <;> assumption

#print axioms recovered_2
end


end


end Recovery_F_99dc8c34f5b938f707b6af3a
