module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.BilinearForm.Properties

@[expose] public section

open Module LinearMap

universe u

/-- An affine variational inequality problem on a real normed space consists of a bounded,
closed, convex set `Q` and an affine map `B` into the algebraic dual. The bilinear form of
the linear part of `B` is nonnegative on the diagonal. -/
def AffineVariationalInequalityProblem (E : Type u) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : Type u :=
  { p : Set E × (E →ᵃ[ℝ] Dual ℝ E) //
    Bornology.IsBounded p.1 ∧ IsClosed p.1 ∧ Convex ℝ p.1 ∧ BilinForm.IsNonneg p.2.linear }

namespace AffineVariationalInequalityProblem

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Construct an affine variational inequality problem from a bounded, closed, convex feasible
set and an affine operator whose linear part is nonnegative on the diagonal. -/
def mk (feasibleSet : Set E) (feasibleSet_bounded : Bornology.IsBounded feasibleSet)
    (feasibleSet_closed : IsClosed feasibleSet) (feasibleSet_convex : Convex ℝ feasibleSet)
    (operator : E →ᵃ[ℝ] Dual ℝ E) (operator_linear_isNonneg : BilinForm.IsNonneg operator.linear) :
    AffineVariationalInequalityProblem E :=
  ⟨(feasibleSet, operator),
    ⟨feasibleSet_bounded, feasibleSet_closed, feasibleSet_convex, operator_linear_isNonneg⟩⟩

/-- The feasible set `Q` of the problem. -/
def feasibleSet (problem : AffineVariationalInequalityProblem E) : Set E :=
  problem.1.1

/-- The feasible set of the problem is bounded. -/
theorem feasibleSet_bounded (problem : AffineVariationalInequalityProblem E) :
    Bornology.IsBounded problem.feasibleSet :=
  problem.2.1

/-- The feasible set of the problem is closed. -/
theorem feasibleSet_closed (problem : AffineVariationalInequalityProblem E) :
    IsClosed problem.feasibleSet :=
  problem.2.2.1

/-- The feasible set of the problem is convex over the reals. -/
theorem feasibleSet_convex (problem : AffineVariationalInequalityProblem E) :
    Convex ℝ problem.feasibleSet :=
  problem.2.2.2.1

/-- The affine operator `B` from the ambient space into its algebraic dual. -/
def operator (problem : AffineVariationalInequalityProblem E) : E →ᵃ[ℝ] Dual ℝ E :=
  problem.1.2

/-- The bilinear form underlying the linear part of the affine operator is nonnegative. -/
theorem operator_linear_isNonneg (problem : AffineVariationalInequalityProblem E) :
    BilinForm.IsNonneg problem.operator.linear :=
  problem.2.2.2.2

/-- Evaluating the linear part of the affine operator on `h` and pairing with `h` gives
a nonnegative real number. -/
theorem linear_nonnegative (problem : AffineVariationalInequalityProblem E) (h : E) :
    0 ≤ problem.operator.linear h h :=
  problem.operator_linear_isNonneg.nonneg h

/-- A point `wStar` solves `VI(Q, B)` when it lies in `Q` and `B wStar` is nonnegative
on the displacement `w - wStar` to each feasible comparison point `w`. -/
def IsSolution (problem : AffineVariationalInequalityProblem E) (wStar : E) : Prop :=
  wStar ∈ problem.feasibleSet ∧ ∀ w ∈ problem.feasibleSet, 0 ≤ problem.operator wStar (w - wStar)

/-- A point solves `VI(Q, B)` exactly when it is feasible and satisfies the defining inequality
against every feasible comparison point. -/
theorem isSolution_iff (problem : AffineVariationalInequalityProblem E) (wStar : E) :
    problem.IsSolution wStar ↔
      wStar ∈ problem.feasibleSet ∧
        ∀ w ∈ problem.feasibleSet, 0 ≤ problem.operator wStar (w - wStar) :=
  Iff.rfl

end AffineVariationalInequalityProblem
