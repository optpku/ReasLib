module

public import ReasLib.Optimization.Applications.BasisPursuit

universe u v

section

variable {ι : Type u} [Fintype ι]
variable {Y : Type v} [AddCommMonoid Y] [Module ℝ Y]

/- Definition 15.8: the basis-pursuit problem (15.28) is the constrained objective with `ℓ¹`
objective and affine feasible set `A x = b`. -/
#check (_root_.basis_pursuit_problem :
  (EuclideanSpace ℝ ι →ₗ[ℝ] Y) → Y → EuclideanSpace ℝ ι → EReal)

/- Helper for Definition 15.8: on the affine feasible set `A x = b`, the basis-pursuit problem
agrees with the `ℓ¹` objective `‖x‖₁`. -/
#check (_root_.basis_pursuit_problem_of_eq :
  ∀ (A : EuclideanSpace ℝ ι →ₗ[ℝ] Y) (b : Y) {x : EuclideanSpace ℝ ι},
    A x = b → basis_pursuit_problem A b x = ((EuclideanSpace.l1Norm x : ℝ) : EReal))

/- Helper for Definition 15.8: outside the affine feasible set `A x = b`, the basis-pursuit
problem takes the infeasible value `⊤`. -/
#check (_root_.basis_pursuit_problem_of_ne :
  ∀ (A : EuclideanSpace ℝ ι →ₗ[ℝ] Y) (b : Y) {x : EuclideanSpace ℝ ι},
    A x ≠ b → basis_pursuit_problem A b x = ⊤)

open scoped Classical in
/- Helper for Definition 15.8: evaluating the basis-pursuit problem at `x` gives `‖x‖₁` when
`A x = b`, and `⊤` otherwise. -/
#check (_root_.basis_pursuit_problem_apply :
  ∀ (A : EuclideanSpace ℝ ι →ₗ[ℝ] Y) (b : Y) (x : EuclideanSpace ℝ ι),
    basis_pursuit_problem A b x =
      if A x = b then ((EuclideanSpace.l1Norm x : ℝ) : EReal) else ⊤)

end
