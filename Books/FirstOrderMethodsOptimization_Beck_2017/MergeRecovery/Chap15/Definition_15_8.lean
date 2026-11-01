import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_15
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_8
import FirstOrderMethodsOptimization_Beck_2017.Chap15.Definition_15_8
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.EReal.Basic
import ReasLib.Optimization.Applications.BasisPursuit
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

attribute [local instance] Classical.propDecidable

universe u v

section

variable {ι : Type u} [Fintype ι]
variable {Y : Type v} [AddCommMonoid Y] [Module ℝ Y]

local notation "X" => EuclideanSpace ℝ ι

/- Semantic recall via `lean_leansearch` is unavailable in this runner, so the owner choice is
sampled from the nearby optimization files, the Chapter 3 constrained-objective owner, the
Chapter 6 Euclidean `ℓ¹` owner, and the Chapter 15 linear-map-based API.

This item is `source-facing`: it defines the basis-pursuit model `min ‖x‖₁` subject to `A x = b`.
The best `core/canonical` owner split already exists upstream:
- `constrained_problem_objective` owns the constrained extended-real objective;
- `EuclideanSpace.l1Norm`, written `‖x‖₁`, owns the Euclidean `ℓ¹` term on finite product spaces;
- Chapter 15 treats the forward operator canonically as a linear map `A : X →ₗ[ℝ] Y`.

Primitive data are therefore only the linear constraint fiber `A ⁻¹' {b}` and the `ℓ¹` objective.
The matrix presentation from the textbook is a `bridge/view` obtained by specializing `A` to
`Matrix.toEuclideanLin`. -/

/- Definition 15.8: the basis-pursuit problem (15.28) is the constrained objective with `ℓ¹`
objective and affine feasible set `A x = b`. -/
@[simp] theorem source0_basis_pursuit_problem_of_eq
    (A : X →ₗ[ℝ] Y) (b : Y) {x : X} (hx : A x = b) :
    basis_pursuit_problem A b x = ((‖x‖₁ : ℝ) : EReal) := by
  -- Translate the affine constraint into membership in the feasible fiber `A ⁻¹' {b}`.
  exact constrained_problem_objective_of_mem
    (fun x ↦ ((‖x‖₁ : ℝ) : EReal))
    (by simpa [Set.mem_preimage] using hx)

/- Helper for Definition 15.8: outside the affine feasible set `A x = b`, the basis-pursuit
problem takes the infeasible value `⊤`. -/
@[simp] theorem source0_basis_pursuit_problem_of_ne
    (A : X →ₗ[ℝ] Y) (b : Y) {x : X} (hx : A x ≠ b) :
    basis_pursuit_problem A b x = ⊤ := by
  -- Translate violation of the affine constraint into nonmembership in the feasible fiber.
  exact constrained_problem_objective_of_not_mem
    (fun x ↦ ((‖x‖₁ : ℝ) : EReal))
    (by simpa [Set.mem_preimage] using hx)

/- Helper for Definition 15.8: evaluating the basis-pursuit problem at `x` gives `‖x‖₁` when
`A x = b`, and `⊤` otherwise. -/
end
