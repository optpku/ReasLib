import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_3
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_8
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_68
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_11
import FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_12
import FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_3
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

open scoped SoftThreshold
open scoped InnerProduct
open ContinuousLinearMap

universe u v

section

variable {X : Type u} {ι : Type v}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

/- `prompt_add/` is absent in this workspace, so the owner choice is sampled from the nearby
Chapter 15 ADMM files together with the Chapter 6 soft-threshold owner.

This item is `source-facing`: Algorithm 15.12 gives explicit formulas for the linear solve
`x^(k+1)` and shifted soft-thresholding step `z^(k+1)`, together with the induced iterate
sequences.

- `source-facing`: the displayed linear-solve owner `admm_linear_composite_v2_x_update`;
- `core/canonical`: `admm_x_update_argmin`, `admm_z_update_argmin`, and
  `admm_multiplier_update` from Algorithm 15.3 for the per-step ADMM minimization and multiplier
  owners;
- `bridge/view`: `ContinuousLinearMap.adjoint` and `ContinuousLinearMap.inverse`;
- `bridge/view`: `admm_linear_composite_shifted_l1_regularizer` and
  `admm_linear_composite_shifted_l1_z_update` as the shared shifted `ℓ¹` owners for the
  linear-composite `z`-subproblem;
- `bridge/view`: `T_[·]`, `prox_euclidean_l1_eq_singleton_softThreshold`, and
  `proximal_mapping_scaling_translation` from Chapter 6 for the explicit soft-threshold formula;
- `source-facing`: the displayed resolvent and the recursive iterate sequences themselves.

Primitive data are therefore only the explicit formulas and iterate sequences. The `x`-solve lives
most canonically on the continuous operator owner `A : X →L[ℝ] E`; the canonical ADMM `arg min`
and multiplier clauses are derived API and should not be duplicated by a parallel owner.

Since the soft-thresholding formula is genuinely coordinatewise, the residual space is kept in the
canonical Euclidean finite-product model `EuclideanSpace ℝ ι`, specializing to the textbook
matrix-vector setting `ℝ^m` when `ι = Fin m`.

`lean_leansearch` was checked for generic recursive-iterate owners and only returned generic
iterate lemmas, so the public owner/API split here follows the local Chapter 15 ADMM precedent. -/

/- The explicit Algorithm 15.12 `x`-update:
`x^(k+1) = (I + Aᵀ A)⁻¹ (Aᵀ (z^k - (1 / ρ) y₁^k) + x^k)`. -/
section

omit [CompleteSpace X]

/- Helper for Algorithm 15.12: centering the repaired quadratic `x`-objective at the explicit
resolvent point leaves only nonnegative quadratic error terms. -/
end

/- Helper for Algorithm 15.12: centering the repaired quadratic `x`-objective at the explicit
resolvent point leaves only nonnegative quadratic error terms. -/
section

omit [CompleteSpace X]

/- Helper for Algorithm 15.12: the specialized ADMM `x`-subproblem objective is exactly the
displayed quadratic tether centered at `xk`. -/
end

/- The explicit Algorithm 15.12 specialization `w^k = x^k`, `y₂^k = 0` of the Chapter 15
version-2 `x`-solve realizes the canonical ADMM `x`-argmin step for the quadratic tether
`x ↦ (1 / 2) ‖x - x^k‖²`. -/
end

section

variable {X : Type u} {ι : Type v}
variable [AddCommMonoid X] [Module ℝ X]
variable [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

/- The shifted `ℓ¹` regularizer centered at `b`, viewed as the canonical `EReal`-valued owner for
the linear-composite ADMM `z`-subproblem. -/
end

section

variable {X : Type u} {ι : Type v}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι


private def source0_initialState (x0 : X) (z0 y10 : E) : (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_12.0.IterateState") X E :=
  (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_12.0.IterateState.mk") x0 z0 y10

private def source0_stateUpdate
    (ρ : PosReal) (A : X →L[ℝ] E) (b : E)
    (state : (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_12.0.IterateState") X E) : (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_12.0.IterateState") X E :=
  let xNext := admm_linear_composite_v2_x_update ρ A ((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_12.0.IterateState.z") state) ((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_12.0.IterateState.y1") state) ((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_12.0.IterateState.x") state)
  let zNext := admm_linear_composite_shifted_l1_z_update ρ A b xNext ((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_12.0.IterateState.y1") state)
  (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_12.0.IterateState.mk") xNext zNext (admm_multiplier_update ρ A (-LinearMap.id) 0 ((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_12.0.IterateState.y1") state) xNext zNext)

private def source0_iterateState
    (ρ : PosReal) (A : X →L[ℝ] E) (b : E)
    (x0 : X) (z0 y10 : E) :
    ℕ → (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_12.0.IterateState") X E
  | 0 => source0_initialState x0 z0 y10
  | k + 1 => source0_stateUpdate ρ A b (source0_iterateState ρ A b x0 z0 y10 k)

/- The Algorithm 15.12 (1) `x`-iterate sequence for the linear-composite ADMM version-2
recursion. -/
section

variable (ρ : PosReal) (A : X →L[ℝ] E) (b : E) (x0 : X) (z0 y10 : E)

local notation "x[" k "]" =>
  admm_linear_composite_v2_x ρ A b x0 z0 y10 k
local notation "z[" k "]" =>
  admm_linear_composite_v2_z ρ A b x0 z0 y10 k
local notation "y1[" k "]" =>
  admm_linear_composite_v2_y1 ρ A b x0 z0 y10 k
local notation "f2" =>
  admm_linear_composite_shifted_l1_regularizer b

/- The `x`-iterate sequence starts from the prescribed initial point `x⁰ = x0`. -/
end

end
