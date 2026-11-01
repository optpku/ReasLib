import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_3
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Proposition_6_2_1
import FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_13
import FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_5
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap15.Algorithm_15_12
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

open scoped SoftThreshold

universe u v

section

variable {X : Type u} {ι : Type v}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
variable [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

/- `lean_leansearch` is unavailable in this environment, so the owner/API choice was checked
against the local Chapter 15 files `Algorithm_15_5`, `Algorithm_15_12`, and `Algorithm_15_14`.

`source-facing`: the recursive iterate families for Algorithm 15.13.

The resulting owner split is:

- `core/canonical`: `IsADLPMMTrajectory` together with the generic
  `ADLPMMLinearizationParameter`;
- `bridge/view`: `admm_linear_composite_shifted_l1_regularizer` and
  `admm_linear_composite_shifted_l1_z_update` from `Algorithm_15_12` for the shifted `ℓ¹`
  residual block, together with `admm_multiplier_update` for the affine dual step;
- `source-facing`: only the explicit recursive iterate families specialized to `h₁ = 0` and
  `h₂(z) = ‖z - b‖₁`, together with the item-local parameter specializations
  `ad_lpmm_l1_residual_alpha_parameter` and
  `ad_lpmm_l1_residual_beta_parameter` and the positivity hypothesis
  `hL : 0 < adlpmm_linearization_bound (1 : PosReal) A` needed for the source step size
  `1 / L`.

The internal three-component recursion is therefore implementation scaffolding and stays private.
The public surface keeps only the iterate sequences and the source-facing step formulas, with the
shared chapter owners exposed as the canonical bridge theorems. -/

/- Positivity of the item-local choice `α = ρ L` used in the shifted `ℓ¹` residual
specialization. -/

private def source0_initialState (x0 : X) (z0 y0 : E) : (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_13.0.IterateState") X E :=
  (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_13.0.IterateState.mk") x0 z0 y0

private def source0_stateUpdate
    (A : X →ₗ[ℝ] E) (ρ : PosReal) (b : E)
    (state : (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_13.0.IterateState") X E) : (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_13.0.IterateState") X E :=
  let xNext :=
    ((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_13.0.IterateState.x") state) - (1 / adlpmm_linearization_bound (1 : PosReal) A : ℝ) •
      A.adjoint (A ((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_13.0.IterateState.x") state) - ((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_13.0.IterateState.z") state) + (1 / (ρ : ℝ)) • ((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_13.0.IterateState.y") state))
  let zNext := admm_linear_composite_shifted_l1_z_update ρ A b xNext ((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_13.0.IterateState.y") state)
  (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_13.0.IterateState.mk") xNext zNext
    (admm_multiplier_update ρ A (-LinearMap.id) 0 ((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_13.0.IterateState.y") state) xNext zNext)

private def source0_iterateState
    (A : X →ₗ[ℝ] E) (ρ : PosReal)
    (b : E) (x0 : X) (z0 y0 : E) :
    ℕ → (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_13.0.IterateState") X E :=
  Nat.rec (source0_initialState x0 z0 y0) (fun _ state ↦ source0_stateUpdate A ρ b state)

/- The first iterate family for Algorithm 15.13:
the explicit `x`-sequence in the shifted `ℓ¹` residual specialization of AD-LPMM. -/
section

variable (A : X →ₗ[ℝ] E) (ρ : PosReal)
variable (b : E) (x0 : X) (z0 y0 : E)

local notation "f2" => admm_linear_composite_shifted_l1_regularizer b
local notation "β" => ad_lpmm_l1_residual_beta_parameter ρ
local notation "x[" k "]" => ad_lpmm_l1_residual_x A ρ b x0 z0 y0 k
local notation "z[" k "]" => ad_lpmm_l1_residual_z A ρ b x0 z0 y0 k
local notation "y[" k "]" => ad_lpmm_l1_residual_y A ρ b x0 z0 y0 k

/- The `x`-sequence starts from `x^0 = x0`. -/
end

/- Helper for Algorithm 15.13: scaling the zero objective by `1 / α` still gives the zero
objective. -/
section

omit [FiniteDimensional ℝ X]

/- Helper for Algorithm 15.13: the explicit shifted-soft-threshold `z`-update is the canonical
linear-composite AD-LPMM `z`-step for `β = ρ`. -/
end

/- The explicit shifted `ℓ¹` update belongs to the canonical linear-composite AD-LPMM `z`-step
for `β = ρ`. -/
end

end
