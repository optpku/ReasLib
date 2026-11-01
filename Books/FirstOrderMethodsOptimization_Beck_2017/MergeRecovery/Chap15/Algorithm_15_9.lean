import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_3
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_8
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Proposition_6_2_3
import FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_7
import FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_9
import Mathlib
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

universe u v

section

open scoped RealInnerProductSpace
open scoped SoftThreshold

variable {ι : Type u} {κ : Type v}
variable [Fintype ι] [Fintype κ]

local notation "X" => EuclideanSpace ℝ ι
local notation "Y" => EuclideanSpace ℝ κ

/- Semantic search note: `lean_leansearch` is unavailable in this runner, and `prompt_add/` is
absent in this workspace, so the owner choice is sampled from the sibling API-design philosophy
and the nearby explicit recursive algorithm files.

This item is `source-facing`: Algorithm 15.9 gives concrete update formulas for the five iterates
`x^k`, `z^k`, `w^k`, `y₁^k`, and `y₂^k`. Sampling the nearby owner layer in
`Algorithm_15_7`, `Algorithm_15_2`, and `Definition_6_3` shows that the primitive public data
here should be:
- the Chapter 15 owner `admm_sum_composition_v2_x_update` for the resolvent `x`-step;
  this owner lives on `ContinuousLinearMap`, so the matrix-style `LinearMap` input is used there
  through `A.toContinuousLinearMap`;
- the Chapter 15 owner `admm_multiplier_update` for the two affine dual recursions;
- the Chapter 6 owner `T_[·]` for the soft-thresholding `w`-step;
The only genuinely new source-specific public data are therefore the explicit `z`-average together
with the five iterate sequences themselves. A deterministic internal state recursion is acceptable
only as implementation scaffolding for those public sequences, since no proximal-choice ambiguity
remains. Since the thresholding steps are genuinely pointwise, the natural owner layer is the
canonical finite Euclidean product `EuclideanSpace ℝ ι`/`EuclideanSpace ℝ κ`; the matrix
specialization is a downstream view obtained from `Matrix.toEuclideanLin`, not the main API. -/

private def source0_initialState
    (x0 : X) (z0 : Y) (w0 : X) (y10 : Y) (y20 : X) : (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_9.0.IterateState") X Y :=
  (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_9.0.IterateState.mk") (x0) (z0) (w0) (y10) (y20)

/- The explicit `z`-update
`z^(k+1) = (ρ A x^(k+1) + y₁^k + b) / (ρ + 1)`. -/
private def source0_stateUpdate
    (A : X →ₗ[ℝ] Y) (b : Y) (lam : ℝ) (ρ : PosReal)
    (state : (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_9.0.IterateState") X Y) : (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_9.0.IterateState") X Y :=
  let xNext :=
    admm_sum_composition_v2_x_update ρ A.toContinuousLinearMap ((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_9.0.IterateState.z") state) ((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_9.0.IterateState.y1") state) ((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_9.0.IterateState.w") state)
      ((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_9.0.IterateState.y2") state)
  let zNext := l1_regularized_least_squares_admm_v2_z_update A b ρ xNext ((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_9.0.IterateState.y1") state)
  let wNext := l1_regularized_least_squares_admm_v2_w_update ρ lam xNext ((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_9.0.IterateState.y2") state)
  (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_9.0.IterateState.mk") (xNext) (zNext) (wNext) (admm_multiplier_update ρ A (-LinearMap.id) 0 ((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_9.0.IterateState.y1") state) xNext zNext) (admm_multiplier_update
        ρ
        (LinearMap.id : X →ₗ[ℝ] X)
        (-LinearMap.id)
        0
        ((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_9.0.IterateState.y2") state)
        xNext
        wNext)

private def source0_iterateState
    (A : X →ₗ[ℝ] Y) (b : Y) (lam : ℝ) (ρ : PosReal)
    (x0 : X) (z0 : Y) (w0 : X) (y10 : Y) (y20 : X) :
    ℕ → (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_9.0.IterateState") X Y
  | 0 => source0_initialState x0 z0 w0 y10 y20
  | k + 1 => source0_stateUpdate A b lam ρ (source0_iterateState A b lam ρ x0 z0 w0 y10 y20 k)

/- Algorithm 15.9 (1) `x`-iterate sequence for the `ℓ¹`-regularized least-squares split
problem. -/
section

variable (A : X →ₗ[ℝ] Y) (b : Y) (lam : ℝ) (ρ : PosReal)
variable (x0 : X) (z0 : Y) (w0 : X) (y10 : Y) (y20 : X)

local notation "x[" k "]" =>
  (l1_regularized_least_squares_admm_v2_x A b lam ρ x0 z0 w0 y10 y20 k : X)
local notation "z[" k "]" =>
  (l1_regularized_least_squares_admm_v2_z A b lam ρ x0 z0 w0 y10 y20 k : Y)
local notation "w[" k "]" =>
  (l1_regularized_least_squares_admm_v2_w A b lam ρ x0 z0 w0 y10 y20 k : X)
local notation "y1[" k "]" =>
  (l1_regularized_least_squares_admm_v2_y1 A b lam ρ x0 z0 w0 y10 y20 k : Y)
local notation "y2[" k "]" =>
  (l1_regularized_least_squares_admm_v2_y2 A b lam ρ x0 z0 w0 y10 y20 k : X)
local notation "f1" =>
  (fun x : X ↦ ((lam * ‖x‖₁ : ℝ) : EReal))
local notation "f2" =>
  (fun z : Y ↦ ((((1 / 2 : ℝ) * ‖z - b‖ ^ (2 : ℕ) : ℝ)) : EReal))

/- The `x`-iterate sequence starts at the prescribed initial point `x⁰ = x0`. -/
end

end
