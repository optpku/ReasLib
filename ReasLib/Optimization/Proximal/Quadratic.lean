/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Proximal.Basic
public import ReasLib.Optimization.Proximal.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import ReasLib.Lean.PrivateAccess
import Mathlib.Algebra.Order.Star.Real

/-!
# Proximal mapping of a quadratic-affine function

For a positive semidefinite real matrix `A` and linear coefficient `b`,
the proximal point of `y ↦ ⟪A y, y⟫ / 2 + ⟪b, y⟫` at `x` is the unique
solution of `(A + I) u = x - b`. Completing the square around this point
expresses the objective gap as the sum of the nonnegative quadratic form
of `A` and half the squared distance to `u`, which gives uniqueness.
-/

@[expose] public section

open Matrix
open scoped RealInnerProductSpace

noncomputable section

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The shifted-inverse center obtained by applying `(A + I)⁻¹` to `x - b`. -/
noncomputable def quadratic_prox_center (A : Matrix ι ι ℝ) (b x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ((A + 1)⁻¹).toEuclideanLin (x - b)

/-- The real quadratic-affine objective at `y` plus the squared-distance penalty from `x`. -/
def quadratic_penalized_value (A : Matrix ι ι ℝ) (b x y : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ⟪A.toEuclideanLin y, y⟫ + ⟪b, y⟫ + (1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ)

/-- The quadratic remainder `(1 / 2) ⟪A z, z⟫ + (1 / 2) ‖z‖²`. -/
def quadratic_prox_error (A : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ⟪A.toEuclideanLin z, z⟫ + (1 / 2 : ℝ) * ‖z‖ ^ (2 : ℕ)

/-- For a positive-semidefinite matrix, the shifted-inverse center solves
the normal equation `(A + I) u = x - b`. -/
lemma shifted_inverse_solves_quadratic_normal_equation
    (A : Matrix ι ι ℝ) (hA : A.PosSemidef) (b x : EuclideanSpace ℝ ι) :
    (A + 1).toEuclideanLin (quadratic_prox_center A b x) = x - b := by
  -- Positive semidefiniteness of `A` makes `A + I` positive definite, hence invertible.
  have hpd : (A + 1).PosDef := by
    simpa [add_comm] using
      (Matrix.PosDef.add_posSemidef (A := (1 : Matrix ι ι ℝ)) (B := A) Matrix.PosDef.one hA)
  have hdet : IsUnit (A + 1).det :=
    (Matrix.isUnit_iff_isUnit_det (A + 1)).mp hpd.isUnit
  -- Push the Euclidean equality to coordinates, where it is the standard matrix identity
  -- `(A + I) (A + I)⁻¹ = I`.
  ext i
  have hEq :
      (((A + 1).toEuclideanLin (quadratic_prox_center A b x)).ofLp) i = ((x - b).ofLp) i := by
    rw [quadratic_prox_center, Matrix.ofLp_toLpLin 2 2 (A + 1),
      Matrix.ofLp_toLpLin 2 2 ((A + 1)⁻¹), ← Matrix.toLin'_mul_apply,
      Matrix.mul_nonsing_inv _ hdet, Matrix.toLin'_one]
    rfl
  simpa using hEq

/-- For a positive-semidefinite matrix, the quadratic penalized value at the shifted-inverse
center plus `z` equals its center value plus the quadratic remainder at `z`. -/
lemma quadratic_penalized_value_center_add_error
    (A : Matrix ι ι ℝ) (hA : A.PosSemidef) (b x z : EuclideanSpace ℝ ι) :
    quadratic_penalized_value A b x (quadratic_prox_center A b x + z) =
      quadratic_penalized_value A b x (quadratic_prox_center A b x) + quadratic_prox_error A z := by
  let u : EuclideanSpace ℝ ι := quadratic_prox_center A b x
  -- Rewrite the linear term using the normal equation satisfied by `u`.
  have hu : (A + 1).toEuclideanLin u = x - b := by
    simpa [u] using shifted_inverse_solves_quadratic_normal_equation A hA b x
  have hu' : A.toEuclideanLin u + u = x - b := by
    simpa [Matrix.toEuclideanLin.map_add, u] using hu
  -- Symmetry of `A` identifies the two mixed quadratic terms.
  have hsymmetric : (A.toEuclideanLin).IsSymmetric :=
    (Matrix.isSymmetric_toEuclideanLin_iff).2 hA.1
  have hzsymm : ⟪A.toEuclideanLin z, u⟫ = ⟪A.toEuclideanLin u, z⟫ := by
    calc
      ⟪A.toEuclideanLin z, u⟫ = ⟪z, A.toEuclideanLin u⟫ := hsymmetric z u
      _ = ⟪A.toEuclideanLin u, z⟫ := by simp [real_inner_comm]
  have hu_inner : ⟪A.toEuclideanLin u, z⟫ + ⟪u, z⟫ = ⟪x - b, z⟫ := by
    simpa [inner_add_left] using congrArg (fun w : EuclideanSpace ℝ ι => ⟪w, z⟫) hu'
  have hu_inner' : ⟪A.toEuclideanLin u, z⟫ + ⟪u, z⟫ = ⟪x, z⟫ - ⟪b, z⟫ := by
    simpa [inner_sub_left] using hu_inner
  have hsub : u + z - x = (u - x) + z := by
    abel_nf
  unfold quadratic_penalized_value quadratic_prox_error
  rw [LinearMap.map_add, inner_add_left, inner_add_right, inner_add_right, inner_add_right, hsub,
    norm_add_sq_real]
  have hcross :
      ⟪A.toEuclideanLin u, z⟫ + ⟪A.toEuclideanLin z, u⟫ + 2 * ⟪u - x, z⟫ + 2 * ⟪b, z⟫ = 0 := by
    -- After the symmetry rewrite, the mixed terms cancel exactly by the normal equation.
    rw [inner_sub_left]
    nlinarith [hu_inner', hzsymm]
  nlinarith [hcross]

/-- The quadratic remainder is nonnegative when the matrix is positive semidefinite. -/
lemma quadratic_prox_error_nonneg
    (A : Matrix ι ι ℝ) (hA : A.PosSemidef) (z : EuclideanSpace ℝ ι) :
    0 ≤ quadratic_prox_error A z := by
  have hpositive : (A.toEuclideanLin).IsPositive :=
    (Matrix.isPositive_toEuclideanLin_iff).2 hA
  unfold quadratic_prox_error
  -- Each summand is nonnegative: the first by positivity of `A`, the second by being a norm
  -- square.
  have hquad : 0 ≤ ⟪A.toEuclideanLin z, z⟫ := by
    simpa [real_inner_comm] using hpositive.inner_nonneg_right z
  have hnorm : 0 ≤ ‖z‖ ^ (2 : ℕ) := sq_nonneg ‖z‖
  nlinarith

/-- The proximal mapping of a positive-semidefinite Euclidean quadratic-affine function
at `x` is the singleton containing `((A + I)⁻¹) (x - b)`. -/
theorem prox_quadratic_affine_function_eq_singleton
    (A : Matrix ι ι ℝ) (hA : A.PosSemidef) (b x : EuclideanSpace ℝ ι) :
    prox[fun y : EuclideanSpace ℝ ι ↦ (((1 / 2 : ℝ) * ⟪A.toEuclideanLin y, y⟫ + ⟪b, y⟫ : ℝ) : EReal)] x =
      {((A + 1)⁻¹).toEuclideanLin (x - b)} := by
  let f : EuclideanSpace ℝ ι → EReal :=
    fun y : EuclideanSpace ℝ ι ↦ (((1 / 2 : ℝ) * ⟪A.toEuclideanLin y, y⟫ + ⟪b, y⟫ : ℝ) : EReal)
  let u : EuclideanSpace ℝ ι := quadratic_prox_center A b x
  have hu_min : u ∈ prox[f] x := by
    rw [mem_proximal_mapping_iff, isMinOn_univ_iff]
    intro y
    change ((quadratic_penalized_value A b x u : ℝ) : EReal) ≤
      ((quadratic_penalized_value A b x y : ℝ) : EReal)
    -- Recenter the objective at `u`; the remaining error term is nonnegative.
    have hz : y = u + (y - u) := by
      abel_nf
    rw [hz, quadratic_penalized_value_center_add_error A hA b x (y - u)]
    have hnonneg : 0 ≤ quadratic_prox_error A (y - u) :=
      quadratic_prox_error_nonneg A hA (y - u)
    exact_mod_cast le_add_of_nonneg_right hnonneg
  rw [Set.eq_singleton_iff_unique_mem]
  constructor
  · simpa [f, u, quadratic_prox_center] using hu_min
  · intro y hy
    rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hy
    -- Compare the minimizing inequalities in both directions to force the quadratic error to
    -- vanish.
    have hyuE := hy u
    change ((quadratic_penalized_value A b x y : ℝ) : EReal) ≤
      ((quadratic_penalized_value A b x u : ℝ) : EReal) at hyuE
    have hyu : quadratic_penalized_value A b x y ≤ quadratic_penalized_value A b x u := by
      exact_mod_cast hyuE
    have huy : quadratic_penalized_value A b x u ≤ quadratic_penalized_value A b x y := by
      have hz : y = u + (y - u) := by
        abel_nf
      rw [hz, quadratic_penalized_value_center_add_error A hA b x (y - u)]
      have hnonneg : 0 ≤ quadratic_prox_error A (y - u) :=
        quadratic_prox_error_nonneg A hA (y - u)
      exact le_add_of_nonneg_right hnonneg
    have hEq : quadratic_penalized_value A b x y = quadratic_penalized_value A b x u :=
      le_antisymm hyu huy
    have hz : y = u + (y - u) := by
      abel_nf
    rw [hz, quadratic_penalized_value_center_add_error A hA b x (y - u)] at hEq
    have herror_zero : quadratic_prox_error A (y - u) = 0 := by
      linarith
    have hnorm_sq : ‖y - u‖ ^ (2 : ℕ) = 0 := by
      have hnonneg : 0 ≤ ⟪A.toEuclideanLin (y - u), y - u⟫ := by
        have hpositive : (A.toEuclideanLin).IsPositive :=
          (Matrix.isPositive_toEuclideanLin_iff).2 hA
        simpa [real_inner_comm] using hpositive.inner_nonneg_right (y - u)
      unfold quadratic_prox_error at herror_zero
      nlinarith
    have hzero : y - u = 0 := by
      exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hnorm_sq)
    have hy_eq_u : y = u := sub_eq_zero.mp hzero
    simpa [u, quadratic_prox_center] using hy_eq_u

end

section
universe u
variable {E : Type u} [NormedAddCommGroup E]
open scoped Pointwise RealInnerProductSpace
variable [InnerProductSpace ℝ E]
open InnerProductSpace (toDualMap)

/-- Adding the quadratic-linear perturbation `(c / 2) ‖u‖² + ⟪a, u⟫` with `-1 < c`
transforms the proximal mapping into that of the objective scaled by `(c + 1)⁻¹` at the
shifted point `(c + 1)⁻¹ • (x - a)`. -/
public theorem proximal_mapping_quadratic_perturbation
    (g : E → EReal) (c : ℝ) (hc : -1 < c) (a x : E) :
    prox[g + fun u ↦ (((c / 2 : ℝ) * ‖u‖ ^ 2 + ⟪a, u⟫ : ℝ) : EReal)] x =
      prox[((c + 1)⁻¹ : EReal) • g] (((c + 1)⁻¹) • (x - a)) := by
  set f : E → EReal := g + fun u ↦ (((c / 2 : ℝ) * ‖u‖ ^ 2 + ⟪a, u⟫ : ℝ) : EReal)
  set s : ℝ := c + 1
  set x' : E := s⁻¹ • (x - a)
  set g' : E → EReal := (s⁻¹ : EReal) • g
  set δ : ℝ := (1 / 2 : ℝ) * ‖x‖ ^ 2 - ((c + 1) / 2 : ℝ) * ‖x'‖ ^ 2
  have hs : 0 < s := by
    dsimp [s]
    linarith
  have hs_mul_inv : (s : EReal) * (s⁻¹ : EReal) = 1 := by
    change ((s * s⁻¹ : ℝ) : EReal) = 1
    exact_mod_cast mul_inv_cancel₀ hs.ne'
  have hobjective (u : E) :
      proximal_objective f x u =
        ((s : EReal) * proximal_objective g' x' u) +
          (δ : EReal) := by
    have hreal :
        (((c / 2 : ℝ) * ‖u‖ ^ 2) + ⟪a, u⟫ : ℝ) + (1 / 2 : ℝ) * ‖u - x‖ ^ 2 =
          s * ((1 / 2 : ℝ) * ‖u - x'‖ ^ 2) + δ := by
      rw [norm_sub_sq_real, norm_sub_sq_real, inner_smul_right, inner_sub_right]
      rw [real_inner_comm a u]
      simp only [x', δ, s, one_div]
      set α : ℝ := ⟪a, u⟫
      set β : ℝ := ⟪u, x⟫
      ring_nf
      have hsum : c * (1 + c)⁻¹ + (1 + c)⁻¹ = (1 : ℝ) := by
        calc
          c * (1 + c)⁻¹ + (1 + c)⁻¹ = (c + 1) * (1 + c)⁻¹ := by ring
          _ = 1 := by
            rw [show c + 1 = 1 + c by ring, mul_inv_cancel₀]
            linarith
      have hα : α * 2 = c * α * (1 + c)⁻¹ * 2 + α * (1 + c)⁻¹ * 2 := by
        calc
          α * 2 = (c * (1 + c)⁻¹ + (1 + c)⁻¹) * (α * 2) := by rw [hsum, one_mul]
          _ = c * α * (1 + c)⁻¹ * 2 + α * (1 + c)⁻¹ * 2 := by ring
      have hβ : β * 2 = c * β * (1 + c)⁻¹ * 2 + β * (1 + c)⁻¹ * 2 := by
        calc
          β * 2 = (c * (1 + c)⁻¹ + (1 + c)⁻¹) * (β * 2) := by rw [hsum, one_mul]
          _ = c * β * (1 + c)⁻¹ * 2 + β * (1 + c)⁻¹ * 2 := by ring
      nlinarith [hα, hβ]
    have hreal_ereal :
        (((((c / 2 : ℝ) * ‖u‖ ^ 2) + ⟪a, u⟫ +
            (1 / 2 : ℝ) * ‖u - x‖ ^ 2 : ℝ)) : EReal) =
          (((s * ((1 / 2 : ℝ) * ‖u - x'‖ ^ 2) + δ : ℝ) : EReal)) := by
      exact_mod_cast hreal
    calc
      proximal_objective f x u
        = g u + (((((c / 2 : ℝ) * ‖u‖ ^ 2) + ⟪a, u⟫ +
            (1 / 2 : ℝ) * ‖u - x‖ ^ 2 : ℝ)) : EReal) := by
            simp [f, proximal_objective, EReal.coe_add, EReal.coe_mul, add_assoc, add_comm]
      _ = g u + (((s * ((1 / 2 : ℝ) * ‖u - x'‖ ^ 2) + δ : ℝ) : EReal)) := by
            rw [hreal_ereal]
      _ = g u + ((s : EReal) *
            ((((1 / 2 : ℝ) * ‖u - x'‖ ^ 2 : ℝ)) : EReal)) + (δ : EReal) := by
            rw [EReal.coe_add, EReal.coe_mul]
            ac_rfl
      _ = ((s : EReal) * proximal_objective g' x' u) + (δ : EReal) := by
            have hg :
                (s : EReal) * ((s⁻¹ : EReal) * g u) = g u := by
              simpa [mul_assoc] using congrArg (fun z : EReal ↦ z * g u) hs_mul_inv
            dsimp [proximal_objective]
            rw [EReal.left_distrib_of_nonneg_of_ne_top]
            · let q : EReal := ((((1 / 2 : ℝ) * ‖u - x'‖ ^ 2 : ℝ)) : EReal)
              simpa [g', q, add_assoc] using
                congrArg
                  (fun t : EReal ↦ t + ((s : EReal) * q) + (δ : EReal))
                  hg.symm
            · exact_mod_cast hs.le
            · exact EReal.coe_ne_top _
  simpa [f, g', s, x'] using
    prox_eq_of_proximal_objective_eq_pos_mul_add_const
      hs hobjective

end
