/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.RoundingUpdate
public import ReasLib.Analysis.Convex.RoundingPotential
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import ReasLib.Analysis.Convex.OneSidedRounding
import ReasLib.Analysis.Matrix.EuclideanAction
import Mathlib.Algebra.Order.Star.Real

/-!
# Determinant gains in ellipsoid rounding

For centrally symmetric and one-sided rounding, the determinant ratio of
the updated matrix to the original matrix is expressed using the dimension,
the dual norm of the added vector, and the step parameter. The logarithms
of these ratios give scalar potentials.

In dimension at least two, the module identifies a maximizing step on
`[0, 1)` under the respective dual-norm conditions, evaluates the
potential there, and gives logarithmic and rational lower bounds.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 7.
-/

public section

noncomputable section

open Matrix
open scoped PositiveDefMatrixNorm

variable {n : ℕ}

/-- The quantity `σ = (1 / n) ‖g‖_{G,*}² - 1` appearing in the determinant estimate. -/
@[expose] def rankOneUpdateSigma
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (‖g‖[⟨G, hG⟩,*] ^ (2 : ℕ)) / n - 1

/-- Expanding `rankOneUpdateSigma G g` gives `(‖g‖_{G,*}^2 / n) - 1`. -/
theorem rankOneUpdateSigma_def
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g : EuclideanSpace ℝ (Fin n)) :
    rankOneUpdateSigma G hG g =
      (‖g‖[⟨G, hG⟩,*] ^ (2 : ℕ)) / n - 1 :=
  rfl

/-- The logarithmic determinant potential
`V(α) = log (1 + α (n (1 + σ) - 1)) + (n - 1) log (1 - α)`. -/
@[expose] def rankOneUpdatePotential
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g : EuclideanSpace ℝ (Fin n)) (α : ℝ) : ℝ :=
  centralSymmetryRoundingObjective n (rankOneUpdateSigma G hG g) α

/-- Expanding `rankOneUpdatePotential G g α` gives the explicit closed form for `V(α)`. -/
theorem rankOneUpdatePotential_def
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    rankOneUpdatePotential G hG g α =
      Real.log (1 + α * ((n : ℝ) * (1 + rankOneUpdateSigma G hG g) - 1)) +
        ((n : ℝ) - 1) * Real.log (1 - α) := by
  simp [rankOneUpdatePotential, centralSymmetryRoundingObjective]

/-- The candidate maximizer `α* = σ / (n (1 + σ) - 1)` for the potential `V`. -/
@[expose] def rankOneUpdateOptimalAlpha
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g : EuclideanSpace ℝ (Fin n)) : ℝ :=
  centralSymmetryRoundingAlphaStar n (rankOneUpdateSigma G hG g)

/-- Expanding `rankOneUpdateOptimalAlpha G g` gives the explicit formula for `α*`. -/
theorem rankOneUpdateOptimalAlpha_def
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g : EuclideanSpace ℝ (Fin n)) :
    rankOneUpdateOptimalAlpha G hG g =
      rankOneUpdateSigma G hG g /
        ((n : ℝ) * (1 + rankOneUpdateSigma G hG g) - 1) := by
  simp [rankOneUpdateOptimalAlpha, centralSymmetryRoundingAlphaStar]

/-- If `2 ≤ n` and `σ = (1 / n) ‖g‖_{G,*}^2 - 1` is positive, then the candidate maximizer
`α* = σ / (n (1 + σ) - 1)` lies in the interval `[0, 1)`. -/
theorem rankOneUpdateOptimalAlpha_mem_Ico
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g : EuclideanSpace ℝ (Fin n)) (hn : 2 ≤ n)
    (hσ : 0 < rankOneUpdateSigma G hG g) :
    rankOneUpdateOptimalAlpha G hG g ∈ Set.Ico (0 : ℝ) 1 := by
  simpa [rankOneUpdateOptimalAlpha] using
    centralSymmetryRoundingAlphaStar_mem_Ico hn hσ.le

/-- In positive dimension, for a positive-definite `G` and `α ∈ [0, 1)`,
the determinant ratio of the rank-one interpolation is
`(1 - α)^(n - 1) (1 + α (n (1 + σ) - 1))`. -/
lemma rankOneUpdatedMatrix_detRatio_of_pos
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g : EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (hn : 0 < n) (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    Matrix.det (centralSymmetricRoundingUpdatedMatrix G g α) / Matrix.det G =
      (1 - α) ^ (n - 1) *
        (1 + α * (((n : ℝ) * (1 + rankOneUpdateSigma G hG g)) - 1)) := by
  let r : ℝ := ‖g‖[⟨G, hG⟩,*]
  let t : ℝ := α / (1 - α)
  have hdetG_unit : IsUnit (Matrix.det G) :=
    (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
  have hdetG_ne : Matrix.det G ≠ 0 := isUnit_iff_ne_zero.mp hdetG_unit
  have hone_sub_pos : 0 < 1 - α := by
    linarith [hα.2]
  have hone_sub_ne : 1 - α ≠ 0 := hone_sub_pos.ne'
  have hr_sq :
      r ^ (2 : ℕ) = inner ℝ g ((Matrix.toEuclideanLin G⁻¹) g) :=
    positiveDefMatrixNorm_dualNorm_sq_eq_inner_inv ⟨G, hG⟩ g
  have hmatrix :
      centralSymmetricRoundingUpdatedMatrix G g α =
        (1 - α) • (G + t • Matrix.vecMulVec g g) := by
    -- Pull out the common factor `(1 - α)` so the remaining determinant is a rank-one update.
    rw [centralSymmetricRoundingUpdatedMatrix_eq]
    ext i j
    dsimp [t]
    field_simp [hone_sub_ne]
  have hpow :
      (1 - α) ^ n = (1 - α) ^ (n - 1) * (1 - α) := by
    cases n with
    | zero =>
        cases Nat.not_lt_zero _ hn
    | succ k =>
        rw [pow_succ, Nat.succ_sub_one]
  have hpow_card :
      (1 - α) ^ Fintype.card (Fin n) = (1 - α) ^ (n - 1) * (1 - α) := by
    simpa using hpow
  have hcore :
      Matrix.det (G + t • Matrix.vecMulVec g g) =
        Matrix.det G * (1 + t * r ^ (2 : ℕ)) := by
    -- Apply the matrix determinant lemma and collapse the `1 × 1` correction factor.
    calc
      Matrix.det (G + t • Matrix.vecMulVec g g)
          = Matrix.det G *
              (1 + Matrix.replicateRow (Fin 1) g.ofLp * G⁻¹ *
                Matrix.replicateCol (Fin 1) ((t • g).ofLp)).det := by
              simpa [Matrix.vecMulVec_eq (Fin 1)] using
                (@Matrix.det_add_replicateCol_mul_replicateRow
                  (Fin n) ℝ _ _ _ (Fin 1) inferInstance G
                  hdetG_unit ((t • g).ofLp) g.ofLp)
      _ = Matrix.det G * (1 + t * inner ℝ g ((Matrix.toEuclideanLin G⁻¹) g)) := by
            rw [Matrix.det_one_add_rankOneCorrection G g t]
      _ = Matrix.det G * (1 + t * r ^ (2 : ℕ)) := by
            rw [hr_sq]
  have hn_cast_ne : (n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hn)
  -- Rewrite the determinant ratio and then fold the squared dual norm into `σ`.
  rw [hmatrix, Matrix.det_smul, hcore]
  rw [hpow_card]
  dsimp [t, r]
  rw [rankOneUpdateSigma_def]
  field_simp [hdetG_ne, hone_sub_ne, hn_cast_ne]
  ring

/-- The logarithmic potential `V(α)` agrees with the determinant ratio
`log (det G(α) / det G)`. -/
theorem rankOneUpdatePotential_eq_log_det_ratio
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g : EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    rankOneUpdatePotential G hG g α =
      Real.log (Matrix.det (centralSymmetricRoundingUpdatedMatrix G g α) / Matrix.det G) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hg0 : g = 0 := Subsingleton.elim _ _
    subst hg0
    -- In dimension `0`, the determinants are `1`, and the scalar objective collapses to
    -- `log (1 - α) - log (1 - α)`.
    have hlog_cancel : Real.log (1 + -α) + -Real.log (1 - α) = 0 := by
      rw [show 1 + -α = 1 - α by ring]
      ring
    simpa [rankOneUpdatePotential_def, centralSymmetricRoundingUpdatedMatrix_eq, rankOneUpdateSigma,
      Matrix.det_fin_zero] using hlog_cancel
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  let σ := rankOneUpdateSigma G hG g
  have hσrfl : σ = rankOneUpdateSigma G hG g := rfl
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    exact Nat.cast_pred hn
  have hone_sub_pos : 0 < 1 - α := by
    linarith [hα.2]
  have hn_cast_ne : (n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hn)
  have harg_pos :
      0 < 1 + α * (((n : ℝ) * (1 + σ)) - 1) := by
    have hrewrite :
        1 + α * (((n : ℝ) * (1 + σ)) - 1) =
          (1 - α) + α * (‖g‖[⟨G, hG⟩,*] ^ (2 : ℕ)) := by
      rw [hσrfl, rankOneUpdateSigma_def]
      field_simp [hn_cast_ne]
      ring
    rw [hrewrite]
    have hnorm_sq_nonneg : 0 ≤ ‖g‖[⟨G, hG⟩,*] ^ (2 : ℕ) := by
      positivity
    have hterm_nonneg : 0 ≤ α * (‖g‖[⟨G, hG⟩,*] ^ (2 : ℕ)) := by
      exact mul_nonneg hα.1 hnorm_sq_nonneg
    linarith [hone_sub_pos, hterm_nonneg]
  -- Rewrite the determinant ratio into the same product of logarithmic factors as `V(α)`.
  rw [rankOneUpdatedMatrix_detRatio_of_pos G hG g hn hα, rankOneUpdatePotential_def,
    Real.log_mul (pow_ne_zero _ hone_sub_pos.ne') harg_pos.ne', Real.log_pow, hcast]
  ring

/-- If `2 ≤ n` and `σ = (1 / n) ‖g‖_{G,*}^2 - 1` is positive, then `V(α)` attains
its maximum on `[0, 1)` at `α* = σ / (n (1 + σ) - 1)`. -/
theorem rankOneUpdatePotential_isMaxOn_optimalAlpha
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g : EuclideanSpace ℝ (Fin n)) (hn : 2 ≤ n)
    (hσ : 0 < rankOneUpdateSigma G hG g) :
    IsMaxOn (rankOneUpdatePotential G hG g) (Set.Ico (0 : ℝ) 1)
      (rankOneUpdateOptimalAlpha G hG g) := by
  have hα :
      rankOneUpdateOptimalAlpha G hG g ∈ Set.Ico (0 : ℝ) 1 :=
    rankOneUpdateOptimalAlpha_mem_Ico G hG g hn hσ
  exact (centralSymmetryRoundingObjective_isMaxOn_iff hn hσ.le hα).2 rfl

/-- If `2 ≤ n` and `σ = (1 / n) ‖g‖_{G,*}^2 - 1` is positive, then evaluating `V` at `α*` gives
`log (1 + σ) + (n - 1) log ((n - 1) (1 + σ) / (n (1 + σ) - 1))`. -/
theorem rankOneUpdatePotential_at_optimalAlpha
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g : EuclideanSpace ℝ (Fin n)) (hn : 2 ≤ n)
    (hσ : 0 < rankOneUpdateSigma G hG g) :
    rankOneUpdatePotential G hG g (rankOneUpdateOptimalAlpha G hG g) =
      Real.log (1 + rankOneUpdateSigma G hG g) +
        ((n : ℝ) - 1) *
          Real.log
            (((n : ℝ) - 1) * (1 + rankOneUpdateSigma G hG g) /
              ((n : ℝ) * (1 + rankOneUpdateSigma G hG g) - 1)) := by
  have hn' : (2 : ℝ) ≤ n := by
    exact_mod_cast hn
  have hcoeff :
      ((n : ℝ) * (1 + rankOneUpdateSigma G hG g) - 1) ≠ 0 := by
    have hcoeff_pos : 0 < (n : ℝ) * (1 + rankOneUpdateSigma G hG g) - 1 := by
      nlinarith
    exact ne_of_gt hcoeff_pos
  have hvalue :
      centralSymmetryRoundingObjective n (rankOneUpdateSigma G hG g)
          (centralSymmetryRoundingAlphaStar n (rankOneUpdateSigma G hG g)) =
        Real.log (1 + rankOneUpdateSigma G hG g) +
          ((n : ℝ) - 1) *
            Real.log
              (((n : ℝ) - 1) * (1 + rankOneUpdateSigma G hG g) /
                ((n : ℝ) * (1 + rankOneUpdateSigma G hG g) - 1)) :=
    centralSymmetryRoundingObjective_alphaStar_value hcoeff
  simpa [rankOneUpdatePotential, rankOneUpdateOptimalAlpha] using hvalue

/-- If `2 ≤ n` and `σ = (1 / n) ‖g‖_{G,*}^2 - 1` is positive, then the optimal value of `V` is
bounded below by `log (1 + σ) - σ / (1 + σ)`. -/
theorem rankOneUpdatePotential_optimalAlpha_lower_bound_log
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g : EuclideanSpace ℝ (Fin n)) (hn : 2 ≤ n)
    (hσ : 0 < rankOneUpdateSigma G hG g) :
    Real.log (1 + rankOneUpdateSigma G hG g) -
        rankOneUpdateSigma G hG g / (1 + rankOneUpdateSigma G hG g) ≤
      rankOneUpdatePotential G hG g (rankOneUpdateOptimalAlpha G hG g) := by
  let σ := rankOneUpdateSigma G hG g
  have hσrfl : σ = rankOneUpdateSigma G hG g := rfl
  have hαmem : rankOneUpdateOptimalAlpha G hG g ∈ Set.Ico (0 : ℝ) 1 :=
    rankOneUpdateOptimalAlpha_mem_Ico G hG g hn hσ
  have hn' : (2 : ℝ) ≤ n := by
    exact_mod_cast hn
  have hn1_nonneg : 0 ≤ (n : ℝ) - 1 := by
    linarith
  have hn1_pos : 0 < (n : ℝ) - 1 := by
    linarith
  have hcoeff_pos : 0 < (n : ℝ) * (1 + σ) - 1 := by
    have hσ1 : 1 ≤ 1 + σ := by
      linarith
    nlinarith
  have hcoeff : ((n : ℝ) * (1 + σ) - 1) ≠ 0 := hcoeff_pos.ne'
  have hσ1_pos : 0 < 1 + σ := by
    linarith
  have hone_sub_scalar :
      ((n : ℝ) - 1) * (1 + σ) / ((n : ℝ) * (1 + σ) - 1) =
        1 - centralSymmetryRoundingAlphaStar n σ := by
    dsimp [centralSymmetryRoundingAlphaStar]
    field_simp [hcoeff]
    ring_nf
  have hone_sub :
      ((n : ℝ) - 1) * (1 + σ) / ((n : ℝ) * (1 + σ) - 1) =
        1 - rankOneUpdateOptimalAlpha G hG g := by
    -- Switch back from the scalar owner `α*` to the matrix specialization.
    simpa [rankOneUpdateOptimalAlpha, hσrfl] using hone_sub_scalar
  have hratio :
      ((n : ℝ) - 1) *
          (rankOneUpdateOptimalAlpha G hG g /
            (1 - rankOneUpdateOptimalAlpha G hG g)) =
        σ / (1 + σ) := by
    have hratio_scalar :
        ((n : ℝ) - 1) *
            (centralSymmetryRoundingAlphaStar n σ /
              (1 - centralSymmetryRoundingAlphaStar n σ)) =
          σ / (1 + σ) := by
      rw [← hone_sub_scalar]
      dsimp [centralSymmetryRoundingAlphaStar]
      field_simp [hcoeff, hσ1_pos.ne', hn1_pos.ne']
    -- Reuse the scalar ratio identity after identifying the specialized `α*`.
    simpa [rankOneUpdateOptimalAlpha, hσrfl] using hratio_scalar
  have hbound_raw :
      -(((n : ℝ) - 1) * Real.log (1 - rankOneUpdateOptimalAlpha G hG g)) ≤
        ((n : ℝ) - 1) *
          (rankOneUpdateOptimalAlpha G hG g /
            (1 - rankOneUpdateOptimalAlpha G hG g)) := by
    have hbase := Real.neg_log_one_sub_le_div hαmem
    have hmul := mul_le_mul_of_nonneg_left hbase hn1_nonneg
    simpa [neg_mul, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hmul
  have hbound :
      -(σ / (1 + σ)) ≤
        ((n : ℝ) - 1) * Real.log (1 - rankOneUpdateOptimalAlpha G hG g) := by
    rw [hratio] at hbound_raw
    linarith
  have hvalue :
      rankOneUpdatePotential G hG g (rankOneUpdateOptimalAlpha G hG g) =
        Real.log (1 + σ) +
          ((n : ℝ) - 1) * Real.log (1 - rankOneUpdateOptimalAlpha G hG g) := by
    -- Rewrite the second logarithmic argument in the closed formula as `1 - α*`.
    rw [rankOneUpdatePotential_at_optimalAlpha G hG g hn hσ, hσrfl, hone_sub]
  -- Insert the logarithmic lower bound into the explicit value formula at `α*`.
  calc
    Real.log (1 + σ) - σ / (1 + σ)
        = Real.log (1 + σ) + (-(σ / (1 + σ))) := by
            ring
    _ ≤ Real.log (1 + σ) +
          (((n : ℝ) - 1) * Real.log (1 - rankOneUpdateOptimalAlpha G hG g)) := by
            simpa [add_comm, add_left_comm, add_assoc] using
              add_le_add_left hbound (Real.log (1 + σ))
    _ = rankOneUpdatePotential G hG g (rankOneUpdateOptimalAlpha G hG g) := by
          rw [hvalue]

/-- If `2 ≤ n` and `σ = (1 / n) ‖g‖_{G,*}^2 - 1` is positive, then the optimal value
of `V` is bounded below by `σ² / ((1 + σ) (2 + σ))`. -/
theorem rankOneUpdatePotential_optimalAlpha_lower_bound_rational
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g : EuclideanSpace ℝ (Fin n)) (hn : 2 ≤ n)
    (hσ : 0 < rankOneUpdateSigma G hG g) :
    (rankOneUpdateSigma G hG g ^ (2 : ℕ)) /
        ((1 + rankOneUpdateSigma G hG g) * (2 + rankOneUpdateSigma G hG g)) ≤
      rankOneUpdatePotential G hG g (rankOneUpdateOptimalAlpha G hG g) := by
  let σ := rankOneUpdateSigma G hG g
  have hgap : σ ^ (2 : ℕ) / ((1 + σ) * (2 + σ)) ≤
      Real.log (1 + σ) - σ / (1 + σ) :=
    Real.log_one_add_sub_div_ge_sq_div hσ.le
  have hlog :
      Real.log (1 + σ) - σ / (1 + σ) ≤
        rankOneUpdatePotential G hG g (rankOneUpdateOptimalAlpha G hG g) :=
    rankOneUpdatePotential_optimalAlpha_lower_bound_log G hG g hn hσ
  -- Chain the scalar gap estimate with the logarithmic lower bound at `α*`.
  exact le_trans hgap hlog


variable {n : ℕ}

/-- The two-logarithm determinant potential evaluated at the dual radius of `g` for the
positive-definite shape `G`. -/
@[expose] def oneSidedRoundingPotential
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (g : EuclideanSpace ℝ (Fin n)) (α : ℝ) : ℝ :=
  OneSidedRounding.potential n ‖g‖[G,*] α

/-- The matrix rounding potential expands into two logarithms at the dual radius of `g`, with
weights `2` and `n - 1`. -/
theorem oneSidedRoundingPotential_def
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (g : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    oneSidedRoundingPotential G g α =
      2 * Real.log (1 + α * ((‖g‖[G,*] - 1) / 2)) +
        ((n : ℝ) - 1) * Real.log (1 - α) :=
  rfl

/-- The normalized excess `(r - n) / (n + 1)` of the dual radius `r` of `g` for the shape `G`. -/
@[expose] def oneSidedRoundingSigma
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (g : EuclideanSpace ℝ (Fin n)) : ℝ :=
  OneSidedRounding.sigma n ‖g‖[G,*]

/-- The matrix rounding excess is `(r - n) / (n + 1)` at the dual radius `r` of `g`. -/
theorem oneSidedRoundingSigma_def
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (g : EuclideanSpace ℝ (Fin n)) :
    oneSidedRoundingSigma G g =
      (‖g‖[G,*] - (n : ℝ)) / ((n : ℝ) + 1) :=
  rfl

/-- The one-sided rounding step `(2 / (n + 1)) ((r - n) / (r - 1))` at the dual radius `r` of `g`.
-/
@[expose] def oneSidedRoundingAlphaStar
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (g : EuclideanSpace ℝ (Fin n)) : ℝ :=
  OneSidedRounding.alphaStar n ‖g‖[G,*]

/-- The matrix rounding step lies in `[0, 1)` if the dual radius is at least the dimension and the
dimension is at least two. -/
theorem oneSidedRoundingAlphaStar_mem_Ico
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (g : EuclideanSpace ℝ (Fin n)) (hn : 2 ≤ n)
    (hr : (n : ℝ) ≤ ‖g‖[G,*]) :
    oneSidedRoundingAlphaStar G g ∈ Set.Ico (0 : ℝ) 1 :=
  OneSidedRounding.alphaStar_mem_Ico n ‖g‖[G,*] hn hr

/-- In dimension one the rounding step is zero at dual radius one and is one at every other dual
radius. -/
theorem oneSidedRoundingAlphaStar_eq_if_dualRadius_eq_one_of_dim_one
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (g : EuclideanSpace ℝ (Fin n))
    (hn : n = 1) :
    oneSidedRoundingAlphaStar G g = if ‖g‖[G,*] = 1 then 0 else 1 := by
  -- Rewrite the closed form for `α*` after substituting the one-dimensional parameter.
  subst hn
  by_cases hr1 : ‖g‖[G,*] = 1
  · -- On the boundary `r = 1`, the numerator vanishes, so the conventionally-defined ratio is `0`.
    simp [oneSidedRoundingAlphaStar, OneSidedRounding.alphaStar, hr1]
  · -- Away from the boundary, the scalar ratio collapses to `1`.
    rw [ite_eq_right hr1, oneSidedRoundingAlphaStar, OneSidedRounding.alphaStar]
    have hgap_ne : ‖g‖[G,*] - 1 ≠ 0 := sub_ne_zero.mpr hr1
    field_simp [hgap_ne]
    ring

/-- At nonzero dual radius and for a step in `[0, 1)`, the determinant ratio is `(1 - α)^(n - 1) (1
+ α (r - 1) / 2)^2`. -/
lemma oneSidedRoundingUpdatedMatrix_detRatio
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (g : EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (hr0 : ‖g‖[G,*] ≠ 0)
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    Matrix.det (oneSidedRoundingUpdatedMatrix G g α) / Matrix.det G.1 =
      (1 - α) ^ (n - 1) * (1 + α * ((‖g‖[G,*] - 1) / 2)) ^ (2 : ℕ) := by
  by_cases hn0 : n = 0
  · -- In dimension `0`, the ambient space is trivial, so `‖g‖[G,*] = 0`, contradicting `hr0`.
    subst hn0
    have hg0 : g = 0 := Subsingleton.elim _ _
    subst hg0
    have hzero : ‖(0 : EuclideanSpace ℝ (Fin 0))‖[G,*] = 0 := by
      rw [positiveDefMatrixNorm_dualNorm_eq_sqrt_inner_inv]
      simp
    exact (hr0 (by simpa using hzero)).elim
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn0)
  let r : ℝ := ‖g‖[G,*]
  let c : ℝ :=
    (α / r) + (((r - 1) / 2) ^ (2 : ℕ)) * (α / r) ^ (2 : ℕ)
  let t : ℝ := c / (1 - α)
  have hdetG_unit : IsUnit (Matrix.det G.1) := (Matrix.isUnit_iff_isUnit_det G.1).mp G.2.isUnit
  have hdetG_ne : Matrix.det G.1 ≠ 0 := hdetG_unit.ne_zero
  have hone_sub_ne : 1 - α ≠ 0 := sub_ne_zero.mpr hα.2.ne'
  have hr_sq :
      r ^ (2 : ℕ) = inner ℝ g ((Matrix.toEuclideanLin G.1⁻¹) g) :=
    positiveDefMatrixNorm_dualNorm_sq_eq_inner_inv G g
  have hmatrix :
      oneSidedRoundingUpdatedMatrix G g α =
        (1 - α) • (G.1 + t • Matrix.vecMulVec g g) := by
    -- Pull out the scalar factor `(1 - α)` so the remaining determinant is a rank-one update.
    rw [oneSidedRoundingUpdatedMatrix_def]
    ext i j
    dsimp [t, c, r]
    field_simp [hone_sub_ne, hr0]
  have hpow :
      (1 - α) ^ n = (1 - α) ^ (n - 1) * (1 - α) := by
    cases n with
    | zero =>
        cases hn0 rfl
    | succ k =>
        rw [pow_succ, Nat.succ_sub_one]
  have hpow_card :
      (1 - α) ^ Fintype.card (Fin n) = (1 - α) ^ (n - 1) * (1 - α) := by
    simpa using hpow
  have hcore :
      Matrix.det (G.1 + t • Matrix.vecMulVec g g) =
        Matrix.det G.1 * (1 + t * r ^ (2 : ℕ)) := by
    -- Apply the matrix determinant lemma to the rank-one perturbation.
    calc
      Matrix.det (G.1 + t • Matrix.vecMulVec g g)
          = Matrix.det G.1 *
              (1 + Matrix.replicateRow (Fin 1) g.ofLp * G.1⁻¹ *
                Matrix.replicateCol (Fin 1) ((t • g).ofLp)).det := by
              have hrank :
                  t • Matrix.vecMulVec g g =
                    Matrix.replicateCol (Fin 1) ((t • g).ofLp) *
                      Matrix.replicateRow (Fin 1) g.ofLp := by
                ext i j
                simp [Matrix.mul_apply, Matrix.vecMulVec, mul_assoc]
              rw [hrank]
              exact Matrix.det_add_mul _ _ hdetG_unit
      _ = Matrix.det G.1 * (1 + t * inner ℝ g ((Matrix.toEuclideanLin G.1⁻¹) g)) := by
            rw [Matrix.det_one_add_rankOneCorrection G.1 g t]
      _ = Matrix.det G.1 * (1 + t * r ^ (2 : ℕ)) := by
            rw [hr_sq]
  -- Rewrite the determinant ratio, then clear the remaining scalar denominators.
  rw [hmatrix, Matrix.det_smul, hcore]
  rw [hpow_card]
  dsimp [t, c, r]
  field_simp [hdetG_ne, hone_sub_ne, hr0]
  ring

/-- At nonzero dual radius and for a step in `[0, 1)`, the rounding potential equals the logarithm
of the determinant ratio of the updated and base shapes. -/
theorem oneSidedRoundingPotential_eq_log_det_ratio
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (g : EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (hr0 : ‖g‖[G,*] ≠ 0)
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    oneSidedRoundingPotential G g α =
      Real.log (Matrix.det (oneSidedRoundingUpdatedMatrix G g α) / Matrix.det G.1) := by
  have hn_pos : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    have hg0 : g = 0 := Subsingleton.elim _ _
    subst hg0
    have hzero : ‖(0 : EuclideanSpace ℝ (Fin 0))‖[G,*] = 0 := by
      rw [positiveDefMatrixNorm_dualNorm_eq_sqrt_inner_inv]
      simp
    exact hr0 (by simpa using hzero)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_pred hn_pos
  have hr_nonneg : 0 ≤ ‖g‖[G,*] := by
    rw [positiveDefMatrixNorm_dualNorm_eq_sqrt_inner_inv]
    exact Real.sqrt_nonneg _
  have hone_sub_pos : 0 < 1 - α := by
    linarith [hα.2]
  have hcoeff_lower : -(1 : ℝ) / 2 ≤ (‖g‖[G,*] - 1) / 2 := by
    nlinarith
  have hprod_lower :
      -(α / 2) ≤ α * ((‖g‖[G,*] - 1) / 2) := by
    nlinarith [hα.1, hcoeff_lower]
  have harg_pos : 0 < 1 + α * ((‖g‖[G,*] - 1) / 2) := by
    linarith [hα.2, hprod_lower]
  -- Rewrite the determinant ratio into the product of the two logarithmic factors.
  rw [oneSidedRoundingUpdatedMatrix_detRatio G g hr0 hα, oneSidedRoundingPotential_def,
    Real.log_mul (pow_ne_zero _ hone_sub_pos.ne') (pow_ne_zero _ harg_pos.ne'),
    Real.log_pow, Real.log_pow, hcast]
  ring

/-- When the dual radius `r` is at least `n ≥ 2`, the explicit step maximizes the one-sided
potential on `[0, 1)`. -/
theorem oneSidedRoundingPotential_isMaxOn_alphaStar
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (g : EuclideanSpace ℝ (Fin n))
    (hn : 2 ≤ n)
    (hr : (n : ℝ) ≤ ‖g‖[G,*]) :
    IsMaxOn (oneSidedRoundingPotential G g) (Set.Ico (0 : ℝ) 1)
      (oneSidedRoundingAlphaStar G g) :=
  OneSidedRounding.isMaxOn_alphaStar n ‖g‖[G,*] hn hr

/-- When the dual radius `r` is at least `n ≥ 2`, the potential at the explicit step is the sum of
the two logarithms with arguments `(r + 1) / (n + 1)` and `(n - 1) (r + 1) / ((n + 1) (r - 1))` and
weights `2` and `n - 1`. -/
theorem oneSidedRoundingPotential_alphaStar_value
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (g : EuclideanSpace ℝ (Fin n))
    (hn : 2 ≤ n)
    (hr : (n : ℝ) ≤ ‖g‖[G,*]) :
    oneSidedRoundingPotential G g (oneSidedRoundingAlphaStar G g) =
      2 * Real.log
          ((‖g‖[G,*] + 1) / ((n : ℝ) + 1)) +
        ((n : ℝ) - 1) *
          Real.log
            ((((n : ℝ) - 1) * (‖g‖[G,*] + 1)) /
              (((n : ℝ) + 1) * (‖g‖[G,*] - 1))) :=
  OneSidedRounding.potential_alphaStar_value n ‖g‖[G,*] hn hr

/-- When the dual radius `r` is at least `n ≥ 2`, the optimal potential is at least `2 (log (1 + σ)
- σ / (1 + σ))` for `σ = oneSidedRoundingSigma G g`. -/
theorem oneSidedRoundingPotential_alphaStar_lower_bound_log
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (g : EuclideanSpace ℝ (Fin n))
    (hn : 2 ≤ n)
    (hr : (n : ℝ) ≤ ‖g‖[G,*]) :
    2 *
        (Real.log (1 + oneSidedRoundingSigma G g) -
          oneSidedRoundingSigma G g / (1 + oneSidedRoundingSigma G g)) ≤
      oneSidedRoundingPotential G g (oneSidedRoundingAlphaStar G g) :=
  OneSidedRounding.potential_alphaStar_lower_bound_log n ‖g‖[G,*] hn hr

/-- When the dual radius `r` is at least `n ≥ 2`, the optimal potential is at least `2 σ² / ((1 + σ)
(2 + σ))` for `σ = oneSidedRoundingSigma G g`. -/
theorem oneSidedRoundingPotential_alphaStar_lower_bound_rational
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (g : EuclideanSpace ℝ (Fin n))
    (hn : 2 ≤ n)
    (hr : (n : ℝ) ≤ ‖g‖[G,*]) :
    2 * (oneSidedRoundingSigma G g ^ (2 : ℕ)) /
        ((1 + oneSidedRoundingSigma G g) * (2 + oneSidedRoundingSigma G g)) ≤
      oneSidedRoundingPotential G g (oneSidedRoundingAlphaStar G g) :=
  OneSidedRounding.potential_alphaStar_lower_bound_rational n ‖g‖[G,*] hn hr

end
