/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Duality.AttainedLagrangian
public import ReasLib.Optimization.Problems.IndexedConstraintProblem.EuclideanKKT
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Data.Fin.VecNotation
import ReasLib.Analysis.Calculus.Gradient.Euclidean
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Duality for a quadratic on a half-space

For the constraint `x₀ ≥ 0`, the origin is a local minimizer and has KKT
multiplier `1` for both curvatures `σ = 1` and `σ = -1`. With positive
curvature the dual objective is `-(λ - 1)² / 2`, whose unique feasible local
maximizer is `1`. With negative curvature the Lagrangian is unbounded below
for every multiplier, so every nonnegative multiplier locally maximizes
the constant extended-real dual objective.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 9.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Gradient Topology

namespace ReasLib.Optimization.HalfspaceQuadratic

/-- The two-coordinate quadratic objective with first-coordinate curvature `σ` is
`(σ / 2) * (x 0)^2 + (1 / 2) * (x 1)^2 + x 0`. -/
def objective (σ : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (σ / 2) * (x 0) ^ (2 : ℕ) + ((1 : ℝ) / 2) * (x 1) ^ (2 : ℕ) + x 0

/-- The single inequality `x 0 ≥ 0` is encoded by the constraint function `x ↦ x 0`. -/
def constraint (x : Fin 2 → ℝ) : ℝ :=
  x 0

/-- The quadratic minimization problem of curvature `σ` on the half-space `x 0 ≥ 0`
has one inequality constraint and no equality constraints. -/
def problem (σ : ℝ) :
    IndexedConstraintProblem (Fin 1) (Fin 2 → ℝ) (∅ : Set (Fin 1)) Set.univ :=
  IndexedConstraintProblem.ofConstraints (objective σ) (fun _ ↦ constraint)
    (by simp) (by simp)

/-- The feasible set is exactly the half-space where the first coordinate is nonnegative. -/
theorem mem_feasibleSet_iff (σ : ℝ) (x : Fin 2 → ℝ) :
    x ∈ (problem σ).toMinimizationProblem.feasibleSet ↔ 0 ≤ x 0 := by
  rw [IndexedConstraintProblem.mem_feasibleSet_iff]
  simp [problem, IndexedConstraintProblem.ofConstraints, constraint]

/-- At a singleton multiplier with coordinate `lam`, the Lagrangian is the objective
minus `lam * x 0`. -/
theorem lagrangian_eq (σ lam : ℝ) (x : Fin 2 → ℝ) :
    (problem σ).lagrangian x ![lam] = objective σ x - lam * x 0 := by
  rw [IndexedConstraintProblem.lagrangian_apply, Fin.sum_univ_one]
  rfl

/-- The scalar dual value is the infimum over all primal points of the Lagrangian
at the singleton multiplier with coordinate `lam`. -/
def dualValue (σ lam : ℝ) : WithBot ℝ :=
  lagrangianInfimum (problem σ).lagrangian ![lam]

/-- For a problem with a single inequality and no equalities, a singleton multiplier
vector is admissible exactly when its coordinate is nonnegative. -/
private theorem singletonMultiplier_admissible_iff
    (P : IndexedConstraintProblem (Fin 1) (Fin 2 → ℝ) (∅ : Set (Fin 1)) Set.univ)
    (lam : ℝ) :
    (∀ i ∈ P.inequalityIndices, 0 ≤ ![lam] i) ↔ lam ∈ Set.Ici (0 : ℝ) := by
  constructor
  · intro h
    exact h 0 (Set.mem_univ 0)
  · intro hlam i _
    fin_cases i
    exact hlam

/-- At the origin, the KKT conditions reduce to a nonnegative scalar multiplier and
stationarity of the transported Lagrangian. -/
theorem isKKTPoint_origin_iff (σ lam : ℝ) :
    (problem σ).IsEuclideanKKTPoint (WithLp.toLp 2 (0 : Fin 2 → ℝ)) ![lam] ↔
      lam ∈ Set.Ici (0 : ℝ) ∧ gradient ((problem σ).euclideanLagrangian ![lam]) 0 = 0 := by
  rw [IndexedConstraintProblem.isEuclideanKKTPoint_iff]
  constructor
  · rintro ⟨_, hlam, hstationary, _⟩
    exact ⟨(singletonMultiplier_admissible_iff (problem σ) lam).mp hlam, hstationary⟩
  · rintro ⟨hlam, hstationary⟩
    refine ⟨(mem_feasibleSet_iff σ 0).mpr le_rfl,
      (singletonMultiplier_admissible_iff (problem σ) lam).mpr hlam, hstationary, ?_⟩
    intro i _
    change ![lam] i * 0 = 0
    exact mul_zero _

/-- The square of a Euclidean coordinate has zero gradient at the origin. -/
private theorem hasGradientAt_coordinate_sq_origin (i : Fin 2) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i ^ (2 : ℕ)) 0 0 := by
  have hcoord :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single i (1 : ℝ))) (0 : EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.hasGradientAt_coordinate i 0).hasFDerivAt
  have hpow :
      HasDerivAt (fun z : ℝ ↦ z ^ (2 : ℕ)) (0 : ℝ) ((fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) 0) := by
    simpa using (hasDerivAt_pow 2 ((fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) 0))
  -- Apply the scalar power rule and compose with the coordinate projection.
  have hcomp := hpow.comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin 2)) hcoord
  change HasGradientAt ((fun z : ℝ ↦ z ^ (2 : ℕ)) ∘ fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) 0 0
  have hgrad_zero :
      HasGradientAt ((fun z : ℝ ↦ z ^ (2 : ℕ)) ∘ fun y : EuclideanSpace ℝ (Fin 2) ↦ y i)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))) 0 := by
    simpa using hcomp.hasGradientAt
  simpa using hgrad_zero

/-- The transported Lagrangian has quadratic terms in the two Euclidean coordinates
and a first-coordinate linear term with coefficient `1 - lam`. -/
private theorem euclideanLagrangian_eq_polynomial (σ lam : ℝ) :
    (problem σ).euclideanLagrangian ![lam] =
      fun y : EuclideanSpace ℝ (Fin 2) ↦
        (σ / 2) * (y 0 ^ (2 : ℕ)) + ((1 : ℝ) / 2) * (y 1 ^ (2 : ℕ)) + (1 - lam) * y 0 := by
  funext y
  rw [IndexedConstraintProblem.euclideanLagrangian_apply, lagrangian_eq]
  change objective σ y.ofLp - lam * y 0 = _
  unfold objective
  ring

/-- The Fréchet derivative of the Euclidean Lagrangian polynomial at the origin sends
a direction `z` to `(1 - lam) * z 0`. -/
private theorem fderiv_polynomial_origin (σ lam : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (σ / 2) * (y 0 ^ (2 : ℕ)) + ((1 : ℝ) / 2) * (y 1 ^ (2 : ℕ)) + (1 - lam) * y 0)
        0 z =
      (1 - lam) * z 0 := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
    (fun y : EuclideanSpace ℝ (Fin 2) ↦ (σ / 2) * (y 0 ^ (2 : ℕ))) +
      ((fun y : EuclideanSpace ℝ (Fin 2) ↦ ((1 : ℝ) / 2) * (y 1 ^ (2 : ℕ))) +
        fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 - lam) * y 0)
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (1 - lam) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 (1 : ℝ))
  have hg :
      g =
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (σ / 2) * (y 0 ^ (2 : ℕ)) + ((1 : ℝ) / 2) * (y 1 ^ (2 : ℕ)) + (1 - lam) * y 0) := by
    ext y
    simp [g, add_assoc]
  have hsquare0 :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ (2 : ℕ)) (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) 0 := by
    simpa using (hasGradientAt_coordinate_sq_origin 0).hasFDerivAt
  have hsquare1 :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 ^ (2 : ℕ)) (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) 0 := by
    simpa using (hasGradientAt_coordinate_sq_origin 1).hasFDerivAt
  have hcoord0 :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 (1 : ℝ))) (0 : EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.hasGradientAt_coordinate 0 0).hasFDerivAt
  have hlinear :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 - lam) * y 0) L (0 : EuclideanSpace ℝ (Fin 2)) := by
    simpa [L] using hcoord0.const_mul (1 - lam)
  have hsum :
      HasFDerivAt g
        (((σ / 2) • (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))) + (((1 : ℝ) / 2) • (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) + L))
        (0 : EuclideanSpace ℝ (Fin 2)) := by
    -- The two quadratic summands contribute zero derivative at the origin; only the linear term
    -- remains.
    exact (hsquare0.const_mul (σ / 2)).add ((hsquare1.const_mul ((1 : ℝ) / 2)).add hlinear)
  rw [← hg]
  calc
    fderiv ℝ g 0 z
      = ((((σ / 2) • (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))) +
            (((1 : ℝ) / 2) • (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) + L)) z) := by
          rw [hsum.fderiv]
    _ = (1 - lam) * z 0 := by
      simp [L, EuclideanSpace.toDual_single_eq_smul_proj]

/-- The transported Lagrangian has gradient `(1 - lam, 0)` at the origin for every
curvature `σ`. -/
theorem gradient_lagrangian_origin (σ lam : ℝ) :
    gradient ((problem σ).euclideanLagrangian ![lam]) 0 =
      EuclideanSpace.single 0 (1 - lam) := by
  -- Compute the derivative of the polynomial before converting back through the Riesz map.
  have hfderiv :
      fderiv ℝ
          (fun y : EuclideanSpace ℝ (Fin 2) ↦
            (σ / 2) * (y 0 ^ (2 : ℕ)) + ((1 : ℝ) / 2) * (y 1 ^ (2 : ℕ)) + (1 - lam) * y 0)
          0 =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 (1 - lam)) := by
    ext z
    rw [EuclideanSpace.toDual_single_eq_smul_proj]
    simpa using fderiv_polynomial_origin σ lam z
  -- The computed derivative is exactly the Riesz image of the coordinate vector `(1 - λ, 0)`.
  rw [euclideanLagrangian_eq_polynomial, gradient, hfderiv]
  exact
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm_apply_apply
      (EuclideanSpace.single 0 (1 - lam))

/-- At curvature `1`, completing the square isolates the multiplier-dependent
constant term of the Lagrangian. -/
private theorem lagrangian_pos_one_eq_completed_square (lam : ℝ) (x : Fin 2 → ℝ) :
    (problem 1).lagrangian x ![lam] =
      ((x 0 - (lam - 1)) ^ (2 : ℕ)) / 2 + (x 1 ^ (2 : ℕ)) / 2 -
        ((lam - 1) ^ (2 : ℕ)) / 2 := by
  rw [lagrangian_eq]
  simp [objective]
  ring

/-- At curvature `1`, the Lagrangian for `lam` is minimized over all primal points
at `![lam - 1, 0]`. -/
theorem isMinOn_lagrangian_pos_one (lam : ℝ) :
    IsMinOn (fun x : Fin 2 → ℝ ↦ (problem 1).lagrangian x ![lam]) Set.univ ![lam - 1, 0] := by
  -- The completed squares are both nonnegative, so the explicit center minimizes the
  -- Lagrangian on all of `ℝ²`.
  rw [isMinOn_univ_iff]
  intro x
  rw [lagrangian_pos_one_eq_completed_square]
  rw [lagrangian_pos_one_eq_completed_square]
  have hnonneg :
      0 ≤ ((x 0 - (lam - 1)) ^ (2 : ℕ)) / 2 + (x 1 ^ (2 : ℕ)) / 2 := by
    positivity
  simpa only [Fin.isValue, Matrix.cons_val_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    add_zero, zero_sub, neg_le_sub_iff_le_add, le_add_iff_nonneg_left] using hnonneg

/-- At curvature `1`, the dual value at every real multiplier `lam` is
`-(lam - 1)^2 / 2` in `WithBot ℝ`. -/
theorem dualValue_pos_one (lam : ℝ) :
    dualValue 1 lam = (((-((lam - 1) ^ (2 : ℕ))) / 2 : ℝ) : WithBot ℝ) := by
  unfold dualValue
  rw [lagrangianInfimum_eq_of_isMinOn _ (isMinOn_lagrangian_pos_one lam)]
  congr 1
  rw [lagrangian_eq]
  simp [objective]
  ring

/-- At curvature `1`, any positive-radius neighborhood of a nonnegative multiplier
different from `1` contains a nonnegative multiplier with strictly greater dual value. -/
private theorem exists_nearby_better_dualValue
    {lam : ℝ} (hlam : lam ∈ Set.Ici (0 : ℝ)) (hlam_ne : lam ≠ 1) :
    ∀ ε > 0, ∃ μ ∈ Set.Ici (0 : ℝ), |μ - lam| < ε ∧
      dualValue 1 lam < dualValue 1 μ := by
  intro ε hε
  rcases lt_or_gt_of_ne hlam_ne with hlam_lt | hlam_gt
  · let δ : ℝ := min (ε / 2) ((1 - lam) / 2)
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      positivity
    have hδ_eps : δ < ε := by
      have hhalf_lt : ε / 2 < ε := by nlinarith
      exact lt_of_le_of_lt (min_le_left _ _) hhalf_lt
    have hδ_gap : δ < 1 - lam := by
      have hhalf_lt : (1 - lam) / 2 < 1 - lam := by nlinarith
      exact lt_of_le_of_lt (min_le_right _ _) hhalf_lt
    refine ⟨lam + δ, ?_, ?_, ?_⟩
    · -- Moving right from a feasible `λ` keeps the multiplier feasible.
      exact add_nonneg hlam hδ_pos.le
    · -- The perturbation size is exactly `δ`.
      rw [show lam + δ - lam = δ by ring, abs_of_pos hδ_pos]
      exact hδ_eps
    · have hsq :
          (lam + δ - 1) ^ (2 : ℕ) < (lam - 1) ^ (2 : ℕ) := by
        have hprod := mul_pos hδ_pos (show 0 < 2 * (1 - lam) - δ by linarith)
        nlinarith
      rw [dualValue_pos_one, dualValue_pos_one, WithBot.coe_lt_coe]
      linarith
  · let δ : ℝ := min (ε / 2) ((lam - 1) / 2)
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      positivity
    have hδ_eps : δ < ε := by
      have hhalf_lt : ε / 2 < ε := by nlinarith
      exact lt_of_le_of_lt (min_le_left _ _) hhalf_lt
    have hδ_gap : δ < lam - 1 := by
      have hhalf_lt : (lam - 1) / 2 < lam - 1 := by nlinarith
      exact lt_of_le_of_lt (min_le_right _ _) hhalf_lt
    refine ⟨lam - δ, ?_, ?_, ?_⟩
    · -- Moving left but staying within half the gap to `1` preserves nonnegativity.
      have hμ_pos : 0 < lam - δ := by
        nlinarith
      exact hμ_pos.le
    · -- The perturbation size is again exactly `δ`.
      have habs : |(lam - δ) - lam| = δ := by
        rw [show (lam - δ) - lam = -δ by ring]
        rw [abs_neg]
        simp [abs_of_pos hδ_pos]
      have hdist : |(lam - δ) - lam| < ε := by
        rw [habs]
        exact hδ_eps
      simpa using hdist
    · have hsq :
          (lam - δ - 1) ^ (2 : ℕ) < (lam - 1) ^ (2 : ℕ) := by
        have hprod := mul_pos hδ_pos (show 0 < 2 * (lam - 1) - δ by linarith)
        nlinarith
      rw [dualValue_pos_one, dualValue_pos_one, WithBot.coe_lt_coe]
      linarith

/-- At curvature `-1`, the Lagrangian takes values below every real threshold
along the horizontal ray `x = ![t, 0]`. -/
private theorem exists_lagrangian_neg_one_lt (lam a : ℝ) :
    ∃ t : ℝ, (problem (-1)).lagrangian ![t, 0] ![lam] < a := by
  let t : ℝ := 2 * (|1 - lam| + |a| + 1)
  refine ⟨t, ?_⟩
  have ht_ge_one : 1 ≤ t := by
    dsimp [t]
    linarith [abs_nonneg (1 - lam), abs_nonneg a]
  have hlinear : (1 - lam) * t ≤ |1 - lam| * t :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have htail : -t * (|a| + 1) ≤ -(|a| + 1) := by
    have hmul := mul_le_mul_of_nonneg_right ht_ge_one (show 0 ≤ |a| + 1 by positivity)
    linarith
  have ha_lt : -(|a| + 1) < a := by
    have hbound : -|a| ≤ a := neg_abs_le a
    nlinarith
  -- Along the horizontal ray, the negative quadratic term dominates the linear term.
  calc
    (problem (-1)).lagrangian ![t, 0] ![lam]
        = -(t ^ (2 : ℕ)) / 2 + (1 - lam) * t := by
          rw [lagrangian_eq]
          simp [objective, t]
          ring
    _ ≤ -(t ^ (2 : ℕ)) / 2 + |1 - lam| * t := add_le_add_right hlinear _
    _ = -t * (|a| + 1) := by
          dsimp [t]
          ring
    _ ≤ -(|a| + 1) := htail
    _ < a := ha_lt

/-- At curvature `1`, the origin is a local minimizer on the feasible half-space. -/
theorem isLocalMinOn_origin_pos_one :
    IsLocalMinOn (objective 1) (problem 1).toMinimizationProblem.feasibleSet 0 := by
  refine
    (show IsMinOn (objective 1) (problem 1).toMinimizationProblem.feasibleSet 0 from ?_).isLocalMinOn
  rw [isMinOn_iff]
  intro x hx
  have hx0 : 0 ≤ x 0 := (mem_feasibleSet_iff 1 x).mp hx
  have hnonneg :
      0 ≤ (1 / 2 : ℝ) * (x 0 ^ (2 : ℕ)) + (1 / 2 : ℝ) * (x 1 ^ (2 : ℕ)) + x 0 := by
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), hx0]
  -- On the feasible half-space every term in the explicit objective is nonnegative.
  simpa [objective] using hnonneg

/-- At curvature `1`, the origin satisfies the KKT conditions with multiplier `1`. -/
theorem isKKTPoint_origin_pos_one :
    (problem 1).IsEuclideanKKTPoint (WithLp.toLp 2 (0 : Fin 2 → ℝ)) ![1] := by
  -- The explicit origin gradient shows the transported Lagrangian is stationary for `λ = 1`.
  rw [isKKTPoint_origin_iff]
  refine ⟨by simp, ?_⟩
  have hzero : EuclideanSpace.single 0 (0 : ℝ) = (0 : EuclideanSpace ℝ (Fin 2)) := by
    ext i
    fin_cases i <;> simp
  simpa [hzero] using gradient_lagrangian_origin 1 1

/-- At curvature `1`, multiplier `1` locally maximizes the dual value on the
nonnegative half-line. -/
theorem isLocalMaxOn_dual_pos_one :
    IsLocalMaxOn (dualValue 1) (Set.Ici (0 : ℝ)) 1 := by
  refine (show IsMaxOn (dualValue 1) (Set.Ici (0 : ℝ)) 1 from ?_).isLocalMaxOn
  rw [isMaxOn_iff]
  intro μ _
  rw [dualValue_pos_one, dualValue_pos_one]
  have hreal :
      (((-((μ - 1) ^ (2 : ℕ))) / 2 : ℝ)) ≤ (((-((1 - 1) ^ (2 : ℕ))) / 2 : ℝ)) := by
    nlinarith [sq_nonneg (μ - 1)]
  exact_mod_cast hreal

/-- At curvature `1`, every feasible local dual maximizer equals the primal KKT
multiplier `1`. -/
theorem eq_one_of_isLocalMaxOn_dual_pos_one
    {lam : ℝ} (hlam : lam ∈ Set.Ici (0 : ℝ))
    (hdual : IsLocalMaxOn (dualValue 1) (Set.Ici (0 : ℝ)) lam) :
    lam = 1 := by
  by_contra hlam_ne
  change
    {μ : ℝ | dualValue 1 μ ≤ dualValue 1 lam} ∈ nhdsWithin lam (Set.Ici 0) at hdual
  rcases Metric.mem_nhdsWithin_iff.mp hdual with ⟨ε, hε, hεball⟩
  rcases exists_nearby_better_dualValue hlam hlam_ne ε hε with
    ⟨μ, hμ_feas, hμ_close, hμ_better⟩
  have hμ_mem : μ ∈ Metric.ball lam ε ∩ Set.Ici (0 : ℝ) := by
    refine ⟨?_, hμ_feas⟩
    simpa [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hμ_close
  have hμ_local : dualValue 1 μ ≤ dualValue 1 lam := hεball hμ_mem
  exact not_lt_of_ge hμ_local hμ_better

/-- Within the feasible half-space at curvature `-1`, points sufficiently near
the origin satisfy `x 0 < 1`. -/
private theorem coord_lt_one_nhdsWithin_origin :
    {x : Fin 2 → ℝ | x 0 < 1} ∈
      nhdsWithin (0 : Fin 2 → ℝ) (problem (-1)).toMinimizationProblem.feasibleSet := by
  have hopen :
      {x : Fin 2 → ℝ | x 0 < 1} ∈ nhds (0 : Fin 2 → ℝ) := by
    -- The first coordinate is continuous, so the strict inequality defines an open neighborhood
    -- of the origin.
    have hset_open : IsOpen {x : Fin 2 → ℝ | x 0 < 1} :=
      isOpen_lt (continuous_apply 0) continuous_const
    exact hset_open.mem_nhds (by simp)
  exact mem_nhdsWithin_of_mem_nhds hopen

/-- At curvature `-1`, the objective is nonnegative at feasible points with `x 0 < 1`. -/
private theorem objective_neg_one_nonneg_near_origin
    {x : Fin 2 → ℝ} (hx : x ∈ (problem (-1)).toMinimizationProblem.feasibleSet) (hx_lt : x 0 < 1) :
    0 ≤ objective (-1) x := by
  have hx0 : 0 ≤ x 0 := (mem_feasibleSet_iff (-1) x).mp hx
  have hx0_sq_le : x 0 ^ (2 : ℕ) ≤ x 0 := by
    have hmul := mul_le_mul_of_nonneg_left hx_lt.le hx0
    simpa [pow_two] using hmul
  have hnonneg :
      0 ≤ x 0 - (x 0 ^ (2 : ℕ)) / 2 + (x 1 ^ (2 : ℕ)) / 2 := by
    -- The first-coordinate inequality `0 ≤ x₀ - x₀² / 2` combines with the nonnegative
    -- second quadratic term.
    nlinarith [hx0_sq_le, sq_nonneg (x 1)]
  have hobjective :
      objective (-1) x =
        x 0 - (x 0 ^ (2 : ℕ)) / 2 + (x 1 ^ (2 : ℕ)) / 2 := by
    simp [objective]
    ring
  rw [hobjective]
  exact hnonneg

/-- At curvature `-1`, the origin is a local minimizer on the feasible half-space. -/
theorem isLocalMinOn_origin_neg_one :
    IsLocalMinOn (objective (-1)) (problem (-1)).toMinimizationProblem.feasibleSet 0 := by
  change
    ∀ᶠ x in nhdsWithin (0 : Fin 2 → ℝ) (problem (-1)).toMinimizationProblem.feasibleSet,
      objective (-1) 0 ≤ objective (-1) x
  -- Work directly in `nhdsWithin`: the feasible filter already keeps points in the half-space,
  -- and the new neighborhood lemma adds `x 0 < 1`.
  filter_upwards [self_mem_nhdsWithin, coord_lt_one_nhdsWithin_origin] with x hx hx_lt
  have hnonneg :=
    objective_neg_one_nonneg_near_origin hx hx_lt
  simpa [objective] using hnonneg

/-- At curvature `-1`, the origin satisfies the KKT conditions with multiplier `1`. -/
theorem isKKTPoint_origin_neg_one :
    (problem (-1)).IsEuclideanKKTPoint (WithLp.toLp 2 (0 : Fin 2 → ℝ)) ![1] := by
  -- The same origin-gradient computation works for `σ = -1` because the quadratic terms vanish
  -- at the origin.
  rw [isKKTPoint_origin_iff]
  refine ⟨by simp, ?_⟩
  have hzero : EuclideanSpace.single 0 (0 : ℝ) = (0 : EuclideanSpace ℝ (Fin 2)) := by
    ext i
    fin_cases i <;> simp
  simpa [hzero] using gradient_lagrangian_origin (-1) 1

/-- At curvature `-1`, the dual value is bottom for every real multiplier. -/
theorem dualValue_neg_one (lam : ℝ) : dualValue (-1) lam = ⊥ := by
  apply lagrangianInfimum_eq_bot_of_unboundedBelow
  intro a
  obtain ⟨t, ht⟩ := exists_lagrangian_neg_one_lt lam a
  exact ⟨![t, 0], ht⟩

/-- At curvature `-1`, every nonnegative multiplier locally maximizes the constant
bottom dual value. -/
theorem isLocalMaxOn_dual_neg_one
    {lam : ℝ} (_hlam : lam ∈ Set.Ici (0 : ℝ)) :
    IsLocalMaxOn (dualValue (-1)) (Set.Ici (0 : ℝ)) lam := by
  refine (show IsMaxOn (dualValue (-1)) (Set.Ici (0 : ℝ)) lam from ?_).isLocalMaxOn
  rw [isMaxOn_iff]
  intro μ _
  simp [dualValue_neg_one]

/-- At curvature `-1`, a nonnegative local dual maximizer exists that differs
from the primal KKT multiplier `1`. -/
theorem exists_ne_one_isLocalMaxOn_dual_neg_one :
    ∃ lam ∈ Set.Ici (0 : ℝ),
      lam ≠ 1 ∧ IsLocalMaxOn (dualValue (-1)) (Set.Ici (0 : ℝ)) lam := by
  refine ⟨0, by simp, by simp, ?_⟩
  exact isLocalMaxOn_dual_neg_one (by simp)

/-- At both unit curvatures the origin is a local primal minimizer with KKT multiplier
`1`. At curvature `1` this is the unique feasible local dual maximizer. At curvature
`-1` a different feasible local dual maximizer exists. -/
theorem duality_behavior :
    (IsLocalMinOn (objective 1) (problem 1).toMinimizationProblem.feasibleSet 0 ∧
      (problem 1).IsEuclideanKKTPoint (WithLp.toLp 2 (0 : Fin 2 → ℝ)) ![1] ∧
      IsLocalMaxOn (dualValue 1) (Set.Ici (0 : ℝ)) 1 ∧
      ∀ {lam : ℝ},
        lam ∈ Set.Ici (0 : ℝ) →
          IsLocalMaxOn (dualValue 1) (Set.Ici (0 : ℝ)) lam → lam = 1) ∧
    (IsLocalMinOn (objective (-1)) (problem (-1)).toMinimizationProblem.feasibleSet 0 ∧
      (problem (-1)).IsEuclideanKKTPoint (WithLp.toLp 2 (0 : Fin 2 → ℝ)) ![1] ∧
      ∃ lam ∈ Set.Ici (0 : ℝ),
        lam ≠ 1 ∧ IsLocalMaxOn (dualValue (-1)) (Set.Ici (0 : ℝ)) lam) := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact isLocalMinOn_origin_pos_one
    · exact isKKTPoint_origin_pos_one
    · exact isLocalMaxOn_dual_pos_one
    · intro lam hlam hdual
      exact eq_one_of_isLocalMaxOn_dual_pos_one hlam hdual
  · refine ⟨?_, ?_, ?_⟩
    · exact isLocalMinOn_origin_neg_one
    · exact isKKTPoint_origin_neg_one
    · exact exists_ne_one_isLocalMaxOn_dual_neg_one

end ReasLib.Optimization.HalfspaceQuadratic
