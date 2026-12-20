/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Polynomial.RatLaurent
public import ReasLib.Optimization.Algorithms.ADMM.RefinedEndpoint.LagReindexing
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.RefinedEndpointWeights

import Mathlib.Tactic.LinearCombination

/-!
# Rational Laurent form of the undiscounted lag multiplier

Each signed lag contributes its rational weight times `1 - z ^ lag` to
the multiplier for its block. Adding the common origin weight gives a
Laurent list whose evaluation agrees with the analytic lag multiplier at
discount one. Collecting the constant terms into a single coefficient
preserves the evaluation at every complex point.
-/

@[expose] public section

namespace ADMM.UnitCircle.LowerCertificate

open scoped BigOperators
open ADMM.FiniteMemory ADMM.RefinedEndpoint.Data

/-- At discount one, the exact multiplier is the common normalization plus the finite Laurent
sum over rational lag entries in the selected block. -/
theorem paper_lagMultiplier_one (z : ℂ) (b : Fin 2) :
    lagMultiplier paperWeights 1 z b = (omega : ℂ) +
      ((lagWeights.filter (fun e ↦ decide (e.block = Concrete.blockOfIndex b))).map
        (fun e ↦ (e.coefficient : ℂ) * (1 - z ^ e.lag))).sum := by
  have h := LagWeight.sum_coefficientFrom_eq_sum_raw historyLength lagWeights (Concrete.blockOfIndex b)
    (fun j ↦ 1 - z ^ j) (fun e he ↦ of_decide_eq_true
      ((List.all_eq_true.mp lagWeights_in_range) e he))
  have homega : (paperWeights.omega : ℂ) = (omega : ℂ) := by
    simp only [paperWeights, Complex.ofReal_ratCast]
  unfold lagMultiplier
  simp only [homega, Complex.ofReal_one, one_pow, one_mul, paperWeights_backward,
    paperWeights_forward, Complex.ofReal_ratCast]
  rw [← h]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Concrete.rationalLagCoefficient, ← Int.natCast_add, ← Int.natCast_one,
    zpow_neg, zpow_natCast, inv_pow]

/-- Laurent terms for the support weights in one block. -/
def lagTerms (xs : List LagWeight) (b : Block) : Laurent :=
  xs.flatMap (fun e ↦ if e.block = b then [(0, e.coefficient), (e.lag, -e.coefficient)] else [])

/-- At any complex point, the Laurent terms evaluate to the sum of `coefficient * (1 - z ^ lag)`
over the entries in the selected block. -/
theorem evaluate_lagTerms (xs : List LagWeight) (b : Block) (z : ℂ) :
    evaluateLaurent (lagTerms xs b) z =
      ((xs.filter (fun e ↦ decide (e.block = b))).map
        (fun e ↦ (e.coefficient : ℂ) * (1 - z ^ e.lag))).sum := by
  induction xs with
  | nil => simp [lagTerms]
  | cons e xs ih =>
    by_cases hb : e.block = b
    · have h := congrArg (fun t : ℂ ↦ (e.coefficient : ℂ) * (1 - z ^ e.lag) + t) ih
      simpa [lagTerms, hb, evaluateLaurent_append, sub_eq_add_neg, mul_add, add_assoc] using h
    · simpa [lagTerms, hb] using ih

/-- Computational raw-input Laurent multiplier, including the common origin coefficient. -/
def lagLaurent (b : Fin 2) : Laurent :=
  (0, omega) :: lagTerms lagWeights (Concrete.blockOfIndex b)

/-- At every complex point, evaluating the exact rational Laurent list gives the
concrete analytic multiplier at discount one. -/
theorem evaluate_lagLaurent (z : ℂ) (b : Fin 2) :
    evaluateLaurent (lagLaurent b) z = lagMultiplier paperWeights 1 z b := by
  rw [lagLaurent, evaluateLaurent_cons, zpow_zero, mul_one, evaluate_lagTerms]
  exact (paper_lagMultiplier_one z b).symm

/-- Collecting all constant contributions of a finite rational lag list preserves its
evaluation as the constant plus the sum of coefficient-weighted lag differences. -/
lemma evaluate_collectedLagTerms (xs : List LagWeight) (c : ℚ) (z : ℂ) :
    evaluateLaurent ((0, c + (xs.map LagWeight.coefficient).sum) ::
      xs.map (fun e ↦ (e.lag, -e.coefficient))) z =
      (c : ℂ) + (xs.map (fun e ↦ (e.coefficient : ℂ) * (1 - z ^ e.lag))).sum := by
  induction xs with
  | nil => simp
  | cons e xs ih =>
    simp only [List.map_cons, List.sum_cons, evaluateLaurent_cons, zpow_zero, mul_one,
      Rat.cast_add, Rat.cast_neg] at ih ⊢
    linear_combination ih

end ADMM.UnitCircle.LowerCertificate
