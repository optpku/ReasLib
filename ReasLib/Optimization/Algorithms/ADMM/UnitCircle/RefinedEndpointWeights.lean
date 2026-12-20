/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.RefinedEndpoint.RationalData
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.Symbol
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order

/-!
# Lag weights for the refined ADMM endpoint

Rows zero and one of the unit-circle symbol correspond to the finite-memory
blocks `F` and `J`. Rational data with repeated signed lags are summed
and cast to real backward and forward weights. The moment calculation
tracks the sign convention and proves that the two rows have equal first
moments.
-/

@[expose] public section

open scoped BigOperators

namespace ADMM.UnitCircle

namespace Concrete

/-- Identify the two rows of the unit-circle symbol with the finite-memory blocks
used to index the exact rational lag data. -/
def blockOfIndex (b : Fin 2) : ADMM.FiniteMemory.Block :=
  if b = 0 then .F else .J

/-- Row zero of the unit-circle symbol is the finite-memory block `F`. -/
@[simp] theorem blockOfIndex_zero : blockOfIndex 0 = .F := rfl

/-- Row one of the unit-circle symbol is the finite-memory block `J`. -/
@[simp] theorem blockOfIndex_one : blockOfIndex 1 = .J := rfl

/-- Sum all exact entries with a prescribed signed lag. Summing rather than
choosing an entry makes the interpretation faithful even before uniqueness of
the JSON keys has been separately established. -/
def rationalLagCoefficient (b : Fin 2) (j : ℤ) : ℚ :=
  coefficientFrom ADMM.RefinedEndpoint.Data.lagWeights (blockOfIndex b) j

/-- Every lookup is nonnegative because the exact input coefficients are. -/
theorem rationalLagCoefficient_nonneg (b : Fin 2) (j : ℤ) :
    0 ≤ rationalLagCoefficient b j := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨e, he, hxe⟩ := List.mem_map.mp hx
  rw [← hxe]
  exact ADMM.RefinedEndpoint.Data.coefficient_nonnegative e
    (List.mem_filter.mp he).1

/-- The rational signed first moment in block `b` weights each backward-minus-forward
coefficient difference by its positive lag magnitude. -/
def rationalFirstMoment (b : Fin 2) : ℚ :=
  ADMM.RefinedEndpoint.Data.LagWeight.firstMoment ADMM.RefinedEndpoint.Data.historyLength
    ADMM.RefinedEndpoint.Data.lagWeights (blockOfIndex b)

/-- In each symbol row, the collected rational first moment is the negative of the
raw signed moment of the lag table in the corresponding block. -/
theorem rationalFirstMoment_eq_neg_signedMoment (b : Fin 2) :
    rationalFirstMoment b = -ADMM.RefinedEndpoint.Data.signedMoment (blockOfIndex b) := by
  apply ADMM.RefinedEndpoint.Data.LagWeight.firstMoment_eq_neg_signedMoment
  intro e he
  exact of_decide_eq_true
    ((List.all_eq_true.mp ADMM.RefinedEndpoint.Data.lagWeights_in_range) e he)

end Concrete

/-- The real lag weights of the refined endpoint unit-circle supply symbol,
obtained by exact casts of the rational lag coefficients, normalization,
and residual coefficient. -/
noncomputable def paperWeights : LagWeights ADMM.RefinedEndpoint.Data.historyLength where
  backward b i := Concrete.rationalLagCoefficient b (-(i.val + 1 : ℤ))
  forward b i := Concrete.rationalLagCoefficient b (i.val + 1 : ℤ)
  omega := ADMM.RefinedEndpoint.Data.omega
  epsilon := ADMM.RefinedEndpoint.Data.epsilon
  backward_nonneg b i := Rat.cast_nonneg.mpr
    (Concrete.rationalLagCoefficient_nonneg b (-(i.val + 1 : ℤ)))
  forward_nonneg b i := Rat.cast_nonneg.mpr
    (Concrete.rationalLagCoefficient_nonneg b (i.val + 1 : ℤ))
  omega_pos := Rat.cast_pos.mpr ADMM.RefinedEndpoint.Data.omega_pos
  epsilon_pos := Rat.cast_pos.mpr ADMM.RefinedEndpoint.Data.epsilon_pos

/-- Exact agreement of the real backward weights with the rational lookups. -/
@[simp] theorem paperWeights_backward (b : Fin 2)
    (i : Fin ADMM.RefinedEndpoint.Data.historyLength) :
    paperWeights.backward b i =
      (Concrete.rationalLagCoefficient b (-(i.val + 1 : ℤ)) : ℝ) := rfl

/-- Exact agreement of the real forward weights with the rational lookups. -/
@[simp] theorem paperWeights_forward (b : Fin 2)
    (i : Fin ADMM.RefinedEndpoint.Data.historyLength) :
    paperWeights.forward b i =
      (Concrete.rationalLagCoefficient b (i.val + 1 : ℤ) : ℝ) := rfl

/-- The real signed first moment of the refined endpoint lag weights in block `b`
is the exact cast of its rational signed first moment. -/
theorem firstMoment_paperWeights (b : Fin 2) :
    firstMoment paperWeights b = (Concrete.rationalFirstMoment b : ℝ) := by
  simp [firstMoment, Concrete.rationalFirstMoment, Concrete.rationalLagCoefficient,
    ADMM.RefinedEndpoint.Data.LagWeight.firstMoment, Rat.cast_sum, Rat.cast_mul,
    Rat.cast_sub, Rat.cast_add]

/-- The real lag weights of the refined endpoint have equal first moments in rows zero and one. -/
theorem paperWeights_balancedMoments : BalancedMoments paperWeights := by
  unfold BalancedMoments
  rw [firstMoment_paperWeights, firstMoment_paperWeights,
    Concrete.rationalFirstMoment_eq_neg_signedMoment,
    Concrete.rationalFirstMoment_eq_neg_signedMoment]
  simp only [Concrete.blockOfIndex_zero, Concrete.blockOfIndex_one]
  rw [ADMM.RefinedEndpoint.Data.balanced_signed_moments]

end ADMM.UnitCircle
