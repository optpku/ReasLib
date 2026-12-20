/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.RandomWalk.Conductance

/-!
# Transition matrices from conductances

Dividing every conductance by the total of its row gives a stochastic
matrix when all row totals are finite and positive. For symmetric
conductances the resulting matrix describes a weighted random walk.

Multiplying a transition entry by its row total recovers the original
edge weight. For symmetric weights this is the identity underlying
detailed balance with the row totals as vertex weights.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 19.
-/

public section

open scoped ENNReal

noncomputable section

namespace ProbabilityTheory

universe u

variable {E : Type u}

/-- The transition matrix obtained by normalizing the conductances in the row of `x`. -/
@[expose] def conductanceTransitionMatrix (C : E → E → ℝ≥0∞) (x y : E) : ℝ≥0∞ :=
  C x y / conductance C x

-- Proof sketch: unfold `conductanceTransitionMatrix`; the entry `(x,y)` is defined by the quotient
-- `C x y / conductance C x`.
/-- The conductance transition matrix satisfies `p(x,y) = C(x,y) / C(x)`. -/
@[simp]
theorem conductanceTransitionMatrix_apply (C : E → E → ℝ≥0∞) (x y : E) :
    conductanceTransitionMatrix C x y = C x y / conductance C x := rfl

section ConductanceReversibility

variable {C : E → E → ℝ≥0∞}

-- Proof sketch: use `hC_finite` and `hC_pos` to factor `conductance C x` out of the row sum
-- `∑' y, C x y / conductance C x`; this gives `(∑' y, C x y) / conductance C x = 1`.
/-- Normalizing by finite positive row totals gives a stochastic matrix with row sums `1`. -/
theorem conductanceTransitionMatrix_isStochastic
    (hC_finite : ∀ x : E, conductance C x < ∞)
    (hC_pos : ∀ x : E, 0 < conductance C x) :
    IsStochasticMatrix (conductanceTransitionMatrix C) := by
  intro x
  -- Rewrite the row entries into a common normalization factor.
  calc
    ∑' y : E, conductanceTransitionMatrix C x y
        = ∑' y : E, C x y * (conductance C x)⁻¹ := by
            simp_rw [conductanceTransitionMatrix_apply, div_eq_mul_inv]
    _ = (∑' y : E, C x y) * (conductance C x)⁻¹ := ENNReal.tsum_mul_right
    _ = conductance C x * (conductance C x)⁻¹ := rfl
    _ = 1 := ENNReal.mul_inv_cancel (ne_of_gt (hC_pos x)) (ne_of_lt (hC_finite x))

/-- Symmetric conductances with finite positive row totals define a random walk with weights
`C` when each row is divided by its total conductance. -/
theorem conductanceTransitionMatrix_isRandomWalkWithWeights
    (hC_symm : ∀ x y : E, C x y = C y x)
    (hC_finite : ∀ x : E, conductance C x < ∞)
    (hC_pos : ∀ x : E, 0 < conductance C x) :
    IsRandomWalkWithWeights (conductanceTransitionMatrix C) C where
  -- Package the row-sum normalization proved above.
  isStochastic := conductanceTransitionMatrix_isStochastic hC_finite hC_pos
  -- The source hypothesis already gives symmetry of the conductances.
  symmetric := hC_symm
  -- The transition formula is exactly the defining equation of the matrix.
  transition_eq := conductanceTransitionMatrix_apply C

-- Proof sketch: substitute the definition of `conductanceTransitionMatrix`; the factor
-- `conductance C x` cancels against the denominator because `hC_pos x` makes the
-- denominator strictly positive.
/-- For finite positive row totals, multiplying `p(x,y)` by the vertex weight `C(x)`
recovers the original conductance `C(x,y)`. -/
theorem conductance_mul_transitionMatrix
    (hC_finite : ∀ x : E, conductance C x < ∞)
    (hC_pos : ∀ x : E, 0 < conductance C x) (x y : E) :
    conductance C x * conductanceTransitionMatrix C x y = C x y := by
  -- Expand the normalized entry and cancel the positive finite denominator.
  calc
    conductance C x * conductanceTransitionMatrix C x y
        = conductance C x * (C x y * (conductance C x)⁻¹) := by
            rw [conductanceTransitionMatrix_apply, div_eq_mul_inv]
    _ = C x y * (conductance C x * (conductance C x)⁻¹) := by
          ac_rfl
    _ = C x y * 1 := by
          rw [ENNReal.mul_inv_cancel (ne_of_gt (hC_pos x)) (ne_of_lt (hC_finite x))]
    _ = C x y := by rw [mul_one]

end ConductanceReversibility

end ProbabilityTheory
