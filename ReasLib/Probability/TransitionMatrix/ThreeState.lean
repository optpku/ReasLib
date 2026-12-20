/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.Matrix
public import ReasLib.Probability.TransitionMatrix
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A three-state Markov chain

We compute an invariant distribution and the real spectrum for a fixed transition
matrix on `Fin 3`. The column balance equations give invariant weights
`18 / 61`, `27 / 61`, and `16 / 61`. Factoring the characteristic polynomial
gives eigenvalues `1` and `(1 ± √41) / 24`. The larger modulus of the two
nontrivial eigenvalues is recorded as `ProbabilityTheory.ThreeStateExample.spectralRate`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 18.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace ProbabilityTheory.ThreeStateExample

/-- The transition matrix of the fixed three-state chain on `Fin 3`, with rows indexed by the
current state and columns by the destination state. -/
@[expose] def transitionMatrix : Fin 3 → Fin 3 → ℝ≥0∞ :=
  ![![(1 : ℝ≥0∞) / 2, (1 : ℝ≥0∞) / 3, (1 : ℝ≥0∞) / 6],
    ![(1 : ℝ≥0∞) / 3, (1 : ℝ≥0∞) / 3, (1 : ℝ≥0∞) / 3],
    ![0, (3 : ℝ≥0∞) / 4, (1 : ℝ≥0∞) / 4]]

/-- The entrywise real image of the three-state transition matrix for spectral computations. -/
abbrev transitionMatrixReal : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j ↦ (transitionMatrix i j).toReal

/-- The one-step kernel associated with the three-state transition matrix. -/
abbrev transitionKernel : Kernel (Fin 3) (Fin 3) :=
  discreteMatrixKernel transitionMatrix

/-- The `toReal` of a finite three-term `ℝ≥0∞` sum is the sum of the
three real masses. -/
private theorem toReal_add_three {a b c : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) (hc : c ≠ ∞) :
    (a + b + c).toReal = a.toReal + b.toReal + c.toReal := by
  -- Proof comment: peel off the outer sum first and then rewrite the inner two-term sum.
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ha, hb⟩) hc, ENNReal.toReal_add ha hb]

-- Proof sketch: evaluate the three row sums of `transitionMatrix`; they are
-- `1 / 2 + 1 / 3 + 1 / 6`, `1 / 3 + 1 / 3 + 1 / 3`, and `0 + 3 / 4 + 1 / 4`, each equal to `1`.
/-- Every row of the three-state transition matrix sums to one. -/
theorem transitionMatrix_isStochastic :
    IsStochasticMatrix transitionMatrix := by
  intro i
  -- Proof comment: expand the `Fin 3` row sum and check the three rows by direct arithmetic.
  rw [tsum_fintype, Fin.sum_univ_three]
  fin_cases i
  all_goals first
  | change ((1 : ℝ≥0∞) / 2 + (1 : ℝ≥0∞) / 3 + (1 : ℝ≥0∞) / 6 = 1)
  | change ((1 : ℝ≥0∞) / 3 + (1 : ℝ≥0∞) / 3 + (1 : ℝ≥0∞) / 3 = 1)
  | change (0 + (3 : ℝ≥0∞) / 4 + (1 : ℝ≥0∞) / 4 = 1)
  all_goals
    apply (ENNReal.toReal_eq_toReal_iff'
      (by simp (disch := norm_num) [ENNReal.div_ne_top]) ENNReal.one_ne_top).mp
    rw [toReal_add_three]
    · norm_num
    all_goals simp (disch := norm_num) [ENNReal.div_ne_top]

/-- The weights of the invariant distribution of the three-state chain. -/
@[expose] def invariantWeights : Fin 3 → ℝ≥0∞ :=
  ![(18 : ℝ≥0∞) / 61, (27 : ℝ≥0∞) / 61, (16 : ℝ≥0∞) / 61]

-- Proof sketch: evaluate the finite sum over the three states and simplify
-- `18 / 61 + 27 / 61 + 16 / 61 = 1`.
/-- The explicit invariant weights form a probability vector. -/
theorem invariantWeights_sum :
    Finset.univ.sum invariantWeights = 1 := by
  -- Proof comment: the finite sum over the three states is exactly `18 / 61 + 27 / 61 + 16 / 61`.
  rw [Fin.sum_univ_three]
  change ((18 : ℝ≥0∞) / 61 + (27 : ℝ≥0∞) / 61 + (16 : ℝ≥0∞) / 61 = 1)
  apply (ENNReal.toReal_eq_toReal_iff'
    (by simp (disch := norm_num) [ENNReal.div_ne_top]) (by simp)).mp
  rw [toReal_add_three
    (by exact ENNReal.div_ne_top (by simp) (by norm_num))
    (by exact ENNReal.div_ne_top (by simp) (by norm_num))
    (by exact ENNReal.div_ne_top (by simp) (by norm_num))]
  norm_num

/-- The invariant distribution of the three-state chain assigns masses `18 / 61`, `27 / 61`,
and `16 / 61` to the states `0`, `1`, and `2`, respectively. -/
@[expose] def invariantDistribution : ProbabilityMeasure (Fin 3) :=
  ⟨(PMF.ofFintype invariantWeights invariantWeights_sum).toMeasure,
    inferInstance⟩

/-- The explicit invariant distribution assigns singleton mass
`invariantWeights i` to the state `i`. -/
theorem invariantDistribution_apply_singleton (i : Fin 3) :
    (invariantDistribution : Measure (Fin 3)) {i} =
      invariantWeights i := by
  -- Proof comment: unfold the probability measure and read off the singleton mass from the
  -- defining PMF.
  change
    ((PMF.ofFintype invariantWeights
      invariantWeights_sum).toMeasure) {i} =
      invariantWeights i
  rw [PMF.toMeasure_apply_singleton _ i (measurableSet_singleton i), PMF.ofFintype_apply]

/-- The explicit weight vector is a stationary left eigenvector of the
three-state transition matrix. -/
theorem invariantWeights_column_balance (j : Fin 3) :
    ∑ i : Fin 3, invariantWeights i * transitionMatrix i j =
      invariantWeights j := by
  -- Proof comment: check the three column-balance equations by expanding the finite sum.
  rw [Fin.sum_univ_three]
  fin_cases j
  all_goals first
  | change
        (18 : ℝ≥0∞) / 61 * ((1 : ℝ≥0∞) / 2) +
            (27 : ℝ≥0∞) / 61 * ((1 : ℝ≥0∞) / 3) +
              (16 : ℝ≥0∞) / 61 * 0 =
          (18 : ℝ≥0∞) / 61
  | change
        (18 : ℝ≥0∞) / 61 * ((1 : ℝ≥0∞) / 3) +
            (27 : ℝ≥0∞) / 61 * ((1 : ℝ≥0∞) / 3) +
              (16 : ℝ≥0∞) / 61 * ((3 : ℝ≥0∞) / 4) =
          (27 : ℝ≥0∞) / 61
  | change
        (18 : ℝ≥0∞) / 61 * ((1 : ℝ≥0∞) / 6) +
            (27 : ℝ≥0∞) / 61 * ((1 : ℝ≥0∞) / 3) +
              (16 : ℝ≥0∞) / 61 * ((1 : ℝ≥0∞) / 4) =
          (16 : ℝ≥0∞) / 61
  all_goals
    apply (ENNReal.toReal_eq_toReal_iff'
      (by simp (disch := norm_num) [ENNReal.mul_eq_top, ENNReal.div_ne_top])
      (by simp (disch := norm_num) [ENNReal.div_ne_top])).mp
    rw [toReal_add_three]
    · norm_num [ENNReal.toReal_mul]
    all_goals simp (disch := norm_num) [ENNReal.mul_eq_top, ENNReal.div_ne_top]

-- Proof sketch: compute the image of `invariantDistribution` under the one-step
-- kernel `transitionKernel`; the stationarity equations reduce to the three linear
-- identities defining the weights `18 / 61`, `27 / 61`, and `16 / 61`.
/-- The explicit law with weights `18 / 61`, `27 / 61`, and `16 / 61` is invariant for the
one-step kernel of the chain. -/
theorem invariantDistribution_isInvariant :
    Kernel.Invariant transitionKernel
      (invariantDistribution : Measure (Fin 3)) := by
  -- The singleton masses after one step are given by the column-balance equations.
  apply (discreteMatrixKernel_invariant_iff transitionMatrix _).2
  intro j
  rw [tsum_fintype]
  simp_rw [invariantDistribution_apply_singleton]
  exact invariantWeights_column_balance j

/-- The spectral rate `(1 + √41) / 24` is the larger modulus of the two nontrivial eigenvalues
of the three-state transition matrix. -/
@[expose] def spectralRate : ℝ :=
  (1 + Real.sqrt 41) / 24

/-- The real matrix used for the spectral calculation is exactly the
explicit `3 × 3` matrix with the stated rational entries. -/
theorem transitionMatrixReal_eq_explicit :
    transitionMatrixReal =
      !![(1 : ℝ) / 2, (1 : ℝ) / 3, (1 : ℝ) / 6;
        (1 : ℝ) / 3, (1 : ℝ) / 3, (1 : ℝ) / 3;
        0, (3 : ℝ) / 4, (1 : ℝ) / 4] := by
  -- Proof comment: evaluate the `ENNReal.toReal` entries of the transition matrix one by one.
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [transitionMatrixReal,
    transitionMatrix]

/-- The characteristic polynomial of the real transition matrix splits
with roots `1`, `(1 - √41) / 24`, and `spectralRate`. -/
theorem transitionMatrixReal_charpoly :
    transitionMatrixReal.charpoly =
      (Polynomial.X - Polynomial.C (1 : ℝ)) *
        (Polynomial.X - Polynomial.C ((1 - Real.sqrt 41) / 24)) *
          (Polynomial.X - Polynomial.C spectralRate) := by
  have hsqrt : (0 : ℝ) ≤ 41 := by positivity
  -- Proof comment: first compute the characteristic polynomial of the explicit matrix, then
  -- normalize the factored form by the quadratic identities for the two nontrivial roots.
  calc
    transitionMatrixReal.charpoly =
        Polynomial.X ^ 3 - Polynomial.C (13 / 12 : ℝ) * Polynomial.X ^ 2 +
          Polynomial.C (1 / 72 : ℝ) * Polynomial.X + Polynomial.C (5 / 72 : ℝ) := by
          apply Polynomial.funext
          intro x
          rw [Matrix.eval_charpoly, transitionMatrixReal_eq_explicit, Matrix.det_fin_three]
          simp [Matrix.scalar_apply, Matrix.sub_apply]
          ring
    _ =
        (Polynomial.X - Polynomial.C (1 : ℝ)) *
          (Polynomial.X - Polynomial.C ((1 - Real.sqrt 41) / 24)) *
            (Polynomial.X - Polynomial.C spectralRate) := by
          apply Polynomial.funext
          intro x
          rw [spectralRate]
          simp
          nlinarith only [congrArg (fun y : ℝ ↦ (x - 1) * y) (Real.sq_sqrt hsqrt)]

-- Proof sketch: compute the characteristic polynomial of `transitionMatrixReal`,
-- factor it as `(x - 1) * (72 x^2 - 6 x - 5) / 72`, and solve the quadratic factor. The two
-- nontrivial eigenvalues are `(1 ± √41) / 24`, so the spectral decay rate is the larger modulus
-- `(1 + √41) / 24`.
/-- The real spectrum of the transition matrix consists of `1` and the two
nontrivial eigenvalues `(1 - √41) / 24` and `(1 + √41) / 24`. -/
theorem spectrum_eq :
    spectrum ℝ transitionMatrixReal =
      ({1, (1 - Real.sqrt 41) / 24, spectralRate} : Set ℝ) := by
  ext x
  -- Proof comment: transport spectrum membership to the characteristic polynomial and split the
  -- resulting product of linear factors.
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, transitionMatrixReal_charpoly]
  simp only [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  rw [mul_eq_zero, mul_eq_zero]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    rcases hx with (h1 | h2) | h3
    · exact Or.inl <| sub_eq_zero.mp h1
    · exact Or.inr <| Or.inl <| sub_eq_zero.mp h2
    · exact Or.inr <| Or.inr <| sub_eq_zero.mp h3
  · intro hx
    rcases hx with h1 | (h2 | h3)
    · exact Or.inl <| Or.inl <| sub_eq_zero.mpr h1
    · exact Or.inl <| Or.inr <| sub_eq_zero.mpr h2
    · exact Or.inr <| sub_eq_zero.mpr h3

end ProbabilityTheory.ThreeStateExample
