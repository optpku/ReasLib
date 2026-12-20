/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.Matrix
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Detailed balance for matrix kernels

`MatrixDetailedBalance` says that the flow from `x` to `y`, weighted by the
measure of `{x}`, equals the flow in the reverse direction. `IsReversibleMatrix`
asserts that some measure satisfies this identity and permits the zero measure as
a witness. On countable discrete spaces, singleton detailed balance is equivalent
to setwise reversibility of the associated kernel.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 19.
-/

public section

open MeasureTheory
open scoped ENNReal MeasureTheory

namespace ProbabilityTheory

universe u

/-- The matrix `p` satisfies detailed balance with respect to `π` when the weighted
entries `p x y * π {x}` and `p y x * π {y}` agree for every pair of states. -/
def MatrixDetailedBalance {E : Type u} [MeasurableSpace E]
    (p : E → E → ℝ≥0∞) (π : Measure E) : Prop :=
  ∀ x y : E, p x y * π {x} = p y x * π {y}

/-- The matrix `p` is reversible if there exists a measure satisfying singleton detailed
balance. The witnessing measure is unrestricted and may be the zero measure. -/
def IsReversibleMatrix {E : Type u} [MeasurableSpace E]
    (p : E → E → ℝ≥0∞) : Prop :=
  ∃ π : Measure E, MatrixDetailedBalance p π

/-- On a discrete measurable space, detailed balance is equivalent to equality of the two
weighted singleton entries for every pair of states. -/
theorem matrixDetailedBalance_iff
    {E : Type u} [MeasurableSpace E] [DiscreteMeasurableSpace E]
    {p : E → E → ℝ≥0∞} {π : Measure E} :
    MatrixDetailedBalance p π ↔
      ∀ x y : E, p x y * π {x} = p y x * π {y} := by
  rfl

/-- A matrix on a discrete measurable space is reversible exactly when some measure
satisfies singleton detailed balance for it. -/
theorem isReversibleMatrix_iff_exists_measure
    {E : Type u} [MeasurableSpace E] [DiscreteMeasurableSpace E]
    {p : E → E → ℝ≥0∞} :
    IsReversibleMatrix p ↔
      ∃ π : Measure E, MatrixDetailedBalance p π := by
  rfl

variable {E : Type u} [MeasurableSpace E] [DiscreteMeasurableSpace E]

open scoped Classical

/-- On a countable discrete state space, the `π`-flow from `A` to `B` for a matrix kernel
is the sum of its entries over `A × B` weighted by the corresponding source singleton masses. -/
private theorem discreteMatrixKernel_flow [Countable E]
    {p : E → E → ℝ≥0∞} {π : Measure E}
    (A B : Set E) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ x in A, discreteMatrixKernel p x B ∂π =
      (∑' x : E,
        if x ∈ A then ∑' y : E, if y ∈ B then p x y * π ({x} : Set E) else 0 else 0) := by
  classical
  -- Proof comment: rewrite the restricted integral as an indicator integral and expand it over
  -- the countable discrete state space.
  rw [← lintegral_indicator hA, MeasureTheory.lintegral_countable']
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ A
  · rw [ite_eq_left hx, Set.indicator_of_mem hx]
    rw [discreteMatrixKernel_apply, Measure.sum_apply _ hB]
    have hmul :
        ∑' y : E, (if y ∈ B then p x y else 0) * π ({x} : Set E) =
          (∑' y : E, if y ∈ B then p x y else 0) * π ({x} : Set E) :=
      ENNReal.tsum_mul_right
    have hdirac :
        (fun y : E ↦ (p x y • Measure.dirac y) B) = fun y : E ↦ if y ∈ B then p x y else 0 := by
      funext y
      by_cases hy : y ∈ B <;> simp [Measure.smul_apply, hy]
    rw [hdirac]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmul.symm
  · rw [ite_eq_right hx, Set.indicator_of_notMem hx, zero_mul]

/-- On a countable discrete space, singleton detailed balance for a matrix implies setwise
reversibility of its kernel. -/
theorem discreteMatrixKernel_isReversible_of_detailedBalance [Countable E]
    {p : E → E → ℝ≥0∞} {π : Measure E}
    (hbal : ∀ x y : E, p x y * π ({x} : Set E) = p y x * π ({y} : Set E)) :
    Kernel.IsReversible (discreteMatrixKernel p) π := by
  classical
  intro A B hA hB
  let flowTerm : E → E → ℝ≥0∞ := fun x y ↦
    if x ∈ A ∧ y ∈ B then p x y * π ({x} : Set E) else 0
  have hflow_left :
      (∑' x : E, if x ∈ A then ∑' y : E, if y ∈ B then p x y * π ({x} : Set E) else 0 else 0) =
        ∑' x : E, ∑' y : E, flowTerm x y := by
    -- Proof comment: fold the two membership tests into a single indicator on `A × B`.
    refine tsum_congr fun x ↦ ?_
    by_cases hx : x ∈ A <;> simp [flowTerm, hx]
  have hflow_right :
      (∑' y : E, if y ∈ B then ∑' x : E, if x ∈ A then p y x * π ({y} : Set E) else 0 else 0) =
        ∑' y : E, ∑' x : E, flowTerm x y := by
    -- Proof comment: detailed balance identifies the reversed edge weight with the forward one.
    refine tsum_congr fun y ↦ ?_
    by_cases hy : y ∈ B
    · rw [ite_eq_left hy]
      refine tsum_congr fun x ↦ ?_
      by_cases hx : x ∈ A <;> simp [flowTerm, hx, hy, hbal y x]
    · simp [flowTerm, hy]
  calc
    ∫⁻ x in A, discreteMatrixKernel p x B ∂π
      = ∑' x : E, if x ∈ A then ∑' y : E, if y ∈ B then p x y * π ({x} : Set E) else 0 else 0 :=
          discreteMatrixKernel_flow A B hA hB
    _ = ∑' x : E, ∑' y : E, flowTerm x y := hflow_left
    _ = ∑' y : E, ∑' x : E, flowTerm x y := ENNReal.tsum_comm
    _ = ∑' y : E, if y ∈ B then ∑' x : E, if x ∈ A then p y x * π ({y} : Set E) else 0 else 0 :=
          hflow_right.symm
    _ = ∫⁻ x in B, discreteMatrixKernel p x A ∂π :=
          (discreteMatrixKernel_flow B A hB hA).symm

/-- A reversible matrix kernel on a countable discrete state space satisfies singleton detailed
balance. -/
theorem discreteMatrixKernel_detailedBalance_of_isReversible
    {p : E → E → ℝ≥0∞} {π : Measure E}
    [Countable E]
    (hrev : Kernel.IsReversible (discreteMatrixKernel p) π) :
    ∀ x y : E, p x y * π ({x} : Set E) = p y x * π ({y} : Set E) := by
  intro x y
  -- Proof comment: test reversibility on the measurable singletons `{x}` and `{y}` and collapse
  -- the resulting flow integrals with the discrete expansion lemma.
  calc
    p x y * π ({x} : Set E)
      = ∫⁻ z in ({x} : Set E), discreteMatrixKernel p z ({y} : Set E) ∂π := by
          symm
          simpa [discreteMatrixKernel_singleton] using
            (discreteMatrixKernel_flow ({x} : Set E) ({y} : Set E)
              (measurableSet_singleton x) (measurableSet_singleton y))
    _ = ∫⁻ z in ({y} : Set E), discreteMatrixKernel p z ({x} : Set E) ∂π := by
          simpa using
            (hrev (measurableSet_singleton x) (measurableSet_singleton y) :
              ∫⁻ z in ({x} : Set E), discreteMatrixKernel p z ({y} : Set E) ∂π =
                ∫⁻ z in ({y} : Set E), discreteMatrixKernel p z ({x} : Set E) ∂π)
    _ = p y x * π ({y} : Set E) := by
          simpa [discreteMatrixKernel_singleton] using
            (discreteMatrixKernel_flow ({y} : Set E) ({x} : Set E)
              (measurableSet_singleton y) (measurableSet_singleton x))

end ProbabilityTheory
