/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.RandomWalk.ConductanceTransition
public import ReasLib.Probability.Kernel.Matrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Probability.Kernel.Irreducible
import ReasLib.Probability.Kernel.Period
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Reversibility and irreducibility of conductance walks

The conductance measure assigns each vertex its total outgoing conductance. For
symmetric edge weights, the corresponding transition kernel is reversible with
respect to this measure.

For a simple random walk, positive one-step probabilities correspond to edges, and
a graph walk of a given length yields positive mass under that power of the kernel.
On a preconnected graph this gives irreducibility with respect to counting measure.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 19.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

universe u

variable {E : Type u} [MeasurableSpace E] [DiscreteMeasurableSpace E]

/-- The measure on the vertex set whose singleton mass at `x` is the total conductance `C(x)`. -/
@[expose] noncomputable def conductanceMeasure (C : E → E → ℝ≥0∞) : Measure E :=
  Measure.sum fun x : E ↦ conductance C x • Measure.dirac x

-- Proof sketch: expand `conductanceMeasure` as a sum of weighted Dirac masses and evaluate it on
-- the singleton `{x}`; only the `x`-term survives.
/-- The conductance measure assigns to `{x}` the total outgoing conductance `C(x)`. -/
@[simp]
theorem conductanceMeasure_apply_singleton (C : E → E → ℝ≥0∞) (x : E) :
    conductanceMeasure C {x} = conductance C x := by
  -- Evaluate the sum of weighted Dirac masses on the singleton `{x}`.
  simpa [conductanceMeasure] using
    (Measure.sum_smul_dirac_singleton (f := fun y : E ↦ conductance C y) (a := x))

section ConductanceReversibility

variable {C : E → E → ℝ≥0∞}

/-- Integrating a nonnegative function against the conductance measure sums its values
weighted by the total outgoing conductance at each vertex. -/
theorem lintegral_conductanceMeasure (f : E → ℝ≥0∞) :
    ∫⁻ x, f x ∂ conductanceMeasure C = ∑' x : E, conductance C x * f x := by
  rw [conductanceMeasure, lintegral_sum_measure]
  refine tsum_congr fun x ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- The mass that the conductance kernel transports from `A` to a
measurable set `B` is the double sum of the conductances on `A × B`. -/
private theorem conductanceKernel_flow
    (hC_finite : ∀ x : E, conductance C x < ∞)
    (hC_pos : ∀ x : E, 0 < conductance C x)
    (A B : Set E) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ x in A, discreteMatrixKernel (conductanceTransitionMatrix C) x B ∂ conductanceMeasure C
      = ∑' x : E, Set.indicator A (fun x ↦ ∑' y : E, Set.indicator B (fun y ↦ C x y) y) x := by
  classical
  -- Expand the restricted integral through the Dirac-sum definition of `conductanceMeasure C`.
  rw [← lintegral_indicator hA, lintegral_conductanceMeasure]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ A
  · simp only [Set.indicator_of_mem hx]
    calc
      conductance C x * discreteMatrixKernel (conductanceTransitionMatrix C) x B
          = conductance C x *
              ∑' y : E, if y ∈ B then conductanceTransitionMatrix C x y else (0 : ℝ≥0∞) := by
                rw [discreteMatrixKernel_apply_set (conductanceTransitionMatrix C) x B hB]
      _ = ∑' y : E,
            conductance C x *
              (if y ∈ B then conductanceTransitionMatrix C x y else (0 : ℝ≥0∞)) := by
            rw [← ENNReal.tsum_mul_left]
      _ = ∑' y : E, Set.indicator B (fun y ↦ C x y) y := by
            refine tsum_congr fun y ↦ ?_
            by_cases hy : y ∈ B
            · rw [Set.indicator_of_mem hy, ite_eq_left hy, conductance_mul_transitionMatrix hC_finite hC_pos]
            · rw [Set.indicator_of_notMem hy, ite_eq_right hy, mul_zero]
  · simp only [Set.indicator_of_notMem hx, mul_zero]

-- Proof sketch: on singleton sets `{x}` and `{y}`, the reversibility identity becomes
-- `conductance C x * conductanceTransitionMatrix C x y =
-- conductance C y * conductanceTransitionMatrix C y x`. Apply
-- `conductance_mul_transitionMatrix` on both sides and use the symmetry hypothesis
-- `hC_symm`.
/-- For a symmetric conductance family `C` with finite positive vertex weights, the
discrete kernel with transition matrix `p(x,y) = C(x,y) / C(x)` is reversible with respect to the
measure whose singleton masses are `π({x}) = C(x)`. -/
theorem conductanceKernel_isReversible
    (hC_symm : ∀ x y : E, C x y = C y x)
    (hC_finite : ∀ x : E, conductance C x < ∞)
    (hC_pos : ∀ x : E, 0 < conductance C x) :
    Kernel.IsReversible
      (discreteMatrixKernel (conductanceTransitionMatrix C))
      (conductanceMeasure C) := by
  classical
  intro A B hA hB
  let flowTerm : E → E → ℝ≥0∞ :=
    fun x y ↦ Set.indicator A (fun x ↦ Set.indicator B (fun y ↦ C x y) y) x
  have hflow_left :
      ∑' x : E, Set.indicator A (fun x ↦ ∑' y : E, Set.indicator B (fun y ↦ C x y) y) x
        = ∑' x : E, ∑' y : E, flowTerm x y := by
    -- Repackage the outer-inner condition into a single indicator on `A × B`.
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ A
    · simp only [flowTerm, Set.indicator_of_mem hx]
    · simp only [flowTerm, Set.indicator_of_notMem hx, tsum_zero]
  have hflow_right :
      ∑' y : E, Set.indicator B (fun y ↦ ∑' x : E, Set.indicator A (fun x ↦ C y x) x) y
        = ∑' y : E, ∑' x : E, flowTerm x y := by
    -- After swapping variables, symmetry turns `C y x` back into `C x y`.
    refine tsum_congr fun y => ?_
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy]
      refine tsum_congr fun x ↦ ?_
      by_cases hx : x ∈ A
      · simpa only [flowTerm, Set.indicator_of_mem hy, Set.indicator_of_mem hx] using hC_symm y x
      · simp only [flowTerm, Set.indicator_of_notMem hx]
    · rw [Set.indicator_of_notMem hy]
      symm
      refine (tsum_congr fun x ↦ ?_).trans tsum_zero
      by_cases hx : x ∈ A
      · simp only [flowTerm, Set.indicator_of_mem hx, Set.indicator_of_notMem hy]
      · simp only [flowTerm, Set.indicator_of_notMem hx]
  -- Rewrite both setwise flows by the helper theorem and swap the two `tsum`s.
  calc
    ∫⁻ x in A, discreteMatrixKernel (conductanceTransitionMatrix C) x B ∂ conductanceMeasure C
      = ∑' x : E, Set.indicator A (fun x ↦ ∑' y : E, Set.indicator B (fun y ↦ C x y) y) x :=
        conductanceKernel_flow hC_finite hC_pos A B hA hB
    _ = ∑' x : E, ∑' y : E, flowTerm x y := hflow_left
    _ = ∑' y : E, ∑' x : E, flowTerm x y := ENNReal.tsum_comm
    _ = ∑' y : E, Set.indicator B (fun y ↦ ∑' x : E, Set.indicator A (fun x ↦ C y x) x) y :=
          hflow_right.symm
    _ = ∫⁻ x in B, discreteMatrixKernel (conductanceTransitionMatrix C) x A ∂ conductanceMeasure C :=
        (conductanceKernel_flow hC_finite hC_pos B A hB hA).symm

end ConductanceReversibility

namespace IsSimpleRandomWalk

variable {p : E → E → ℝ≥0∞} {G : SimpleGraph E}

/-- The one-step kernel of a simple random walk has positive singleton mass exactly along
the edges of its graph. -/
theorem kernel_singleton_pos_iff_adj (hWalk : IsSimpleRandomWalk p G) {x y : E} :
    0 < discreteMatrixKernel p x {y} ↔ G.Adj x y := by
  rw [discreteMatrixKernel_apply_singleton, hWalk.transition_eq x y, ENNReal.div_pos_iff]
  by_cases hxy : G.Adj x y <;>
    simp [simpleGraphWeights, hxy, ne_of_lt (hWalk.conductance_lt_top x)]

/-- A graph walk gives positive singleton mass from its start to its end at the time equal
to its length. -/
theorem pos_kernel_pow_singleton_of_walk (hWalk : IsSimpleRandomWalk p G) {x y : E}
    (w : G.Walk x y) :
    0 < (discreteMatrixKernel p ^ w.length) x {y} := by
  induction w with
  | @nil x =>
      exact (mem_positiveTransitionStepSet_iff _ x x 0).mp
        (zero_mem_positiveTransitionStepSet_self _ x)
  | @cons x y z hxy w ih =>
      have hstep : 1 ∈ positiveTransitionStepSet (discreteMatrixKernel p) x y := by
        rw [mem_positiveTransitionStepSet_iff, pow_one]
        exact (hWalk.kernel_singleton_pos_iff_adj).2 hxy
      have htail := (mem_positiveTransitionStepSet_iff _ y z w.length).mpr ih
      have htotal := positiveTransitionStepSet_add_mem hstep htail
      simpa only [mem_positiveTransitionStepSet_iff, SimpleGraph.Walk.length_cons, Nat.add_comm]
        using htotal

/-- If a vertex is reachable from another in the graph, the simple random walk has
positive singleton mass between them at some time. -/
theorem exists_pos_kernel_pow_singleton_of_reachable (hWalk : IsSimpleRandomWalk p G)
    {x y : E} (hxy : G.Reachable x y) :
    ∃ n : ℕ, 0 < (discreteMatrixKernel p ^ n) x {y} := by
  obtain ⟨w⟩ := hxy
  exact ⟨w.length, hWalk.pos_kernel_pow_singleton_of_walk w⟩

/-- A simple random walk on a preconnected graph is irreducible with respect to
counting measure. -/
theorem isIrreducible_of_preconnected (hWalk : IsSimpleRandomWalk p G)
    (hG : G.Preconnected) :
    Kernel.IsIrreducible (Measure.count : Measure E) (discreteMatrixKernel p) where
  irreducible A _ hA x := by
    obtain ⟨y, hy⟩ := MeasureTheory.nonempty_of_measure_ne_zero (μ := Measure.count) hA.ne'
    obtain ⟨n, hn⟩ := hWalk.exists_pos_kernel_pow_singleton_of_reachable (hG x y)
    exact ⟨n, hn.trans_le (measure_mono (Set.singleton_subset_iff.mpr hy))⟩

end IsSimpleRandomWalk
end ProbabilityTheory
