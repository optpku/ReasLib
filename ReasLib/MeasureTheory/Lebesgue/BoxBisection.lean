module

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import ReasLib.Analysis.Order.BoxBisection
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory

/-- For an axis-aligned box with ordered endpoints, a midpoint coordinate bisection step halves
the real-valued Lebesgue volume. -/
-- Proof sketch: use `volume_Icc_pi_toReal` to express the volume of each box as the product of its
-- side lengths, then factor out the bisected coordinate, whose length is halved.
public theorem IsMidpointCoordinateBisectionStep.volume_Icc_toReal_eq_half
    {n : ℕ} {a b a' b' : Fin n → ℝ} {i : Fin n}
    (hbox : a ≤ b)
    (hstep : IsMidpointCoordinateBisectionStep a b a' b' i) :
    (volume (Set.Icc a' b')).toReal = (1 / 2 : ℝ) * (volume (Set.Icc a b)).toReal := by
  have hsideEq := midpointCoordinateBisectionStep_sideLengths_eq_update hstep
  have hside :
      (fun j ↦ b' j - a' j) = Function.update (fun j ↦ b j - a j) i ((b i - a i) / 2) := by
    funext j
    exact congrFun hsideEq j
  have hbox' : a' ≤ b' := by
    intro j
    have hnonneg : 0 ≤ Function.update (fun j ↦ b j - a j) i ((b i - a i) / 2) j := by
      by_cases hj : j = i
      · subst j
        have hwidth : 0 ≤ b i - a i := sub_nonneg.mpr (hbox i)
        simpa [Function.update_self] using div_nonneg hwidth (show (0 : ℝ) ≤ 2 by norm_num)
      · simp [hj, sub_nonneg.mpr (hbox j)]
    have hjwidth :
        b' j - a' j = Function.update (fun j ↦ b j - a j) i ((b i - a i) / 2) j := by
      exact congrFun hside j
    have : 0 ≤ b' j - a' j := by
      rw [hjwidth]
      exact hnonneg
    exact sub_nonneg.mp this
  rw [Real.volume_Icc_pi_toReal hbox', Real.volume_Icc_pi_toReal hbox, hside]
  rw [Finset.prod_update_of_mem (Finset.mem_univ i)]
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i)]
  ring
