/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import ReasLib.Analysis.Order.BoxBisection
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lebesgue volume of a bisected box

For a closed box in a finite product of real lines with ordered endpoints,
taking either half along one coordinate at its midpoint halves the real-valued
Lebesgue volume. The volume is the product of the side lengths, and the
bisection divides one factor by two.
-/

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
