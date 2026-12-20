/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Integer avoidance and endpoint displacement

If a continuous real function avoids all integers and its values at 0 and 1 differ by
an integer, the two values are equal. A nonzero integer displacement places an
integer between the endpoint values, which the intermediate value theorem forces
the function to attain on the unit interval.
-/

public section

/-- If a continuous real function `d` avoids all integer values, then any integer
displacement `d 1 - d 0` is zero. -/
theorem Real.int_step_eq_zero_of_avoids_int
    {d : ℝ → ℝ} (hd : Continuous d)
    (havoid : ∀ t : ℝ, ∀ n : ℤ, d t ≠ n) {k : ℤ}
    (hk : d 1 - d 0 = (k : ℝ)) :
    k = 0 := by
  -- Any nonzero integer jump would force the image of `[0, 1]` to cross an integer by IVT.
  by_contra hk0
  rcases lt_or_gt_of_ne hk0 with hkneg | hkpos
  · let n : ℤ := Int.floor (d 0)
    have hd10 : d 1 ≤ d 0 := by
      have hk_real : (k : ℝ) < 0 := by exact_mod_cast hkneg
      linarith [hk, hk_real]
    have hn_mem : ((n : ℤ) : ℝ) ∈ Set.uIcc (d 0) (d 1) := by
      rw [Set.uIcc_of_ge hd10]
      refine ⟨?_, ?_⟩
      · have hk_int : k ≤ -1 := by omega
        have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast hk_int
        have hlt : d 0 - 1 < (n : ℝ) := Int.sub_one_lt_floor (d 0)
        linarith [hk, hk_le, hlt]
      · exact Int.floor_le (d 0)
    obtain ⟨t, _, htd⟩ := (intermediate_value_uIcc (a := (0 : ℝ)) (b := 1) hd.continuousOn) hn_mem
    exact (havoid t n) (by simpa [n] using htd)
  · let n : ℤ := Int.floor (d 0) + 1
    have hd01 : d 0 ≤ d 1 := by
      have hk_real : (0 : ℝ) < k := by exact_mod_cast hkpos
      linarith [hk, hk_real]
    have hn_mem : ((n : ℤ) : ℝ) ∈ Set.uIcc (d 0) (d 1) := by
      rw [Set.uIcc_of_le hd01]
      refine ⟨?_, ?_⟩
      · have hlt : d 0 < (n : ℝ) := by
          simpa only [n, Int.cast_add, Int.cast_one] using Int.lt_floor_add_one (d 0)
        exact hlt.le
      · have hk_int : (1 : ℤ) ≤ k := by omega
        have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk_int
        have hfloor : ((Int.floor (d 0) : ℤ) : ℝ) ≤ d 0 := Int.floor_le (d 0)
        calc
          (n : ℝ) = ((Int.floor (d 0) : ℤ) : ℝ) + 1 := by simp [n]
          _ ≤ d 0 + 1 := by linarith
          _ ≤ d 0 + k := by linarith
          _ = d 1 := by linarith [hk]
    obtain ⟨t, _, htd⟩ := (intermediate_value_uIcc (a := (0 : ℝ)) (b := 1) hd.continuousOn) hn_mem
    exact (havoid t n) (by simpa [n] using htd)
