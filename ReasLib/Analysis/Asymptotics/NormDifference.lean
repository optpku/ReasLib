/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.Ring

/-!
# Big-O bounds from differences of squared norms

If the sum of two norms is eventually bounded below by a positive
constant `c`, a Big-O bound for the difference of their squares gives
a Big-O bound at the same scale for the difference of the norms.
Factoring the difference of squares divides the bound constant by `c`.
-/

public section

open Filter
open scoped Topology

namespace Asymptotics.IsBigO

/-- A lower bound on the sum of two norms turns a squared-norm remainder into a norm
remainder with the reciprocal lower-bound constant. -/
theorem norm_sub_of_sq_norm_sub
    {α F : Type*} [NormedAddCommGroup F]
    {l : Filter α} {u v : α → F} {r : α → ℝ}
    (hSq : (fun x ↦ ‖u x‖ ^ 2 - ‖v x‖ ^ 2) =O[l] r)
    {c : ℝ} (hc : 0 < c)
    (hLower : ∀ᶠ x in l, c ≤ ‖u x‖ + ‖v x‖) :
    (fun x ↦ ‖u x‖ - ‖v x‖) =O[l] r := by
  obtain ⟨C, hbound'⟩ := hSq.bound
  apply Asymptotics.IsBigO.of_bound (C / c)
  filter_upwards [hLower, hbound'] with x hxLower hxBound
  have hidentity :
      (‖u x‖ - ‖v x‖) * (‖u x‖ + ‖v x‖) =
        ‖u x‖ ^ 2 - ‖v x‖ ^ 2 := by
    ring
  have habsIdentity :
      |‖u x‖ - ‖v x‖| * (‖u x‖ + ‖v x‖) =
        |‖u x‖ ^ 2 - ‖v x‖ ^ 2| := by
    have hsum : 0 ≤ ‖u x‖ + ‖v x‖ :=
      add_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [← abs_of_nonneg hsum, ← abs_mul, hidentity]
  have hscaled :
      |‖u x‖ - ‖v x‖| * c ≤
        |‖u x‖ ^ 2 - ‖v x‖ ^ 2| := by
    calc
      |‖u x‖ - ‖v x‖| * c ≤
          |‖u x‖ - ‖v x‖| * (‖u x‖ + ‖v x‖) := by
        exact mul_le_mul_of_nonneg_left hxLower (abs_nonneg _)
      _ = |‖u x‖ ^ 2 - ‖v x‖ ^ 2| := habsIdentity
  calc
    ‖‖u x‖ - ‖v x‖‖ = |‖u x‖ - ‖v x‖| := Real.norm_eq_abs _
    _ ≤ |‖u x‖ ^ 2 - ‖v x‖ ^ 2| / c :=
      (le_div_iff₀ hc).2 hscaled
    _ = ‖‖u x‖ ^ 2 - ‖v x‖ ^ 2‖ / c := by
      rw [Real.norm_eq_abs]
    _ ≤ (C * ‖r x‖) / c := by
      exact div_le_div_of_nonneg_right hxBound (le_of_lt hc)
    _ = (C / c) * ‖r x‖ := by ring

end Asymptotics.IsBigO
