/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic

/-!
# Strict feasibility margin

For a nonempty finite family of inequalities `g i x ≤ 0`, the strict feasibility
margin at `x` is the minimum of the slacks `-g i x`. Strict feasibility makes this
minimum positive, and the margin gives a common lower bound on the individual slacks.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 8.
-/

noncomputable section

universe u

@[expose] public section

section

variable {E : Type u} {m : ℕ}

/-- The smallest strict-feasibility slack `min_i {-g_i(x)}` of the coordinatewise constraint
family `g` at the point `x`. -/
public def strict_feasibility_margin [NeZero m] (g : Fin m → E → ℝ) (x : E) : ℝ :=
  ((Finset.univ).image fun i : Fin m ↦ -g i x).min'
    (Finset.univ_nonempty.image fun i : Fin m ↦ -g i x)

/-- `strict_feasibility_margin g x` is the finite minimum of the slack set
`{-g_i(x) | i : Fin m}`. -/
@[simp] public theorem strict_feasibility_margin_def [NeZero m]
    (g : Fin m → E → ℝ) (x : E) :
    strict_feasibility_margin g x =
      ((Finset.univ).image fun i : Fin m ↦ -g i x).min'
        (Finset.univ_nonempty.image fun i : Fin m ↦ -g i x) := by
  rfl

/-- A point satisfying every constraint strictly has a positive strict-feasibility margin. -/
public lemma strict_feasibility_margin_pos [NeZero m]
    {g : Fin m → E → ℝ} {xBar : E}
    (hgBar : ∀ i : Fin m, g i xBar < 0) :
    0 < strict_feasibility_margin g xBar := by
  -- The minimum slack is itself one of the slacks `-g_i(xBar)`, and each such slack is positive.
  rw [strict_feasibility_margin_def]
  rcases Finset.mem_image.mp
      (Finset.min'_mem
        ((Finset.univ).image fun i : Fin m ↦ -g i xBar)
        (Finset.univ_nonempty.image fun i : Fin m ↦ -g i xBar)) with
    ⟨i, -, hi⟩
  rw [← hi]
  exact neg_pos.mpr (hgBar i)

/-- The strict-feasibility margin is at most every individual slack `-g_i(x)`. -/
public lemma strict_feasibility_margin_le_neg_constraint [NeZero m]
    {g : Fin m → E → ℝ} {xBar : E} (i : Fin m) :
    strict_feasibility_margin g xBar ≤ -g i xBar := by
  -- The minimum of the finite slack set is below every element of that set.
  rw [strict_feasibility_margin_def]
  exact Finset.min'_le
    ((Finset.univ).image fun j : Fin m ↦ -g j xBar)
    (-g i xBar)
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

end

end
