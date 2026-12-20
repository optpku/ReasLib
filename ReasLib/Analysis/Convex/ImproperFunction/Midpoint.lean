/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.FunctionOn
import ReasLib.Data.EReal.RealBounds
import Mathlib.Tactic.Ring

/-!
# Midpoints of extended-real convex functions

If an epigraph-convex function takes the value `-∞` at one endpoint of a
segment and the other endpoint lies below `+∞`, then its midpoint value is
`-∞`. Indeed, the epigraph height at the first endpoint can be chosen low
enough to put the midpoint below any prescribed real height.
-/

public section

/-- If a convex function is `⊥` at the left endpoint and its midpoint value differs from
`⊥`, then its value at the right endpoint is `⊤`. -/
theorem ERealConvex.eq_top_of_midpoint_ne_bot
    {k : ℕ} {g : (Fin k → ℝ) → EReal} {x y m : Fin k → ℝ}
    (hConv : ConvexFunction g)
    (hMid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = m)
    (hmNeBot : g m ≠ (⊥ : EReal)) (hxBot : g x = (⊥ : EReal)) :
    g y = (⊤ : EReal) := by
  by_contra hy
  obtain ⟨r, hr⟩ := exists_real_not_le_of_ne_bot hmNeBot
  let b := (g y).toReal
  have hx : (x, 2 * r - b) ∈ epigraph Set.univ g := ⟨Set.mem_univ x, by simp [hxBot]⟩
  have hy' : (y, b) ∈ epigraph Set.univ g := ⟨Set.mem_univ y, EReal.le_coe_toReal hy⟩
  have h := hConv hx hy' (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hbound := h.2
  change g ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ≤
    (((1 / 2 : ℝ) * (2 * r - b) + (1 / 2 : ℝ) * b : ℝ) : EReal) at hbound
  rw [hMid, show (1 / 2 : ℝ) * (2 * r - b) + 1 / 2 * b = r by ring] at hbound
  exact hr hbound
