/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Perspective
public import ReasLib.Analysis.Convex.ExtendedIndicator
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set

/-!
# Perspective of a shifted indicator function

For a set `C`, the perspective of one plus its extended indicator has value
`t` at `(t, x)` when `t > 0` and `x ∈ t • C`. Everywhere else its value
is `⊤`. If `C` is convex, this function has a convex real-height epigraph
in the scale and vector variables.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 8.
-/

@[expose] public section

open scoped Pointwise

universe u

namespace ERealFunction

variable {H : Type u}

section

variable [SMul ℝ H]

/-- The extended-real function attached to a set `C` takes the value `ξ` at `(ξ, x)` when
`ξ > 0` and `x ∈ ξ • C`, and `⊤` otherwise. -/
noncomputable def positiveScalingIndicator (C : Set H) : ℝ × H → EReal :=
  open scoped Classical in
  fun p ↦ if 0 < p.1 ∧ p.2 ∈ p.1 • C then (p.1 : EReal) else ⊤

end

variable [AddCommGroup H] [Module ℝ H]

/-- The positive-scaling indicator of `C` is the perspective of one plus the extended
indicator of `C`. -/
theorem positiveScalingIndicator_eq_perspective (C : Set H) :
    positiveScalingIndicator C = perspective ((fun _ ↦ (1 : EReal)) + extendedIndicator C) := by
  funext ⟨ξ, x⟩
  by_cases hξ : 0 < ξ
  · -- Normalizing by the positive scalar identifies the admissible points.
    have hmem : x ∈ ξ • C ↔ ξ⁻¹ • x ∈ C :=
      Set.mem_smul_set_iff_inv_smul_mem₀ hξ.ne' C x
    rw [perspective_apply_of_pos _ hξ]
    by_cases hx : ξ⁻¹ • x ∈ C
    · rw [add_extendedIndicator_apply_of_mem (fun _ ↦ (1 : EReal)) C hx]
      simp [positiveScalingIndicator, hξ, hmem, hx]
    · rw [add_extendedIndicator_apply_of_not_mem (fun _ ↦ (1 : EReal)) C
        (fun _ ↦ EReal.coe_ne_bot 1) hx]
      simp [positiveScalingIndicator, hξ, hmem, hx, EReal.coe_mul_top_of_pos hξ]
  · rw [perspective_apply_of_nonpos _ (le_of_not_gt hξ)]
    simp [positiveScalingIndicator, hξ]

/-- If `C` is convex, the function taking value `ξ` on pairs `(ξ, x)` with `ξ > 0` and
`x ∈ ξ • C` and value `⊤` elsewhere has a convex real-height epigraph. -/
theorem convex_realEpigraph_positiveScalingIndicator (C : Set H) (hC : Convex ℝ C) :
    Convex ℝ (realEpigraph (positiveScalingIndicator C)) := by
  rw [positiveScalingIndicator_eq_perspective]
  exact convex_epigraph_perspective _ (convex_realEpigraph_one_add_extendedIndicator C hC)

end ERealFunction
