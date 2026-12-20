/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.MIRClosure
public import ReasLib.Optimization.MixedInteger

import Mathlib.Logic.Equiv.Set

/-!
# Mixed-integer rounding from two affine bounds

A mixed linear objective bounded above by both `b + α xₖ` and
`b + β (1 - xₖ)` is at most `b` when the slopes `α` and `β` are
positive and `xₖ` is integral. The cases `xₖ ≤ 0` and `xₖ ≥ 1` use
the first and second bounds, respectively. After concatenating the integral
and continuous coordinates, the resulting objective bound is a mixed-integer
rounding inequality for the displayed two-row system.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 5.6.
-/

public section

open scoped IntegerVectorNotation Matrix

namespace MixedIntegerSplitBounds

variable {n p : ℕ}

/-- The mixed-integer set of points `(x, y) ∈ ℤ^n × ℝ^p` whose objective `c x + g y`
lies below both `b + α xₖ` and `b + β (1 - xₖ)`, embedded in `ℝ^n × ℝ^p`. -/
@[expose] def feasibleSet
    (c : Fin n → ℝ) (g : Fin p → ℝ) (b alpha beta : ℝ) (k : Fin n) :
    Set (MixedRealPoint n p) :=
  mixed_integer_points
    {xy | mixed_linear_objective c g xy ≤ b + alpha * xy.1 k ∧
      mixed_linear_objective c g xy ≤ b + beta * (1 - xy.1 k)}

/-- Membership in the mixed feasible set amounts to integrality of the first block and
the two affine bounds on the mixed linear objective. -/
theorem mem_feasibleSet_iff
    (c : Fin n → ℝ) (g : Fin p → ℝ) (b alpha beta : ℝ) (k : Fin n)
    (xy : MixedRealPoint n p) :
    xy ∈ feasibleSet c g b alpha beta k ↔
      xy.1 ∈ ℤ^n ∧
        mixed_linear_objective c g xy ≤ b + alpha * xy.1 k ∧
          mixed_linear_objective c g xy ≤ b + beta * (1 - xy.1 k) := by
  rw [feasibleSet, mem_mixed_integer_points_iff, mem_mixed_integer_lattice_iff]
  exact ⟨fun ⟨hbounds, hx⟩ ↦ ⟨hx, hbounds⟩, fun ⟨hx, hbounds⟩ ↦ ⟨hbounds, hx⟩⟩

/-- Concatenating the integral and continuous coordinate blocks embeds the mixed feasible set
in `ℝ^(n + p)` for use with the mixed integer rounding predicate. -/
@[expose] def flatFeasibleSet
    (c : Fin n → ℝ) (g : Fin p → ℝ) (b alpha beta : ℝ) (k : Fin n) :
    Set (Fin (n + p) → ℝ) :=
  (Fin.appendEquiv n p) '' feasibleSet c g b alpha beta k

/-- A point belongs to the flattened feasible set exactly when splitting its coordinates
back into the two blocks gives a point of the mixed feasible set. -/
theorem mem_flatFeasibleSet_iff
    (c : Fin n → ℝ) (g : Fin p → ℝ) (b alpha beta : ℝ) (k : Fin n)
    (u : Fin (n + p) → ℝ) :
    u ∈ flatFeasibleSet c g b alpha beta k ↔
      (Fin.appendEquiv n p).symm u ∈ feasibleSet c g b alpha beta k :=
  Set.mem_image_equiv

/-- With positive slopes, the two affine bounds on an integral coordinate imply the
base bound `c x + g y ≤ b` on the mixed feasible set. -/
theorem objective_le_of_mem_feasibleSet
    (c : Fin n → ℝ) (g : Fin p → ℝ) (b alpha beta : ℝ) (k : Fin n)
    (halpha : 0 < alpha) (hbeta : 0 < beta)
    {xy : MixedRealPoint n p} (hxy : xy ∈ feasibleSet c g b alpha beta k) :
    mixed_linear_objective c g xy ≤ b := by
  rcases (mem_feasibleSet_iff c g b alpha beta k xy).mp hxy with ⟨hxInt, hleft, hright⟩
  have hkInt := mem_integerVectors_iff_forall.mp hxInt k
  rcases real_int_nonpos_or_one_le hkInt with hnonpos | hone
  · exact hleft.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos halpha.le hnonpos))
  · have hsub : 1 - xy.1 k ≤ 0 := sub_nonpos.mpr hone
    exact hright.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hbeta.le hsub))

/-- For positive slopes, the dot product with the concatenated coefficient row is at most
`b` throughout the flattened feasible set. -/
theorem dotProduct_le_of_mem_flatFeasibleSet
    (c : Fin n → ℝ) (g : Fin p → ℝ) (b alpha beta : ℝ) (k : Fin n)
    (halpha : 0 < alpha) (hbeta : 0 < beta)
    {u : Fin (n + p) → ℝ} (hu : u ∈ flatFeasibleSet c g b alpha beta k) :
    (Fin.append c g) ⬝ᵥ u ≤ b := by
  have hbound := objective_le_of_mem_feasibleSet c g b alpha beta k halpha hbeta
    ((mem_flatFeasibleSet_iff c g b alpha beta k u).mp hu)
  have hobj := MixedRealPoint.append_dotProduct_eq_mixed_linear_objective
    c g ((Fin.appendEquiv n p).symm u)
  rw [(Fin.appendEquiv n p).apply_symm_apply u] at hobj
  exact hobj ▸ hbound

/-- For positive slopes, the base bound with row `Fin.append c g` is a mixed integer
rounding inequality for the flattened feasible set, with the leading block integral. -/
theorem is_mixed_integer_rounding_inequality
    (c : Fin n → ℝ) (g : Fin p → ℝ) (b alpha beta : ℝ) (k : Fin n)
    (halpha : 0 < alpha) (hbeta : 0 < beta) :
    _root_.is_mixed_integer_rounding_inequality
      (Set.range (Fin.castAdd p)) (flatFeasibleSet c g b alpha beta k) (Fin.append c g) b :=
  is_valid_inequality.is_mixed_integer_rounding_inequality <|
    is_valid_inequality_iff.mpr fun _ hu ↦
      dotProduct_le_of_mem_flatFeasibleSet c g b alpha beta k halpha hbeta hu

end MixedIntegerSplitBounds
