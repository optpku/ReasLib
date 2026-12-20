/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yifan Bai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Order.MinMax

/-!
# Strict sublevels of an infimal maximum

Given two functions on an additive group with values in a complete linear
order, take the infimum over all decompositions of a point of the larger
of the two component values. At every threshold the strict sublevel of
this infimal maximum is the Minkowski sum of the two input strict
sublevels. The strict inequality ensures that some decomposition has
both component values below the threshold.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 5.
-/

public section

namespace Set

variable {G L : Type*} [AddGroup G] [CompleteLinearOrder L]

/-- If the infimum of `max (f1 (x - y)) (f2 y)` over `y` is below `α`, then `x` lies
in the Minkowski sum of the strict sublevel sets of `f1` and `f2` at `α`. -/
theorem mem_image2_add_of_inf_max_lt {f1 f2 : G → L} {α : L} {x : G}
    (hx : sInf { z : L | ∃ y, z = max (f1 (x - y)) (f2 y) } < α) :
    x ∈ Set.image2 (fun a b => a + b) { a : G | f1 a < α } { b : G | f2 b < α } := by
  obtain ⟨z, ⟨y, rfl⟩, hz⟩ := sInf_lt_iff.mp hx
  obtain ⟨hxy, hy⟩ := max_lt_iff.mp hz
  exact Set.mem_image2.mpr ⟨x - y, hxy, y, hy, sub_add_cancel x y⟩

/-- If `x` is the sum of points in the strict sublevel sets of `f1` and `f2` at `α`,
then the infimum of `max (f1 (x - y)) (f2 y)` over `y` is below `α`. -/
theorem inf_max_lt_of_mem_image2_add {f1 f2 : G → L} {α : L} {x : G}
    (hx : x ∈ Set.image2 (fun a b => a + b) { a : G | f1 a < α } { b : G | f2 b < α }) :
    sInf { z : L | ∃ y, z = max (f1 (x - y)) (f2 y) } < α := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_image2.mp hx
  have hmax : max (f1 a) (f2 b) < α := max_lt_iff.mpr ⟨ha, hb⟩
  have hmem : max (f1 a) (f2 b) ∈
      { z : L | ∃ y, z = max (f1 ((a + b) - y)) (f2 y) } := by
    exact ⟨b, by rw [add_sub_cancel_right]⟩
  exact lt_of_le_of_lt (sInf_le hmem) hmax

/-- The strict sublevel set of the infimal maximum `x ↦ inf_y max (f1 (x - y)) (f2 y)`
at any threshold is the Minkowski sum of the two input strict sublevel sets at that threshold. -/
theorem strictSublevel_inf_max_eq_image2_add {f1 f2 : G → L} :
    let f : G → L := fun x => sInf { z : L | ∃ y : G, z = max (f1 (x - y)) (f2 y) }
    ∀ α : L,
      { x : G | f x < α } =
        Set.image2 (fun x y => x + y) { x : G | f1 x < α } { y : G | f2 y < α } := by
  dsimp
  intro α
  apply Set.ext
  intro x
  exact ⟨mem_image2_add_of_inf_max_lt, inf_max_lt_of_mem_image2_add⟩

end Set
