/-
Copyright (c) 2025 Yantao Li, Yifan Bai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, fixed-point-iterations-in-lean, Yantao Li, Yifan Bai
Source: https://github.com/TTony2019/fixed-point-iterations-in-lean
-/

module

public import Mathlib.Analysis.InnerProductSpace.Defs

/-!
# Halpern iteration

The Halpern recurrence determines a trajectory from a map, an initial point, an anchor,
and a sequence of real weights.
-/

@[expose] public section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A Halpern trajectory starts at `x0` and combines the anchor `u` and the image
of the previous iterate under `T` with weights `α k` and `1 - α k`. -/
structure Halpern (T : H → H) where
  x0 : H
  u : H
  x : ℕ → H
  α : ℕ → ℝ
  update : ∀ k : ℕ, x (k + 1) = (α k) • u + (1 - α k) • (T (x k))
  initial_value : x 0 = x0

namespace Halpern

/-- Construct the Halpern trajectory recursively from the initial point and anchor. -/
def ofRecurrence (T : H → H) (x0 u : H) (α : ℕ → ℝ) : Halpern T where
  x0 := x0
  u := u
  x := fun n => Nat.recOn n x0 fun k xk => α k • u + (1 - α k) • T xk
  α := α
  update := fun _ => rfl
  initial_value := rfl

/-- The recursively constructed trajectory starts at `x0`. -/
@[simp] theorem ofRecurrence_zero (T : H → H) (x0 u : H) (α : ℕ → ℝ) :
    (ofRecurrence T x0 u α).x 0 = x0 :=
  rfl

/-- The successor iterate combines the anchor and the image of the previous iterate. -/
theorem ofRecurrence_succ (T : H → H) (x0 u : H) (α : ℕ → ℝ) (k : ℕ) :
    (ofRecurrence T x0 u α).x (k + 1) =
      α k • u + (1 - α k) • T ((ofRecurrence T x0 u α).x k) :=
  rfl

end Halpern
