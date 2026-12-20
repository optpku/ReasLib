/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Stream.Init
public import Mathlib.Logic.Function.Iterate

/-!
# Iterating the tail of a stream

On a one-sided stream, the tail shifts every coordinate one position to the
left. Taking the tail `n` times sends coordinate `k` to the original
coordinate `n + k`. In particular, the original coordinate `n` can be read
at coordinate zero of the shifted stream.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 20.
-/

public section

namespace Stream'

variable {E : Type*}

/-- Iterating the one-sided shift drops the first `n` coordinates of a path. -/
theorem iterate_tail_apply (ω : Stream' E) (n k : ℕ) :
    (Stream'.tail^[n]) ω k = ω (n + k) := by
  induction n generalizing ω k with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ, Function.comp_apply, ih]
      change ω ((n + k) + 1) = ω (n.succ + k)
      rw [Nat.succ_add]

/-- The `n`th coordinate of a path is its initial coordinate after `n` one-sided shifts. -/
theorem get_eq_iterate_tail_zero (ω : ℕ → E) (n : ℕ) :
    ω n = (Stream'.tail^[n]) ω 0 := by
  simpa using (iterate_tail_apply ω n 0).symm

end Stream'
