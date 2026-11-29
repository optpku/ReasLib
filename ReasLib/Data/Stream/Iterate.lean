module

public import Mathlib.Data.Stream.Init
public import Mathlib.Logic.Function.Iterate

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
