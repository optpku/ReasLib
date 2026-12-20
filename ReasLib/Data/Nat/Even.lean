/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Logic.Equiv.Defs

/-!
# The natural numbers and the even naturals

Doubling is a bijection from `ℕ` to the subtype of even natural
numbers. `Nat.evenEquiv` packages this bijection as an equivalence
whose value at `n` has underlying natural number `2 * n`.
-/

@[expose] public section

namespace Nat

/-- Doubling is a bijection from the natural numbers onto the subtype of even naturals. -/
theorem two_mul_even_bijective :
    Function.Bijective
      (fun n : ℕ => (⟨2 * n, even_two_mul n⟩ : {m : ℕ // Even m})) := by
  constructor
  · intro a b h
    have h' : 2 * a = 2 * b := by
      exact congrArg Subtype.val h
    exact Nat.mul_left_cancel (by decide : 0 < 2) h'
  · intro y
    rcases y with ⟨k, hk⟩
    rcases (even_iff_exists_two_mul.mp hk) with ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    apply Subtype.ext
    rfl

/-- The equivalence from the natural numbers to the even naturals given by doubling. -/
noncomputable def evenEquiv : ℕ ≃ {n : ℕ // Even n} :=
  Equiv.ofBijective (fun n => ⟨2 * n, even_two_mul n⟩) two_mul_even_bijective

/-- The natural-number value of the doubling equivalence at `n` is `2 * n`. -/
theorem evenEquiv_apply (n : ℕ) : (evenEquiv n).val = 2 * n := rfl

end Nat

end
