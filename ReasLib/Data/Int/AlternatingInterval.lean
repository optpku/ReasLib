/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Int.Interval
import Lean.Elab.Tactic.Omega

/-!
# Alternating exhaustion of the integers

`Int.alternatingIcc` is an increasing sequence of finite closed integer
intervals. Its even stages are `[-k, k]` and its odd stages are
`[-k, k + 1]`. Every integer `z` belongs to the even stage indexed by
twice its absolute value, so the union of the intervals is all of `ℤ`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 1.
-/

public section

namespace Int

/-- The finite closed integer interval from `-(n / 2)` to `(n + 1) / 2`,
with division taken after casting `n` to `ℤ`. -/
@[expose] def alternatingIcc (n : ℕ) : Set ℤ :=
  Set.Icc (-((n : ℤ) / 2)) (((n : ℤ) + 1) / 2)

/-- The family of closed integer intervals obtained as the range of the alternating stages. -/
@[expose] def alternatingIccFamily : Set (Set ℤ) :=
  Set.range alternatingIcc

/-- The alternating integer intervals increase as the left endpoint moves weakly left
and the right endpoint moves weakly right. -/
theorem monotone_alternatingIcc : Monotone alternatingIcc := by
  intro m n hmn x hx
  rw [alternatingIcc, Set.mem_Icc] at hx ⊢
  omega

/-- Every alternating interval is finite because the integer order is locally finite. -/
theorem finite_alternatingIcc (n : ℕ) : (alternatingIcc n).Finite := by
  rw [alternatingIcc]
  exact Set.finite_Icc (-((n : ℤ) / 2)) (((n : ℤ) + 1) / 2)

/-- The even-indexed alternating interval is the symmetric integer interval `[-k, k]`. -/
theorem alternatingIcc_even (k : ℕ) :
    alternatingIcc (2 * k) = Set.Icc (-(k : ℤ)) (k : ℤ) := by
  ext z
  simp only [alternatingIcc, Set.mem_Icc]
  omega

/-- The odd-indexed alternating interval is the integer interval `[-k, k + 1]`. -/
theorem alternatingIcc_odd (k : ℕ) :
    alternatingIcc (2 * k + 1) = Set.Icc (-(k : ℤ)) ((k : ℤ) + 1) := by
  ext z
  simp only [alternatingIcc, Set.mem_Icc]
  omega

/-- The alternating intervals exhaust `ℤ`. Each integer `z` is already contained in the
even stage of index `2 * z.natAbs`. -/
theorem iUnion_alternatingIcc :
    (⋃ n : ℕ, alternatingIcc n) = (Set.univ : Set ℤ) := by
  ext z
  constructor
  · intro _
    exact Set.mem_univ z
  · intro _
    refine Set.mem_iUnion.mpr ⟨2 * Int.natAbs z, ?_⟩
    rw [alternatingIcc_even, Set.mem_Icc]
    constructor
    · have hleft : -z ≤ (Int.natAbs z : ℤ) := by
        simpa using (Int.le_natAbs (a := -z))
      omega
    · exact Int.le_natAbs

end Int
