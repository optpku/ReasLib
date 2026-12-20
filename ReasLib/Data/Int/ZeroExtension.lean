/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Data.Nat.ZeroDelay
public import Mathlib.Data.Int.Basic

/-!
# Zero extension to integer indices

`ADMM.UnitCircle.Supply.extendZero` extends a sequence indexed by natural
numbers to all integer times by assigning zero at negative indices.
Evaluating the extended sequence at `k - j` for natural `k` and `j`
agrees with the one-sided zero-filled delay.
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
-/

@[expose] public section

namespace ADMM.UnitCircle.Supply

/-- Zero extension from nonnegative integer times to all integer times. -/
def extendZero {X : Type*} [Zero X] (x : ℕ → X) (k : ℤ) : X :=
  if 0 ≤ k then x k.toNat else 0

/-- At a natural index, the zero extension agrees with the original sequence. -/
@[simp] lemma extendZero_nat {X : Type*} [Zero X] (x : ℕ → X) (k : ℕ) :
    extendZero x k = x k := by simp [extendZero]

/-- At a negative successor index, the zero extension vanishes. -/
@[simp] lemma extendZero_negSucc {X : Type*} [Zero X] (x : ℕ → X) (k : ℕ) :
    extendZero x (-(k + 1 : ℤ)) = 0 := by
  have hneg : ¬ (0 : ℤ) ≤ -(k + 1 : ℤ) := by omega
  simp only [extendZero, ite_eq_right hneg]

/-- The bilateral delay restricts to the one-sided delay after zero extension. -/
lemma extendZero_delay {X : Type*} [Zero X] (x : ℕ → X) (j k : ℕ) :
    extendZero x ((k : ℤ) - j) = zeroDelay x j k := by
  by_cases hj : j ≤ k
  · have hkj : (0 : ℤ) ≤ (k : ℤ) - j := by omega
    simp only [extendZero, ite_eq_left hkj, zeroDelay, ite_eq_left hj]
    congr 1
    omega
  · have hkj : ¬ (0 : ℤ) ≤ (k : ℤ) - j := by omega
    simp only [extendZero, ite_eq_right hkj, zeroDelay, ite_eq_right hj]

end ADMM.UnitCircle.Supply
