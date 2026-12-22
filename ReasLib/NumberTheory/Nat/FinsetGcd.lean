/-
Source: https://github.com/ShangtongZhang/rl-theory-in-lean
See LICENSES/LeanRLTheory.LICENSE for the MIT terms.
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Portions adapted from MIT-licensed work.
SPDX-FileCopyrightText: 2025 Shangtong Zhang <shangtong.zhang.cs@gmail.com>
Authors: ReasLib, LeanRLTheory, Shangtong Zhang
-/

module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Int.GCD
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Bézout's identity for finite natural families

The gcd of a natural-valued family on a finset is an integer linear combination
of its values.
-/

open scoped BigOperators

namespace Finset

/-- The gcd of the values of `f` on `s`, cast to an integer, is an integer linear
combination of those values. -/
public theorem exists_sum_mul_eq_natCast_gcd {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∃ c : ι → ℤ, (↑(s.gcd f) : ℤ) = ∑ i ∈ s, (f i : ℤ) * c i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert a s ha ih =>
      obtain ⟨c, hc⟩ := ih
      let g := s.gcd f
      let u := Nat.gcdA (f a) g
      let v := Nat.gcdB (f a) g
      refine ⟨fun i => if i = a then u else c i * v, ?_⟩
      rw [Finset.gcd_insert, Finset.sum_insert ha]
      change (Nat.gcd (f a) g : ℤ) =
        (f a : ℤ) * (if a = a then u else c a * v) +
          ∑ i ∈ s, (f i : ℤ) * (if i = a then u else c i * v)
      rw [ite_eq_left rfl]
      calc
        (Nat.gcd (f a) g : ℤ) = (f a : ℤ) * u + (g : ℤ) * v :=
          Nat.gcd_eq_gcd_ab (f a) g
        _ = (f a : ℤ) * u + ∑ i ∈ s, (f i : ℤ) * (if i = a then u else c i * v) := by
          congr 1
          change (↑(s.gcd f) : ℤ) * v = _
          rw [hc, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i hi
          have hia : i ≠ a := fun h => ha (h ▸ hi)
          rw [ite_eq_right hia, mul_assoc]

end Finset
