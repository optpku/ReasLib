/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
Source: https://github.com/openai/math
-/

/-
The factorial and bounded-search proofs are adapted from the OpenAI Navier–Stokes
formalization, openai/math at adc7f1241b42e322a6451854ab7e4b4c146bf78a
(lean/OAI/Analysis/PeriodicLattice/{Arithmetic,RationalArithmetic}.lean, Apache 2.0).
The bounded sum proof comes from lean/OAI/MathematicalPhysics/AlternatingFlow/EffectiveProfiles.lean
in the same revision.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.GCD.Basic

/-!
# Primitive recursive functions on natural numbers

Natural-number exponentiation is primitive recursive as a function of the base and
exponent. `Primrec.nat_pow` obtains the two-argument formulation by unpairing
Mathlib's `Nat.Primrec.pow`. Primitive recursion on the upper limit also yields
closure under finite sums of natural numbers.
-/

@[expose] public section

/-- Bounded search for the greatest common divisor of two natural numbers. -/
theorem Nat.findGreatest_dvd_eq_gcd (a b : ℕ) :
    Nat.findGreatest (fun d => d ∣ a ∧ d ∣ b) (a + b) = a.gcd b := by
  rcases Nat.eq_zero_or_pos (a + b) with h | h
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h
    rfl
  have hg : a.gcd b ≤ a + b :=
    Nat.le_of_dvd h (Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))
  have hcommon := Nat.findGreatest_spec (P := fun d => d ∣ a ∧ d ∣ b) hg
    ⟨Nat.gcd_dvd_left a b, Nat.gcd_dvd_right a b⟩
  exact le_antisymm (Nat.le_of_dvd (Nat.gcd_pos_iff.mpr (by omega))
    (Nat.dvd_gcd hcommon.1 hcommon.2))
    (Nat.le_findGreatest hg ⟨Nat.gcd_dvd_left a b, Nat.gcd_dvd_right a b⟩)

namespace Primrec

/-- Exponentiation of natural numbers is primitive recursive. -/
theorem nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

/-- The factorial function is primitive recursive. -/
theorem nat_factorial : Primrec Nat.factorial := by
  have step : Primrec₂ (fun n r : ℕ => (n + 1) * r) :=
    nat_mul.comp (succ.comp fst) snd
  exact (nat_rec₁ 1 step).of_eq (fun n => by induction n <;> simp [Nat.factorial, *])

/-- Divisibility of natural numbers is a primitive-recursive relation. -/
theorem nat_dvd : PrimrecRel ((· ∣ ·) : ℕ → ℕ → Prop) :=
  (Primrec.eq.comp (nat_mod.comp snd fst) (const 0)).of_eq
    (fun _ => Nat.dvd_iff_mod_eq_zero.symm)

/-- The greatest common divisor is primitive recursive. -/
theorem nat_gcd : Primrec₂ Nat.gcd := by
  have common : PrimrecRel (fun p : ℕ × ℕ => fun d => d ∣ p.1 ∧ d ∣ p.2) :=
    (nat_dvd.comp snd (fst.comp fst)).and (nat_dvd.comp snd (snd.comp fst))
  exact (nat_findGreatest nat_add common).of_eq (fun p => Nat.findGreatest_dvd_eq_gcd p.1 p.2)

/-- Coprimality of natural numbers is a primitive-recursive relation. -/
theorem nat_coprime : PrimrecRel Nat.Coprime :=
  (Primrec.eq.comp nat_gcd (const 1)).of_eq (fun _ => Iff.rfl)

end Primrec

/-- The partial sums of a primitive recursive family of natural numbers are primitive recursive. -/
theorem Primrec₂.sum_range {A : Type*} [Primcodable A] {f : A → ℕ → ℕ} (hf : Primrec₂ f) :
    Primrec₂ (fun a n => ∑ i ∈ Finset.range n, f a i) := by
  have hs : Primrec₂ (fun a : A => fun z : ℕ × ℕ => z.2 + f a z.1) :=
    Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
  have h := Primrec.nat_rec (Primrec.const (0 : ℕ) : Primrec (fun _ : A => (0 : ℕ))) hs
  refine h.of_eq ?_
  intro a n
  induction n with
  | zero => simp
  | succ n ih => simp only [Finset.sum_range_succ, ih]
