/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
Source: https://github.com/openai/math
-/

/-
The integer encoding equations are adapted from the OpenAI Navier–Stokes
formalization at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0).
-/
module

public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Ring

/-!
# Primitive-recursive integer operations

Primitive-recursive constructions for the sign-case encoding of integers,
integer operations derived from it, and a basic primitive-recursive list family.
-/

@[expose] public section

/-- Integer encoding records a nonnegative sign by an even code. -/
theorem Encodable.encode_int_ofNat (n : ℕ) :
    Encodable.encode (Int.ofNat n) = 2 * n := rfl

/-- Integer encoding records a negative sign by an odd code. -/
theorem Encodable.encode_int_negSucc (n : ℕ) :
    Encodable.encode (Int.negSucc n) = 2 * n + 1 := rfl

/-- Decode an integer from the parity and quotient of its code. -/
theorem Denumerable.ofNat_int_eq (n : ℕ) : Denumerable.ofNat ℤ n =
    if n % 2 = 0 then Int.ofNat (n / 2) else Int.negSucc (n / 2) := by
  apply Encodable.encode_injective
  rw [Denumerable.encode_ofNat]
  split_ifs with hn
  · rw [Encodable.encode_int_ofNat]
    omega
  · rw [Encodable.encode_int_negSucc]
    omega

namespace Int

/-- The magnitude of the negative part of an integer, computed by subtracting its
nonnegative part from its absolute value in `ℕ`. -/
def natNegPart (c : ℤ) : ℕ := c.natAbs - c.toNat

/-- An integer is the difference of its nonnegative part and the magnitude of its negative
part, each cast from `ℕ` to `ℤ`. -/
theorem eq_toNat_sub_natNegPart (c : ℤ) : c = (c.toNat : ℤ) - (natNegPart c : ℤ) := by
  unfold natNegPart
  omega

/-- Multiplying an integer by a natural scalar gives the difference of the two scaled
natural parts. The products are formed in `ℕ` and cast to `ℤ` before subtraction. -/
theorem mul_natCast_eq_sub_natParts (c : ℤ) (m : ℕ) :
    c * (m : ℤ) = ((c.toNat * m : ℕ) : ℤ) - ((natNegPart c * m : ℕ) : ℤ) := by
  push_cast
  conv_lhs => rw [eq_toNat_sub_natNegPart c]
  ring

end Int

namespace Primrec

/-- Viewing an integer by its sign case is primitive recursive. -/
theorem intEquivNatSumNat : Primrec (Equiv.intEquivNatSumNat) := by
  have h : ∀ z : ℤ, Encodable.encode (Equiv.intEquivNatSumNat z) = Encodable.encode z := by
    intro z
    cases z <;> rfl
  exact Primrec.encode_iff.mp (Primrec.encode.of_eq fun z => (h z).symm)

/-- Rebuilding an integer from its sign case is primitive recursive. -/
theorem intEquivNatSumNat_symm : Primrec (Equiv.intEquivNatSumNat.symm) := by
  have h : ∀ s : ℕ ⊕ ℕ,
      Encodable.encode (Equiv.intEquivNatSumNat.symm s) = Encodable.encode s := by
    rintro (m | n) <;> rfl
  exact Primrec.encode_iff.mp (Primrec.encode.of_eq fun s => (h s).symm)

/-- `Int.natAbs` is primitive recursive. -/
theorem int_natAbs : Primrec Int.natAbs := by
  have h := Primrec.sumCasesOn intEquivNatSumNat
    (g := fun _ (m : ℕ) => m) (h := fun _ (n : ℕ) => n + 1)
    Primrec.snd (Primrec.succ.comp Primrec.snd)
  exact h.of_eq fun z => by cases z <;> rfl

/-- `Int.toNat` is primitive recursive. -/
theorem int_toNat : Primrec Int.toNat := by
  have h := Primrec.sumCasesOn intEquivNatSumNat
    (g := fun _ (m : ℕ) => m) (h := fun _ (_ : ℕ) => 0)
    Primrec.snd (Primrec.const 0)
  exact h.of_eq fun z => by cases z <;> rfl

/-- The natural magnitude of the negative part of an integer is primitive recursive. -/
theorem int_natNegPart : Primrec Int.natNegPart :=
  Primrec.nat_sub.comp int_natAbs int_toNat

/-- Nonnegativity of an integer is a primitive recursive predicate. -/
theorem int_nonneg : PrimrecPred fun z : ℤ => 0 ≤ z := by
  refine primrecPred_iff_primrec_decide.mpr ?_
  have h := Primrec.sumCasesOn intEquivNatSumNat
    (g := fun _ (_ : ℕ) => true) (h := fun _ (_ : ℕ) => false)
    (Primrec.const true) (Primrec.const false)
  exact h.of_eq fun z => by cases z <;> rfl

/-- The cast `ℕ → ℤ` is primitive recursive. -/
theorem int_natCast : Primrec ((↑) : ℕ → ℤ) := by
  have h := intEquivNatSumNat_symm.comp (Primrec.sumInl (β := ℕ) (α := ℕ))
  exact h.of_eq fun n => rfl

/-- The difference of two natural numbers, valued in `ℤ`, is primitive recursive. Note the
result is a genuine integer difference, not truncated subtraction. -/
theorem int_subNat : Primrec₂ fun a b : ℕ => ((a : ℤ) - b) := by
  have h : Primrec fun q : ℕ × ℕ =>
      if q.2 ≤ q.1 then Equiv.intEquivNatSumNat.symm (Sum.inl (q.1 - q.2))
      else Equiv.intEquivNatSumNat.symm (Sum.inr (q.2 - q.1 - 1)) := by
    refine Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst) ?_ ?_
    · exact intEquivNatSumNat_symm.comp
        (Primrec.sumInl.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
    · exact intEquivNatSumNat_symm.comp
        (Primrec.sumInr.comp
          (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst)
            (Primrec.const 1)))
  refine h.of_eq fun q => ?_
  obtain ⟨a, b⟩ := q
  by_cases hba : b ≤ a
  · simp only [hba, ite_true]
    change (((a - b : ℕ) : ℤ)) = ((a : ℤ) - b)
    omega
  · simp only [hba, ite_false]
    change Int.negSucc (b - a - 1) = ((a : ℤ) - b)
    rw [Int.negSucc_eq]
    omega

/-- Integer negation is primitive recursive. Written through the positive/negative parts, since
the shim's only integer primitive is `int_subNat`. -/
theorem int_neg : Primrec (fun z : ℤ => -z) := by
  have h : Primrec fun z : ℤ => ((z.natAbs - z.toNat : ℕ) : ℤ) - ((z.toNat : ℕ) : ℤ) :=
    Primrec₂.comp (f := fun a b : ℕ => ((a : ℤ) - b)) int_subNat
      (Primrec.nat_sub.comp int_natAbs int_toNat) int_toNat
  exact h.of_eq fun z => by omega

/-- Integer multiplication is primitive recursive. Every integer is `toNat - (natAbs - toNat)`,
so the product expands into four natural products. -/
theorem int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have key : ∀ z w : ℤ, z * w
      = ((z.toNat * w.toNat + (z.natAbs - z.toNat) * (w.natAbs - w.toNat) : ℕ) : ℤ)
        - ((z.toNat * (w.natAbs - w.toNat) + (z.natAbs - z.toNat) * w.toNat : ℕ) : ℤ) := by
    intro z w
    set a := z.toNat with ha
    set b := z.natAbs - z.toNat with hb
    set c := w.toNat with hc
    set d := w.natAbs - w.toNat with hd
    have hz : z = (a : ℤ) - (b : ℤ) := by omega
    have hw : w = (c : ℤ) - (d : ℤ) := by omega
    rw [hz, hw]
    push_cast
    ring
  have h : Primrec fun q : ℤ × ℤ =>
      ((q.1.toNat * q.2.toNat + (q.1.natAbs - q.1.toNat) * (q.2.natAbs - q.2.toNat) : ℕ) : ℤ)
        - ((q.1.toNat * (q.2.natAbs - q.2.toNat)
            + (q.1.natAbs - q.1.toNat) * q.2.toNat : ℕ) : ℤ) := by
    have hpz : Primrec fun q : ℤ × ℤ => q.1.toNat := int_toNat.comp Primrec.fst
    have hmz : Primrec fun q : ℤ × ℤ => q.1.natAbs - q.1.toNat :=
      Primrec.nat_sub.comp (int_natAbs.comp Primrec.fst) (int_toNat.comp Primrec.fst)
    have hpw : Primrec fun q : ℤ × ℤ => q.2.toNat := int_toNat.comp Primrec.snd
    have hmw : Primrec fun q : ℤ × ℤ => q.2.natAbs - q.2.toNat :=
      Primrec.nat_sub.comp (int_natAbs.comp Primrec.snd) (int_toNat.comp Primrec.snd)
    exact Primrec₂.comp (f := fun a b : ℕ => ((a : ℤ) - b)) int_subNat
      (Primrec.nat_add.comp (Primrec.nat_mul.comp hpz hpw) (Primrec.nat_mul.comp hmz hmw))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp hpz hmw) (Primrec.nat_mul.comp hmz hpw))
  exact h.of_eq fun q => (key q.1 q.2).symm

/-- Building a list of zeros is primitive recursive. -/
theorem list_replicate_zero : Primrec fun i : ℕ => List.replicate i (0 : ℕ) := by
  have h := Primrec.nat_rec' (f := fun i : ℕ => i) (g := fun _ : ℕ => ([] : List ℕ))
    (h := fun _ (q : ℕ × List ℕ) => 0 :: q.2) Primrec.id (Primrec.const ([] : List ℕ))
    (Primrec₂.comp Primrec.list_cons (Primrec.const 0) (Primrec.snd.comp Primrec.snd))
  refine h.of_eq fun i => ?_
  induction i with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, ← ih]

end Primrec
