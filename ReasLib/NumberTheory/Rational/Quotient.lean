/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-!
# A quotient presentation of the rational numbers

Pairs of an integer numerator and a positive natural denominator are
equivalent when their cross products agree. The quotient by this relation
is equivalent to `ℚ`. The equivalence sends a pair to the quotient of
its entries, and its inverse uses the canonical numerator and denominator
of a rational number.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Section 0.3.
-/

@[expose] public section

namespace ReasLib

/-- Integer numerators paired with strictly positive natural denominators. -/
def RatPair : Type :=
  {p : ℤ × ℕ // 0 < p.2}

namespace RatPair

/-- Two numerator–denominator pairs are related when their cross products agree. -/
def Rel (p q : RatPair) : Prop :=
  p.1.1 * (q.1.2 : ℤ) = q.1.1 * (p.1.2 : ℤ)

/-- The relation used to define rationals as pairs is an equivalence relation. -/
theorem rel_equivalence : Equivalence Rel := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    dsimp [Rel]
  · intro p q h
    simpa [Rel] using Eq.symm h
  · intro p q r h1 h2
    dsimp [Rel] at h1 h2 ⊢
    have h1' := congrArg (fun t => t * (r.1.2 : ℤ)) h1
    have h2' := congrArg (fun t => t * (p.1.2 : ℤ)) h2
    have h2'' : q.1.1 * (p.1.2 : ℤ) * (r.1.2 : ℤ) =
        r.1.1 * (q.1.2 : ℤ) * (p.1.2 : ℤ) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using h2'
    have h : p.1.1 * (q.1.2 : ℤ) * (r.1.2 : ℤ) =
        r.1.1 * (q.1.2 : ℤ) * (p.1.2 : ℤ) := by
      calc
        p.1.1 * (q.1.2 : ℤ) * (r.1.2 : ℤ) =
            q.1.1 * (p.1.2 : ℤ) * (r.1.2 : ℤ) := h1'
        _ = r.1.1 * (q.1.2 : ℤ) * (p.1.2 : ℤ) := h2''
    have hq : (q.1.2 : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt q.2)
    exact mul_left_cancel₀ hq (by
      simpa [mul_comm, mul_left_comm, mul_assoc] using h)

/-- The setoid of rational-number representatives as pairs of an integer and a natural
number with positive denominator. -/
def setoid : Setoid RatPair :=
  { r := Rel
    iseqv := rel_equivalence }

/-- Rational numbers as the quotient of integer–natural pairs by the relation `(a, b) ∼ (c, d)`
when `a * d = b * c`. -/
abbrev Quotient : Type :=
  Quot setoid

/-- Interpret a numerator–denominator pair as a rational number. -/
def toRat (p : RatPair) : ℚ :=
  (p.1.1 : ℚ) / (p.1.2 : ℚ)

/-- Cross-multiplication characterizes when two pairs represent the same rational. -/
lemma rel_iff_toRat_eq (p q : RatPair) :
    Rel p q ↔ toRat p = toRat q := by
  constructor
  · intro h
    have hp : (p.1.2 : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt p.2)
    have hq : (q.1.2 : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt q.2)
    have h' : (p.1.1 : ℚ) * q.1.2 = (q.1.1 : ℚ) * p.1.2 := by
      exact_mod_cast h
    dsimp [toRat]
    field_simp [hp, hq]
    simpa [mul_comm] using h'
  · intro h
    have hp : (p.1.2 : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt p.2)
    have hq : (q.1.2 : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt q.2)
    dsimp [toRat] at h
    field_simp [hp, hq] at h
    norm_cast at h
    simpa [Rel, mul_comm] using h

/-- The quotient of integer–natural pairs is equivalent to mathlib's rationals `ℚ`. -/
noncomputable def quotientEquivRat : Quotient ≃ ℚ := by
  classical
  refine
    { toFun := Quot.lift toRat (fun p q h => (rel_iff_toRat_eq p q).1 h)
      invFun := fun q =>
        Quot.mk _ ⟨(q.num, q.den), by
          have h := Rat.den_pos q
          simpa using h⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    refine Quot.induction_on x ?_
    intro p
    apply Quot.sound
    have h :
        toRat
            ⟨((toRat p).num, (toRat p).den), by
              have h := Rat.den_pos (toRat p)
              simpa using h⟩ =
          toRat p := by
      simpa [toRat] using (Rat.num_div_den (toRat p))
    exact (rel_iff_toRat_eq _ _).2 h
  · intro q
    simp [toRat, Rat.num_div_den]

/-- Evaluating a pair gives its numerator divided by its denominator. -/
theorem toRat_mk (a : ℤ) (b : ℕ) (hb : 0 < b) :
    toRat ⟨(a, b), hb⟩ = (a : ℚ) / (b : ℚ) := rfl

/-- The quotient equivalence evaluates any representative by division. -/
theorem quotientEquivRat_mk (p : RatPair) :
    quotientEquivRat (Quot.mk setoid p) = toRat p := rfl

/-- The inverse equivalence represents a rational by its canonical numerator and
denominator. -/
theorem quotientEquivRat_symm_apply (q : ℚ) :
    quotientEquivRat.symm q = Quot.mk setoid ⟨(q.num, q.den), Rat.den_pos q⟩ := rfl

end RatPair
end ReasLib
