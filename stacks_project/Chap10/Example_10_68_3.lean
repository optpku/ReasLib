/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# A regular sequence whose second term is a zerodivisor

@stack 00LH

The presentation data in the source is explicit: the infinitely generated
polynomial ring, both relation families, the quotient ring, and the maximal
ideal used for the local example are all named below.
-/

@[expose] public section

open scoped nonZeroDivisors

noncomputable section

namespace Algebra.Example_10_68_3

universe u

variable (k : Type u) [Field k]

/-- Variables `x`, `y`, and `w_i` in the presentation of Example 10.68.3. -/
inductive Variable
  | x
  | y
  | w : ℕ → Variable
  deriving DecidableEq

/-- The ambient polynomial ring `k[x,y,w_0,w_1,...]`. -/
abbrev PolynomialRing : Type u := MvPolynomial Variable k

/-- The relation `y w_i` in the presentation. -/
def yMulW (i : ℕ) : PolynomialRing k :=
  MvPolynomial.X Variable.y * MvPolynomial.X (Variable.w i)

/-- The relation `w_i - x w_(i+1)` in the presentation. -/
def wRecurrence (i : ℕ) : PolynomialRing k :=
  MvPolynomial.X (Variable.w i) -
    MvPolynomial.X Variable.x * MvPolynomial.X (Variable.w (i + 1))

/-- The two infinite families of defining relations. -/
def relations : Set (PolynomialRing k) :=
  Set.range (yMulW k) ∪ Set.range (wRecurrence k)

/-- The defining ideal `(y w_i, w_i - x w_(i+1) | i ≥ 0)`. -/
def ideal : Ideal (PolynomialRing k) := Ideal.span (relations k)

/-- The quotient ring in Example 10.68.3. -/
abbrev Ring : Type u := PolynomialRing k ⧸ ideal k

/-- The class of `x` in the quotient ring. -/
def x : Ring k := Ideal.Quotient.mk (ideal k) (MvPolynomial.X Variable.x)

/-- The class of `y` in the quotient ring. -/
def y : Ring k := Ideal.Quotient.mk (ideal k) (MvPolynomial.X Variable.y)

/-- The class of `w_i` in the quotient ring. -/
def w (i : ℕ) : Ring k :=
  Ideal.Quotient.mk (ideal k) (MvPolynomial.X (Variable.w i))

/-- The ideal `(x,y,w_i | i ≥ 0)` used for the local example. -/
def maximalIdeal : Ideal (Ring k) :=
  Ideal.span (Set.insert (x k) (Set.insert (y k) (Set.range (w k))))

#check @MaximalSpectrum.toPrimeSpectrum

#print axioms Algebra.Example_10_68_3.relations
#print axioms Algebra.Example_10_68_3.ideal

end Algebra.Example_10_68_3
