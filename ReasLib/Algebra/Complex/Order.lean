/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Order.Ring.Basic

/-!
# Order on the complex numbers

There is no partition of the complex numbers into positive, negative, and zero classes
such that negation exchanges the two sign classes and the positive class is closed under
addition and multiplication. Whichever sign the imaginary unit has, either it or its
negative is positive, and squaring it forces `-1` to be positive.

The same obstruction rules out a linear order making the usual complex field operations
into a strict ordered ring.
-/

@[expose] public section

namespace Complex

/-- If `i` is positive and positivity is closed
under multiplication, then `-1` is positive. -/
private lemma pos_neg_one_of_pos_I
    (Pos : ℂ → Prop)
    (hMulPos : ∀ z w : ℂ, Pos z → Pos w → Pos (z * w))
    (hPosI : Pos Complex.I) :
    Pos (-(1 : ℂ)) := by
  have hPosISq : Pos (Complex.I * Complex.I) :=
    hMulPos Complex.I Complex.I hPosI hPosI
  simpa [Complex.I_sq] using hPosISq

/-- If `i` is negative, negation sends negatives
to positives, and positivity is multiplicatively closed, then `-1` is positive. -/
private lemma pos_neg_one_of_neg_I
    (Pos Neg : ℂ → Prop)
    (hNegToPos : ∀ z : ℂ, Neg z → Pos (-z))
    (hMulPos : ∀ z w : ℂ, Pos z → Pos w → Pos (z * w))
    (hNegI : Neg Complex.I) :
    Pos (-(1 : ℂ)) := by
  have hPosNegI : Pos (-Complex.I) := hNegToPos Complex.I hNegI
  have hPosNegISq : Pos ((-Complex.I) * (-Complex.I)) :=
    hMulPos (-Complex.I) (-Complex.I) hPosNegI hPosNegI
  simpa [Complex.I_sq] using hPosNegISq

/-- Trichotomy at `i`, together with the
negation rule `Neg z → Pos (-z)` and multiplicative closure of positivity,
forces `-1` to be positive. -/
private lemma pos_neg_one_of_trichotomy
    (Pos Neg : ℂ → Prop)
    (hTrichotomy : ∀ z : ℂ, Pos z ∨ Neg z ∨ z = 0)
    (hNegToPos : ∀ z : ℂ, Neg z → Pos (-z))
    (hMulPos : ∀ z w : ℂ, Pos z → Pos w → Pos (z * w)) :
    Pos (-(1 : ℂ)) := by
  rcases hTrichotomy Complex.I with hPosI | hNegI | hIeqZero
  · exact pos_neg_one_of_pos_I Pos hMulPos hPosI
  · exact pos_neg_one_of_neg_I Pos Neg hNegToPos hMulPos hNegI
  · exact False.elim (Complex.I_ne_zero hIeqZero)

/-- If `-1` is positive, positivity is closed
under multiplication, and positives negate to negatives, then exclusivity of
positive/negative classes yields a contradiction. -/
private lemma false_of_pos_neg_one
    (Pos Neg : ℂ → Prop)
    (hPosNegExclusive : ∀ z : ℂ, ¬ (Pos z ∧ Neg z))
    (hPosToNeg : ∀ z : ℂ, Pos z → Neg (-z))
    (hMulPos : ∀ z w : ℂ, Pos z → Pos w → Pos (z * w))
    (hPosNegOne : Pos (-(1 : ℂ))) :
    False := by
  have hPosOneMul : Pos ((-(1 : ℂ)) * (-(1 : ℂ))) :=
    hMulPos (-(1 : ℂ)) (-(1 : ℂ)) hPosNegOne hPosNegOne
  have hPosOne : Pos (1 : ℂ) := by
    simpa using hPosOneMul
  have hNegNegOne : Neg (-(1 : ℂ)) := by
    simpa using hPosToNeg (1 : ℂ) hPosOne
  exact hPosNegExclusive (-(1 : ℂ)) ⟨hPosNegOne, hNegNegOne⟩

/-- There is no partition of the complex numbers into positive, negative, and zero classes
exchanged by negation and with the positive class closed under addition and multiplication. -/
theorem not_exists_positive_negative_zero_partition :
    ¬ ∃ Pos Neg : ℂ → Prop,
      (∀ z : ℂ,
        (Pos z ∨ Neg z ∨ z = 0) ∧
          ¬ (Pos z ∧ Neg z) ∧ ¬ (Pos z ∧ z = 0) ∧ ¬ (Neg z ∧ z = 0)) ∧
      (∀ z : ℂ, Pos z → Neg (-z)) ∧
      (∀ z : ℂ, Neg z → Pos (-z)) ∧
      (∀ z w : ℂ, Pos z → Pos w → Pos (z + w)) ∧
      (∀ z w : ℂ, Pos z → Pos w → Pos (z * w)) := by
  intro hExists
  rcases hExists with ⟨Pos, Neg, hPartition, hPosToNeg, hNegToPos, hAddPos, hMulPos⟩
  have hTrichotomy : ∀ z : ℂ, Pos z ∨ Neg z ∨ z = 0 := by
    intro z
    exact (hPartition z).1
  have hPosNegExclusive : ∀ z : ℂ, ¬ (Pos z ∧ Neg z) := by
    intro z
    exact (hPartition z).2.1
  have hPosNegOne : Pos (-(1 : ℂ)) :=
    pos_neg_one_of_trichotomy Pos Neg hTrichotomy hNegToPos hMulPos
  exact false_of_pos_neg_one
    Pos Neg hPosNegExclusive hPosToNeg hMulPos hPosNegOne

/-- No linear order on the complex numbers is compatible with their usual field operations
as a strict ordered ring. The square of the nonzero imaginary unit would force
`-1` to be positive. -/
theorem not_exists_linearOrder_strictOrderedRing :
    ¬ ∃ o : LinearOrder ℂ, @IsStrictOrderedRing ℂ inferInstance o.toPartialOrder := by
  rintro ⟨o, ho⟩
  -- Local instance justification (noncanonical choice): The existential witness supplies the hypothetical linear order for the comparisons and ordered-ring lemmas below.
  letI : LinearOrder ℂ := o
  -- Local instance justification (proof-local temporary data): The witness supplies strict ordered ring compatibility for its own order, required by square positivity and positivity of one.
  letI : IsStrictOrderedRing ℂ := ho
  have hpos : (0 : ℂ) < -1 :=
    Complex.I_sq ▸ sq_pos_of_ne_zero Complex.I_ne_zero
  have hneg : (-1 : ℂ) < 0 := neg_lt_zero.mpr zero_lt_one
  exact lt_asymm hneg hpos

end Complex
