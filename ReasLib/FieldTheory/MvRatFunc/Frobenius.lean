/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.MvPolynomial.Expand
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Finiteness.Defs
public import ReasLib.FieldTheory.MvRatFunc.Basic

/-!
# Rational functions over a Frobenius-image subfield

Power substitution embeds the prime-field rational function field into itself.
Partial derivatives over its image are defined by the quotient rule.
-/

public section

noncomputable section

namespace MvRatFunc.Frobenius

/-- The rational function field in `n` variables over `ZMod p`. -/
abbrev functionField (n p : ℕ) [Fact p.Prime] : Type :=
  MvRatFunc (Fin n) (ZMod p)

/-- The fraction-field endomorphism induced by substitution of each variable by its
`p`th power. -/
def expandFraction (n p : ℕ) [Fact p.Prime] :
    functionField n p →+* functionField n p :=
  let substitution :=
    (MvPolynomial.expand p :
      MvPolynomial (Fin n) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin n) (ZMod p)).toRingHom
  IsLocalization.map (functionField n p) substitution
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective substitution
      (MvPolynomial.expand_injective (Nat.Prime.pos Fact.out)))

/-- The image subfield of power substitution on the rational function field. -/
@[expose]
def baseSubfield (n p : ℕ) [Fact p.Prime] : Subfield (functionField n p) :=
  (expandFraction n p).fieldRange

/-- The field of rational functions in the `p`th powers of the variables. -/
abbrev baseField (n p : ℕ) [Fact p.Prime] : Type := baseSubfield n p

/-- A coordinate of the rational function field over the prime field. -/
@[expose]
def coordinate (n p : ℕ) [Fact p.Prime] (index : Fin n) : functionField n p :=
  algebraMap (MvPolynomial (Fin n) (ZMod p)) (functionField n p) (MvPolynomial.X index)

/-- The image of a coordinate under power substitution, viewed in the image subfield. -/
@[expose]
def baseCoordinate (n p : ℕ) [Fact p.Prime] (index : Fin n) : baseField n p :=
  (expandFraction n p).rangeRestrictField (coordinate n p index)

/-- The quotient-rule expression for the partial derivative of a rational function,
computed from a chosen polynomial numerator and denominator. -/
private def pderivValue (n p : ℕ) [Fact p.Prime] (index : Fin n)
    (value : functionField n p) : functionField n p :=
  let numerator := (IsFractionRing.div_surjective (MvPolynomial (Fin n) (ZMod p)) value).choose
  let denominator :=
    (IsFractionRing.div_surjective (MvPolynomial (Fin n) (ZMod p)) value).choose_spec.choose
  (algebraMap (MvPolynomial (Fin n) (ZMod p)) (functionField n p)
      (MvPolynomial.pderiv index numerator) *
      algebraMap (MvPolynomial (Fin n) (ZMod p)) (functionField n p) denominator -
    algebraMap (MvPolynomial (Fin n) (ZMod p)) (functionField n p) numerator *
      algebraMap (MvPolynomial (Fin n) (ZMod p)) (functionField n p)
        (MvPolynomial.pderiv index denominator)) /
    algebraMap (MvPolynomial (Fin n) (ZMod p)) (functionField n p) denominator ^ 2

end MvRatFunc.Frobenius
