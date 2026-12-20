/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Kummer--Artin--Schreier quotient polynomials

For a prime cyclotomic root `ζ`, the change of variables `Y = 1 + (1 - ζ) X` produces a
normalized quotient polynomial.  The data and its functorial properties are kept separate from
the cancellation needed for the exact addition formula: over a ring with zero divisors the
multiplied formula is the canonical unconditional statement.

@stack 09F2
@stack 09F3
-/

open scoped BigOperators
open Polynomial

universe u v

namespace KummerArtinSchreier

section Law

variable {A : Type u} [Add A] [Mul A]

/-- The scaled multiplicative law `x + y + w * x * y`. -/
@[stacks 09F2 "scaled multiplicative law"]
def mulLaw (w x y : A) : A :=
  x + y + w * x * y

end Law

section Semiring

variable {A : Type u} [Semiring A]

/-- The partial geometric sum `1 + ζ + ... + ζ ^ (j - 1)`. -/
@[stacks 09F2 "partial sums for the one-sub quotient polynomial"]
def partialSum (ζ : A) (j : ℕ) : A :=
  ∑ m ∈ Finset.range j, ζ ^ m

-- Proof strategy: unfold `partialSum`; both `Finset.range 0` and its sum are empty.

-- Proof strategy: unfold `partialSum` and apply `Finset.sum_range_succ`.

-- Proof strategy: split `Finset.range (i + j)` at `i`, reindex the tail by `m ↦ i + m`, and use
-- `pow_add` before factoring out `ζ ^ i`.

-- Proof strategy: unfold `partialSum`, commute `f` with the finite sum, and rewrite each power by
-- `map_pow`.

end Semiring

section CommSemiring

variable {A : Type u} [CommSemiring A]

/-- The canonical product whose roots are the negatives of the partial sums of powers of `ζ`. -/
@[stacks 09F2 "canonical one-sub quotient polynomial"]
noncomputable def polynomial (p : ℕ) (ζ : A) : A[X] :=
  ∏ j ∈ Finset.range p, (X + C (partialSum ζ j))

-- Proof strategy: unfold `mulLaw` and normalize with commutative semiring distributivity.

-- Proof strategy: unfold `polynomial`, map the finite product and each translated linear factor,
-- and use `map_partialSum`.

-- Proof strategy: unfold `polynomial`; the indexed product over `Finset.range 0` is empty.

-- Proof strategy: unfold `polynomial` and apply `Finset.prod_range_succ`.

-- Proof strategy: each factor `X + C (partialSum ζ j)` is monic; apply monicity of finite
-- products.

-- Proof strategy: use `polynomial_monic` to add natDegrees through the product; every translated
-- linear factor has natDegree one, so the range product has degree `p`.

end CommSemiring

section Ring

variable {A : Type u} [Ring A]

-- Proof strategy: unfold `partialSum` and use the finite geometric-series telescoping identity;
-- alternatively induct on `j` with `partialSum_succ` and `pow_succ`.

-- Proof strategy: rewrite with `one_sub_mul_partialSum` and simplify the double subtraction.

/-- The coefficient of the correction to `X ^ p - X` in degree `i`. -/
@[stacks 09F2 "canonical correction coefficient"]
noncomputable def correctionCoeff (p : ℕ) (P : A[X]) (i : ℕ) : A :=
  (P - (X ^ p - X)).coeff i

end Ring

section CommRing

variable {A : Type u} [CommRing A]

/-- A polynomial has the normalized source shape when its only corrections to `X ^ p - X`
occur in the interior degrees and those corrections lie in `(1 - ζ)`. -/
@[stacks 09F2 "normalized shape of the one-sub quotient polynomial"]
def HasShape (p : ℕ) (ζ : A) (P : A[X]) : Prop :=
  (∀ i, 0 < i → i < p →
      correctionCoeff p P i ∈ Ideal.span ({1 - ζ} : Set A)) ∧
    P = X ^ p - X +
      ∑ i ∈ Finset.Icc 1 (p - 1), C (correctionCoeff p P i) * X ^ i

/-- The quotient identity obtained from the substitution `Y = 1 + (1 - ζ) X`. -/
@[stacks 09F2 "one-sub quotient identity"]
def HasQuotientIdentity (p : ℕ) (ζ : A) (P : A[X]) : Prop :=
  C ((1 - ζ) ^ p) * P = (C (1 : A) + C (1 - ζ) * X) ^ p - 1

/-- A normalized quotient polynomial attached to the distinguished element `1 - ζ`. -/
@[stacks 09F2 "one-sub quotient polynomial"]
def IsQuotient (p : ℕ) (ζ : A) (P : A[X]) : Prop :=
  HasShape p ζ P ∧ HasQuotientIdentity p ζ P

-- Proof strategy: unfold the product defining `polynomial`; the factor indexed by `j` belongs to
-- `Finset.range p` by `hj` and evaluates to zero.

-- Proof strategy: unfold `IsRoot` and apply `eval_polynomial_neg_partialSum ζ hj`.

end CommRing

namespace HasShape

variable {A : Type u} [CommRing A] {p : ℕ} {ζ : A} {P : A[X]}

-- Proof strategy: project the first component of `hP` and specialize it to `i`, `hi`, and `hip`.

-- Proof strategy: project the displayed equality from the second component of `hP`.

-- Proof strategy: map `hP.eq` coefficientwise, use `map_sub`, `map_X`, `map_C`, and finite-sum
-- compatibility, and identify mapped correction coefficients.  Map the principal-ideal witnesses
-- from `hP.correctionCoeff_mem` to prove the interior membership clauses.

end HasShape

namespace HasQuotientIdentity

variable {A : Type u} [CommRing A] {p : ℕ} {ζ : A} {P : A[X]}

-- Proof strategy: unfold `HasQuotientIdentity`; this is its defining equality.

-- Proof strategy: map `hP.eq` through `Polynomial.map f` and normalize `map_C`, `map_X`, powers,
-- subtraction, and multiplication.

-- Proof strategy: prove the same quotient identity for the explicit product `polynomial p ζ`
-- using the prime cyclotomic relation.  Subtract the two identities and cancel
-- `C ((1 - ζ) ^ p)`, which is regular in `A[X]` by `h_regular`, to obtain equality.

-- Proof strategy: evaluate `hP.eq` at `mulLaw (algebraMap A B (1 - ζ)) x y`, rewrite
-- `one_add_mulLaw`, and expand the resulting product.  Substitute the two evaluations of
-- `hP.eq` at `x` and `y`, then normalize without cancelling the common scalar factor.

-- Proof strategy: first prove the corresponding polynomial identity universally over `A`, using
-- `addFormula_mul` and cancellation by the regular element `(1 - ζ) ^ p` in the source ring.
-- Base-change that identity to `B` and evaluate at `x` and `y`; do not assume that regularity is
-- preserved by the arbitrary algebra map `A →+* B`.

end HasQuotientIdentity

namespace IsQuotient

variable {A : Type u} [CommRing A] {p : ℕ} {ζ : A} {P : A[X]}

-- Proof strategy: unfold `IsQuotient` and project its first component.

-- Proof strategy: unfold `IsQuotient` and project its second component.

-- Proof strategy: apply `hP.hasShape.correctionCoeff_mem hi hip`.

-- Proof strategy: apply `hP.hasQuotientIdentity.eq`.

-- Proof strategy: apply `hP.hasShape.eq`.

-- Proof strategy: choose `a := correctionCoeff p P` and use `hP.shape_eq`.

-- Proof strategy: choose `a := correctionCoeff p P`; combine `hP.correctionCoeff_mem`,
-- `hP.shape_eq`, and `hP.quotient_eq`.

-- Proof strategy: evaluate `hP.shape_eq` at `z`, commute `aeval` with the finite sum, and simplify
-- `aeval z (X ^ p - X)`, `aeval z (C a * X ^ i)`, and the final subtraction.

-- Proof strategy: unfold `IsQuotient` and combine `hP.hasShape.map f` with
-- `hP.hasQuotientIdentity.map f`.

end IsQuotient

section Canonical

variable {A : Type u} [CommRing A] {p : ℕ} {ζ : A}

-- Proof strategy: use `map_polynomial`; in the quotient, `ζ = 1`, so every partial sum maps to the
-- corresponding natural number.  Rewrite the product as `∏ j < p, (X + C j)` and apply the
-- prime-characteristic identity `∏ j : ZMod p, (X - C j) = X ^ p - X`, transporting indices and
-- signs as needed.

-- Proof strategy: take the degree-`i` coefficient of `map_polynomial_quotient_eq hζ`.  Rewrite
-- coefficients of a mapped polynomial through the quotient map; the coefficient of
-- `X ^ p - X` vanishes for `0 < i < p`, so the correction coefficient lies in the quotient-map
-- kernel, namely `Ideal.span ({1 - ζ} : Set A)`.

end Canonical

namespace IsQuotient

variable {A : Type u} [CommRing A] {p : ℕ} {ζ : A} {P : A[X]}

-- Proof strategy: apply `hP.hasQuotientIdentity.eq_polynomial hζ h_regular`.

-- Proof strategy: in a domain, primitivity and primality give `ζ ≠ 1`, hence `1 - ζ ≠ 0` and
-- `IsRegular (1 - ζ)`.  Apply `hP.hasQuotientIdentity.addFormula_of_isRegular` with that regularity
-- witness.

end IsQuotient

section Existence

variable {A : Type u} [CommRing A] {p : ℕ} [Fact p.Prime] {ζ : A}

-- Proof strategy: prove `HasShape` using `correctionCoeff_polynomial_mem hζ` and the coefficientwise
-- reconstruction of the monic degree-`p` polynomial.  Prove `HasQuotientIdentity` by multiplying
-- the explicit product by `C ((1 - ζ) ^ p)`, applying `one_sub_mul_partialSum_eq_pow` factorwise,
-- and using the prime cyclotomic relation to identify the product with the binomial difference.

-- Proof strategy: expand the explicit product at the three arguments and use `partialSum_add`
-- together with `one_add_mulLaw` to match factors under the cyclic index translation.  This direct
-- canonical-polynomial proof works after arbitrary base change and does not cancel `1 - ζ` in `B`.

-- Proof strategy: choose `P := polynomial p ζ` and apply `polynomial_spec hζ`.

-- Proof strategy: use the factorization of `X ^ p - 1` into prime cyclotomic factors and
-- `hζ.pow_eq_one`.  Primitivity rules out every proper-order factor; cancel the regular factor
-- arising from `1 - ζ` to isolate `cyclotomic p A` at `ζ`.

-- Proof strategy: derive `ζ ≠ 1` from primitivity and primality, hence regularity of `1 - ζ` in the
-- domain.  Apply `isRoot_of_isPrimitiveRoot hζ`, then `exists_of_isRoot`.

-- Proof strategy: obtain the cyclotomic root relation exactly as in `exists_of_isPrimitiveRoot`
-- and apply the canonical `addFormula` theorem.

end Existence

section RootPresentationAPI

universe uA uK uL

variable {A : Type uA} [CommRing A]
variable {K : Type uK} [Field K] [Algebra A K]
variable {L : Type uL} [Field L] [Algebra K L]
variable {p : ℕ}

/-- A Kummer--Artin--Schreier root equation over a coefficient ring `A`, an intermediate field `K`,
and an ambient field `L`.  The generator condition is deliberately separate so the equation can be
reused for subextensions and for later adjoining arguments. -/
@[stacks 09F3 "Kummer root equation presentation"]
structure RootEquation
    (A : Type uA) [CommRing A]
    (K : Type uK) [Field K] [Algebra A K]
    (L : Type uL) [Field L] [Algebra K L]
    (p : ℕ) where
  /-- The distinguished primitive `p`th root of unity in the coefficient ring. -/
  ζ : A
  /-- The quotient polynomial attached to `ζ`. -/
  P : A[X]
  /-- The right-hand side of the root equation in the intermediate field. -/
  ξ : K
  /-- The chosen root in the ambient field. -/
  z : L
  /-- The distinguished element is a primitive `p`th root of unity. -/
  isPrimitiveRoot : IsPrimitiveRoot ζ p
  /-- The polynomial has the canonical one-sub quotient shape. -/
  isQuotient : IsQuotient p ζ P
  /-- The chosen root satisfies `P(z) = ξ` after base change to `L`. -/
  eval_eq : aeval z (P.map (algebraMap A K)) = algebraMap K L ξ

/-- A Kummer--Artin--Schreier root presentation whose chosen root generates the ambient field. -/
@[stacks 09F3 "Kummer root presentation with a generator"]
structure RootPresentation
    (A : Type uA) [CommRing A]
    (K : Type uK) [Field K] [Algebra A K]
    (L : Type uL) [Field L] [Algebra K L]
    (p : ℕ) extends RootEquation A K L p where
  /-- The chosen root generates the ambient extension over `K`. -/
  adjoin_eq_top : Algebra.adjoin K ({toRootEquation.z} : Set L) = ⊤

namespace RootEquation

-- Proof strategy: return the structure field `h.isQuotient`.

-- Proof strategy: return the structure field `h.eval_eq`.

end RootEquation

namespace RootPresentation

/-- The underlying root equation of a generating presentation. -/
@[stacks 09F3 "underlying Kummer root equation"]
abbrev equation (h : RootPresentation A K L p) : RootEquation A K L p := h.toRootEquation

/-- Package a root equation together with the assertion that its chosen root generates the ambient
field.  This is the canonical constructor used by source-facing lemmas that start from separate
polynomial, evaluation, and generation hypotheses. -/
@[stacks 09F3 "root presentation from an equation and generation"]
def ofEquation (h : RootEquation A K L p)
    (hgen : Algebra.adjoin K ({h.z} : Set L) = ⊤) : RootPresentation A K L p :=
  { h with adjoin_eq_top := hgen }

-- Proof strategy: apply `RootEquation.quotient h.toRootEquation`.

-- Proof strategy: apply `RootEquation.eval h.toRootEquation`.

-- Proof strategy: return the structure field `h.adjoin_eq_top`.

end RootPresentation

end RootPresentationAPI

end KummerArtinSchreier
