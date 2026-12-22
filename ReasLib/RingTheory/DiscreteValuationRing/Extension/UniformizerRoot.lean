/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Data.List.TFAE
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.FieldRamification
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.Ramification
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.TotalRamification
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Extensions obtained by adjoining a root of a uniformizer

This leaf owns the concrete polynomial, quotient ring, fraction-field model,
and distinguished root used to adjoin an `n`th root of a DVR uniformizer.
The arithmetic declarations expose the integral-closure, ramification, and
intermediate-field properties of that model.

@stack 09EV
@stack 0EXW
-/

@[expose] public section

open Polynomial Ideal IsLocalRing Algebra
open IsExtensionOfDiscreteValuationRings
open scoped IntermediateField

universe u v

noncomputable section

namespace DVR.UniformizerRoot

section Model

variable {A : Type u} [CommRing A]

/-- The polynomial `X ^ n - C π` defining the root ring. -/
@[stacks 09EV "uniformizer-root polynomial"]
abbrev polynomial (π : A) (n : ℕ) : A[X] := X ^ n - C π

/-- The explicit quotient ring `A[π^(1/n)]`. -/
@[stacks 09EV "uniformizer-root extension ring"]
abbrev RootRing (π : A) (n : ℕ) : Type u := AdjoinRoot (polynomial π n)

/-- The defining polynomial after base change to `FractionRing A`. -/
@[stacks 09EV "uniformizer-root fraction polynomial"]
abbrev fractionPolynomial (π : A) (n : ℕ) : (FractionRing A)[X] :=
  (polynomial π n).map (algebraMap A (FractionRing A))

/-- The canonical fraction-field extension containing the distinguished root. -/
@[stacks 09EV "uniformizer-root field extension"]
abbrev RootExtension (π : A) (n : ℕ) : Type u :=
  AdjoinRoot (fractionPolynomial π n)

/-- The distinguished root in the fraction-field extension. -/
@[stacks 09EV "distinguished uniformizer root"]
abbrev root (π : A) (n : ℕ) : RootExtension π n :=
  AdjoinRoot.root (fractionPolynomial π n)

/-- The canonical fraction-field algebra on the root extension. -/
@[stacks 09EV "uniformizer-root fraction-field algebra"]
instance fractionAlgebra {π : A} {n : ℕ} :
    Algebra (FractionRing A) (RootExtension π n) :=
  AdjoinRoot.instAlgebra (fractionPolynomial π n)

/-- The base-ring algebra induced through `FractionRing A`. -/
@[stacks 09EV "uniformizer-root base algebra"]
instance baseAlgebra {π : A} {n : ℕ} : Algebra A (RootExtension π n) :=
  Algebra.compHom (RootExtension π n) (algebraMap A (FractionRing A))

-- Proof strategy: specialize `AdjoinRoot.isRoot_root` to `fractionPolynomial π n`, then unfold
-- `root`, `fractionPolynomial`, and `polynomial`; evaluation of `X ^ n - C π` gives exactly the
-- displayed power equation after simplifying the two algebra maps.

-- Proof strategy: use `IsScalarTower.of_algebraMap_eq'`; `baseAlgebra` was defined by
-- `Algebra.compHom`, so the required equality of algebra maps is definitional after extensionality.

/-- The explicit root ring acts on the fraction-field root extension. -/
@[stacks 09EV "root-ring algebra on the root extension"]
instance rootRingAlgebra {π : A} {n : ℕ} :
    Algebra (RootRing π n) (RootExtension π n) :=
  (AdjoinRoot.map (algebraMap A (FractionRing A)) (polynomial π n)
    (fractionPolynomial π n) dvd_rfl).toAlgebra

-- Proof strategy: apply `IsScalarTower.of_algebraMap_eq'` and use the commutation formula for
-- `AdjoinRoot.map`; on coefficients the composite is `algebraMap A (FractionRing A)` and on the
-- distinguished root both sides are `AdjoinRoot.root (fractionPolynomial π n)`.

end Model

set_option quotPrecheck false in
scoped[UniformizerRoot] notation3:max "A[" π "^(1/" n ")]" =>
  DVR.UniformizerRoot.RootRing π n

set_option quotPrecheck false in
scoped[UniformizerRoot] notation3:max "K[" π "^(1/" n ")]" =>
  DVR.UniformizerRoot.RootExtension π n

set_option quotPrecheck false in
scoped[UniformizerRoot] notation3:max "root[" π "^(1/" n ")]" =>
  DVR.UniformizerRoot.root π n

open scoped _root_.DVR.UniformizerRoot

section DVR

variable {A : Type u} [CommRing A]

-- Proof strategy: show `polynomial π n = X ^ n - C π` is Eisenstein at `maximalIdeal A`.
-- Irreducibility of `π` in a DVR identifies its principal ideal with the maximal ideal, so the
-- constant coefficient lies in the maximal ideal but not its square; all other lower coefficients
-- vanish and the leading coefficient is one.  Apply `Polynomial.irreducible_of_eisenstein_criterion`
-- and transport the result to the mapped polynomial over `FractionRing A`.

-- Proof strategy: construct the `Fact` with `fractionPolynomial_irreducible Fact.out
-- (NeZero.ne n)`.

-- Proof strategy: install the irreducibility fact from `hπ` and `hn.ne'`, use the canonical
-- `AdjoinRoot.powerBasis`, and rewrite its dimension as the natDegree of
-- `fractionPolynomial π n`.  Monicity and `2 ≤ n` reduce that natDegree to `n`.

-- Proof strategy: use the finite spanning family `1, root, ..., root^(n-1)` supplied by the monic
-- `AdjoinRoot` power basis; `NeZero n` guarantees the defining polynomial has positive degree.

-- Proof strategy: map `RootRing π n` to `RootExtension π n` with `AdjoinRoot.map`.  The mapped
-- defining polynomial is irreducible, hence its quotient is a field; injectivity of the coefficient
-- map and the quotient normal forms make the induced map injective.  Pull the no-zero-divisors and
-- nontrivial structures back along this embedding.

-- Proof strategy: use the power basis `1, root, ..., root^(n-1)` and the Eisenstein property of
-- `X^n - π`.  The quotient ring is integral over `A`; conversely, for an element of the root field
-- integral over `A`, compare the valuations of its power-basis coefficients.  A negative minimal
-- coefficient valuation would make the integral equation's term of least valuation unique,
-- contradiction.  Thus every coefficient lies in the DVR `A`, so the element lies in `RootRing`.

-- Proof strategy: use the explicit `AdjoinRoot.map` as the algebra map.  Its injectivity follows
-- from the two irreducibility facts.  Write an element of the fraction-field AdjoinRoot in its
-- power-basis normal form and clear the finitely many denominators of its `FractionRing A`
-- coefficients; the common denominator comes from a non-zero-divisor of `RootRing`, proving the
-- localization surjectivity condition.

-- Proof strategy: apply `rootRing_isFractionRing` with `Fact.out` and `NeZero.pos n`.

-- Proof strategy: use `root_pow` and the Eisenstein normal form to show that the root ring is local
-- with maximal ideal generated by the distinguished root.  The coefficient-valuation argument
-- makes every nonzero ideal a power of this principal maximal ideal; combine this PID property,
-- the domain instance, and nonfieldness in `IsDiscreteValuationRing.TFAE`.

-- Proof strategy: invoke the canonical `rootRingIsDVR` instance; `hπ` and `hn` provide the same
-- irreducibility and nonzero-exponent facts explicitly for the source-facing theorem.

-- Proof strategy: injectivity is the coefficient-map part of `rootRingIsDomain`.  Identify the
-- target maximal ideal with the span of the distinguished root and use `root_pow` plus the source
-- maximal ideal generated by `π` to show that the algebra map is local.  Package these as the two
-- fields of `IsExtensionOfDiscreteValuationRings`.

-- Proof strategy: identify `maximalIdeal A` with `Ideal.span {π}` and the target maximal ideal with
-- the span of the distinguished root.  The equation `root_pow` then gives
-- `map (maximalIdeal A) = maximalIdeal (RootRing π n) ^ n`; apply
-- `IsExtensionOfDiscreteValuationRings.ramificationIndex_eq_of_map_maximalIdeal_eq_pow`.

-- Proof strategy: transport `rootRing_isIntegralClosure` to identify the integral closure with the
-- explicit local root ring, giving the unique branch.  Modulo its root-generated maximal ideal the
-- distinguished root vanishes and only the constant coefficient remains, so the residue-field map
-- is the base DVR residue map and is bijective.  Package branch uniqueness and this bijection in
-- `DVR.Field.IsTotallyRamified` for the supplied compatible scalar structures.

-- Proof strategy: use `isTotallyRamified` to obtain the unique branch and a residue-field
-- equivalence, hence residue separability.  Rewrite its ramification index with
-- `ramificationIndex_eq`; `hprime` is exactly the required coprimality with every residue
-- characteristic.  Assemble the two fields of `DVR.Field.IsTamelyRamified`.

-- Proof strategy: attach to `S` the ramification index `d` of its integral closure over `A`.
-- Tower multiplicativity and total ramification give `d ∣ n`; tameness rules out defect and
-- inseparable residue contributions.  Compare the valuation of `root^(n/d)` with the value group
-- of `S` to prove it lies in `S`, then compare the finite degrees of `S` and the simple field it
-- generates.  Equality of degrees upgrades the inclusion to the stated intermediate-field equality.

end DVR

section TameCriterion

/-- An unramified field extension after adjoining an `e`th root of a chosen uniformizer.

The witnesses retain the finite separable extension over the fraction field of the explicit
root ring and the embedding of the original fraction-field extension. -/
@[stacks 0EXW "unramified uniformizer-root cover"]
def HasUnramifiedCover
    (A : Type u) [CommRing A] [IsDomain A]
    (L : Type v) [Field L] [Algebra (FractionRing A) L]
    (π : A) (e : ℕ) : Prop :=
  let B := RootRing π e
  let K1 := FractionRing B
  ∃ (_ : IsDomain B) (_ : IsDiscreteValuationRing B)
    (L' : Type (max u v)) (_ : Field L') (_ : Algebra B L') (_ : Algebra K1 L')
    (_ : IsScalarTower B K1 L') (_ : FiniteDimensional K1 L')
    (_ : Algebra.IsSeparable K1 L') (_ : Algebra (FractionRing A) K1)
    (_ : Algebra (FractionRing A) L') (_ : IsScalarTower (FractionRing A) K1 L')
    (_ : Algebra L L') (_ : IsScalarTower (FractionRing A) L L'),
    DVR.Field.IsUnramified B K1 L'

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable {L : Type v} [Field L] [Algebra A L] [Algebra (FractionRing A) L]
variable [IsScalarTower A (FractionRing A) L]
variable [FiniteDimensional (FractionRing A) L]
variable [Algebra.IsSeparable (FractionRing A) L]

-- Proof strategy: prove the three TFAE links cyclically.  From tameness, take `e0` to be the common
-- prime-to-characteristic ramification index and form a finite separable common overfield with the
-- corresponding uniformizer-root extension; multiplicativity cancels the ramification index, so
-- the upper extension is unramified.  Repeating the construction after a prime-to-characteristic
-- multiple `d` proves the uniform clause.  Specializing that clause at `d = 1` gives a single
-- cover.  Conversely, combine tameness of the uniformizer-root extension with unramifiedness of the
-- cover and descend the branchwise residue/index conditions to recover tameness of `L`.

end TameCriterion

end DVR.UniformizerRoot
