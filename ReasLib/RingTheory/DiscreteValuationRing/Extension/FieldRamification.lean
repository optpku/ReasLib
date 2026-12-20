/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.RingTheory.DiscreteValuationRing.Extension.Basic
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import ReasLib.RingTheory.LocalRing.ResidueField.Map
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Field-extension ramification over a DVR

This leaf owns the field-model version of the unramified predicate used by the Kummer
ramification alternatives.  The fraction field is an explicit parameter, so the API works for
any field model equipped with `IsFractionRing`, rather than forcing `FractionRing A` into every
downstream statement.

@stack 09E9
-/

universe u v w

open Ideal IsLocalRing

namespace DVR.Field

/-- A natural number is prime to every prime characteristic carried by a field. -/
@[stacks 09E9 "prime to the characteristic of a field"]
def PrimeToChar (κ : Type u) [Field κ] (n : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [CharP κ p], Nat.Coprime n p

namespace PrimeToChar

-- Proof strategy: unfold `PrimeToChar`, introduce the characteristic prime, and use
-- `Nat.coprime_one_left`.

-- Proof strategy: unfold `PrimeToChar`, specialize `hm` and `hn` at the same characteristic
-- prime, and combine them with the multiplicative closure lemmas for `Nat.Coprime`.

end PrimeToChar

/-- A natural number is prime to the residue characteristic of a local ring when it is coprime to
every prime characteristic carried by its residue field. -/
@[stacks 09E9 "prime to the residue characteristic"]
def PrimeToResidueChar (A : Type u) [CommRing A] [IsLocalRing A] (n : ℕ) : Prop :=
  PrimeToChar (ResidueField A) n

namespace PrimeToResidueChar

-- Proof strategy: unfold `PrimeToResidueChar` and apply `PrimeToChar.one` to `ResidueField A`.

-- Proof strategy: unfold `PrimeToResidueChar` and apply `PrimeToChar.mul hm hn`.

end PrimeToResidueChar

/-- A field extension is unramified over a DVR when every maximal normalization branch has
separable residue field and ramification index one. -/
@[stacks 09E9 "unramified field extension over a DVR"]
class IsUnramified
    (A : Type u) (K : Type v) (L : Type w)
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L] : Prop where
  /-- Residue fields on maximal branches are separable. -/
  residueField_separable (P : Ideal (integralClosure A L)) [P.IsMaximal]
      [P.LiesOver (maximalIdeal A)] :
      @Algebra.IsSeparable (Ideal.ResidueField (maximalIdeal A)) (Ideal.ResidueField P)
        _ _ (Ideal.ResidueField.algebraOfLiesOver (maximalIdeal A) P)
  /-- Every maximal branch has ramification index one. -/
  ramificationIdx_eq_one (P : Ideal (integralClosure A L)) [P.IsMaximal]
      [P.LiesOver (maximalIdeal A)] :
      P.ramificationIdx A = 1

/-- A field extension is tamely ramified over a DVR when each maximal normalization branch has
separable residue field and ramification index prime to the residue characteristic. -/
@[stacks 09E9 "tamely ramified field extension over a DVR"]
class IsTamelyRamified
    (A : Type u) (K : Type v) (L : Type w)
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L] : Prop where
  /-- Residue fields on maximal branches are separable. -/
  residueField_separable (P : Ideal (integralClosure A L)) [P.IsMaximal]
      [P.LiesOver (maximalIdeal A)] :
      @Algebra.IsSeparable (Ideal.ResidueField (maximalIdeal A)) (Ideal.ResidueField P)
        _ _ (Ideal.ResidueField.algebraOfLiesOver (maximalIdeal A) P)
  /-- Every branch ramification index is prime to the residue characteristic. -/
  ramificationIdx_coprime (q : ℕ) [Fact q.Prime]
      [CharP (Ideal.ResidueField (maximalIdeal A)) q]
      (P : Ideal (integralClosure A L)) [P.IsMaximal]
      [P.LiesOver (maximalIdeal A)] :
      Nat.Coprime (P.ramificationIdx A) q

namespace IsUnramified

variable {A : Type u} {K : Type v} {L : Type w}
variable [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable [Field K] [Algebra A K] [IsFractionRing A K]
variable [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L]

-- Proof strategy: project `IsUnramified.residueField_separable` from `h` at the selected branch.

-- Proof strategy: project `IsUnramified.ramificationIdx_eq_one` from `h` at `P`.

-- Proof strategy: pair `h.residueField_separable_of` and `h.ramificationIdx_eq_one_of`, keeping
-- the branch and its class instances explicit in each component.

-- Proof strategy: use `IsUnramified.spec` forward; backward, construct `IsUnramified` by assigning
-- the two universally quantified hypotheses to its two class fields.

end IsUnramified

section CanonicalBridge

variable {A : Type u} {K : Type v} {L : Type w}
variable [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable [Field K] [Algebra A K] [IsFractionRing A K]
variable [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
variable [FiniteDimensional K L] [Algebra.IsSeparable K L]

-- Proof strategy: apply `Algebra.isUnramifiedAt_iff_map_eq`; obtain residue separability from
-- `h.residueField_separable_of P`, and turn `h.ramificationIdx_eq_one_of P` into the localized
-- maximal-ideal equality using the ramification-index-one criterion for a Dedekind branch.

-- Proof strategy: use `IsUnramified.isUnramifiedAt` forward; backward, apply
-- `Algebra.isUnramifiedAt_iff_map_eq` at every branch and reconstruct the separability and
-- ramification-index-one fields through the residue-map and ideal-power comparison theorems.

end CanonicalBridge

namespace IsTamelyRamified

variable {A : Type u} {K : Type v} {L : Type w}
variable [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable [Field K] [Algebra A K] [IsFractionRing A K]
variable [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L]

-- Proof strategy: project `IsTamelyRamified.residueField_separable` from `h` at `P`.

-- Proof strategy: project `IsTamelyRamified.ramificationIdx_coprime` from `h`, specializing its
-- characteristic-prime parameters and branch to `q` and `P`.

/- The bundled predicate is the reusable form of the branchwise prime-to-characteristic clause. -/

-- Proof strategy: unfold `PrimeToChar`, introduce an arbitrary characteristic prime, and apply
-- `h.ramificationIdx_coprime_of` at that prime and `P`.

-- Proof strategy: unfold `PrimeToResidueChar`; the result is exactly `h.index_primeToChar P` after
-- identifying the local residue field with `Ideal.ResidueField (maximalIdeal A)`.

-- Proof strategy: pair `h.residueField_separable_of` with `h.index_primeToChar` at every maximal
-- branch above the base maximal ideal.

-- Proof strategy: use `IsTamelyRamified.spec` forward; backward, construct the class from the
-- residue-separability family and specialize the `PrimeToChar` family to each characteristic
-- prime for `ramificationIdx_coprime`.

end IsTamelyRamified

section

variable {A : Type u} {K : Type v} {L : Type w}
variable [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable [Field K] [Algebra A K] [IsFractionRing A K]
variable [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L]

-- Proof strategy: construct `IsTamelyRamified`; reuse the unramified residue-field projection,
-- rewrite every branch index to `1`, and discharge coprimality with `Nat.coprime_one_left`.

end

-- Proof strategy: identify `integralClosure A (FractionRing A)` with `A` using integrally closedness
-- of a DVR; each branch is the base maximal ideal, so the residue map is the identity and its
-- ramification index is `1`.

end DVR.Field
