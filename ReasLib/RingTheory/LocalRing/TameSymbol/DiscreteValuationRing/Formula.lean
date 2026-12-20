/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

@[expose] public section

/-!
# The tame symbol of a discrete valuation ring

This module constructs the usual tame symbol on the units of an arbitrary fraction field of a
discrete valuation ring. Its value is obtained by reducing the signed valuation-zero ratio in the
residue field.
-/

noncomputable section

open IsDedekindDomain
open scoped nonZeroDivisors WithZero

universe u v

namespace DVR.TameSymbol

variable (A : Type u) (K : Type v) [CommRing A] [IsDomain A]
  [IsDiscreteValuationRing A] [Field K] [Algebra A K] [IsFractionRing A K]

/-- The additive order attached to the maximal-ideal valuation of a discrete valuation ring. -/
noncomputable def ord (x : Kˣ) : ℤ :=
  -WithZero.log (((IsDiscreteValuationRing.maximalIdeal A).valuation K) (x : K))

/-- The algebra map sends nonzerodivisors of `A` canonically to units of `K`. -/
noncomputable def mapNonzero : A⁰ →* Kˣ :=
  (nonZeroDivisorsEquivUnits : K⁰ ≃* Kˣ).toMonoidHom.comp <|
    ((algebraMap A K).toMonoidHom.domRestrict A⁰).codRestrict K⁰ fun a ↦
      map_mem_nonZeroDivisors (algebraMap A K) (IsFractionRing.injective A K) a.property

/-- The signed valuation-zero ratio whose residue is the tame symbol. -/
def signedRatio (x y : Kˣ) : Kˣ :=
  (-1 : Kˣ) ^ (ord A K x * ord A K y) * x ^ ord A K y / y ^ ord A K x

/-- The canonical equivalence from the DVR to its maximal-ideal valuation subring. -/
noncomputable def valuationSubringEquiv :
    A ≃+* ((IsDiscreteValuationRing.maximalIdeal A).valuation K).valuationSubring :=
  IsDiscreteValuationRing.equivValuationSubring

/-- Reduction from the unit group of the maximal-ideal valuation subring to the residue-field
units of `A`. -/
noncomputable def residueUnit :
    ((IsDiscreteValuationRing.maximalIdeal A).valuation K).valuationSubring.unitGroup →*
      (IsLocalRing.ResidueField A)ˣ :=
  (Units.map
    (IsLocalRing.ResidueField.mapEquiv
      (valuationSubringEquiv A K)).symm.toMonoidHom).comp
      (((IsDiscreteValuationRing.maximalIdeal A).valuation K).valuationSubring
        |>.unitGroupToResidueFieldUnits)

end DVR.TameSymbol
