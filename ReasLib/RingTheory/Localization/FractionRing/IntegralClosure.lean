/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.RingTheory.LocalProperties.Semilocal
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import ReasLib.RingTheory.LocalRing.ResidueField.LiesOver

/-!
# Integral closures in finite fraction-field extensions

The integral closure of a one-dimensional Noetherian domain in a finite
extension of its fraction field is Dedekind, with finite prime fibers and
finite residue-field extensions.  For a semilocal domain, these results
specialize to `integralClosure B (FractionRing B)`.
-/

@[expose] public section

open scoped nonZeroDivisors

universe u v

namespace FractionRing.IntegralClosure

variable {B : Type u} [CommRing B] [IsDomain B] [IsNoetherianRing B]
variable [Finite (MaximalSpectrum B)]

/-- The map on prime spectra from an
integral closure in a common fraction-field extension is surjective. This
only uses integrality and injectivity of the normalization map. -/
@[stacks 09IG "integral-closure spectrum surjectivity"]
theorem spectrum_comap_surjective
    {A : Type u} {L : Type v} [CommRing A] [IsDomain A]
    [Field L] [Algebra A L] [Algebra (FractionRing A) L]
    [IsScalarTower A (FractionRing A) L] :
    Function.Surjective
      (PrimeSpectrum.comap (algebraMap A (integralClosure A L))) := by
  apply RingHom.IsIntegral.comap_surjective
  · exact algebraMap_isIntegral_iff.mpr inferInstance
  · exact algebraMap_injective_of_field_isFractionRing
      A (integralClosure A L) (FractionRing A) L

end FractionRing.IntegralClosure
