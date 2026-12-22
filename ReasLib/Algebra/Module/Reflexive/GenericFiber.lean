/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Flat.Basic
public import ReasLib.Algebra.Module.LocalizedModule.AtPrime
public import ReasLib.RingTheory.CohenMacaulay.SerreCondition
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Module

/-!
# Generic fibers of reflexive hulls

This leaf compares a finite module, its double dual, and its quotient by torsion after passing to
the fraction-field localization of a domain.

@stack 0AVC
-/

@[expose] public section

open Module
open LocalizedModule (map mkLinearMap)
open scoped nonZeroDivisors

universe u v

namespace Module.Dual

end Module.Dual

namespace Module

end Module

namespace Module.Dual

/-- The comparison from the double dual of a finite module to the generic localization of its
quotient by torsion, parametrized by explicit proofs that the two canonical localized maps are
bijective.  The proof parameters keep the non-Prop map data free of theorem-level `sorryAx`. -/
@[stacks 0AVC "double dual in the torsion-free generic fiber"]
noncomputable def toTorsionQuotientGenericLocalizationOf
    {R : Type u} [CommRing R] [IsDomain R]
    {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (heval : Function.Bijective (map R⁰ (eval R M)))
    (hquot : Function.Bijective (map R⁰ (Submodule.torsion R M).mkQ)) :
    Dual R (Dual R M) →ₗ[R] LocalizedModule R⁰ (M ⧸ Submodule.torsion R M) :=
  let evalEquiv :
      LocalizedModule R⁰ M ≃ₗ[Localization R⁰]
        LocalizedModule R⁰ (Dual R (Dual R M)) :=
    LinearEquiv.ofBijective (map R⁰ (eval R M)) heval
  let torsionQuotientEquiv :
      LocalizedModule R⁰ M ≃ₗ[Localization R⁰]
        LocalizedModule R⁰ (M ⧸ Submodule.torsion R M) :=
    LinearEquiv.ofBijective (map R⁰ (Submodule.torsion R M).mkQ) hquot
  (LinearMap.restrictScalars R torsionQuotientEquiv.toLinearMap).comp
    ((LinearMap.restrictScalars R evalEquiv.symm.toLinearMap).comp
      (mkLinearMap R⁰ (Dual R (Dual R M))))

end Module.Dual
