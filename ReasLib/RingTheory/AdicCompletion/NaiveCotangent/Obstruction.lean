/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.RingTheory.AdicCompletion.NaiveCotangent
public import ReasLib.RingTheory.AdicCompletion.Polynomial.Evaluation

/-!
# Obstructions to lifting adic algebra maps
-/

@[expose] public section

noncomputable section

universe u

open Algebra.Extension

namespace Algebra.NaiveCotangent.Adic

variable {A B ι : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- The quotient of the extended ideal power `I^n C` by its square `I^{2n} C`. -/
abbrev adicPowQuotient (I : Ideal A) (C : Type u) [CommRing C] [Algebra A C] (n : ℕ) :
    Type u :=
  (I.map (algebraMap A C) ^ n).Cotangent

/-- The coefficient module `I^n C / I^{2n} C` with scalars restricted along the
supplied residue algebra map from `B` to `C / I^n C`. -/
def coefficientModule (I : Ideal A) {C : Type u} [CommRing C] [Algebra A C] {n : ℕ}
    (ψn : B →ₐ[A] C ⧸ I.map (algebraMap A C) ^ n) : ModuleCat B :=
  (ModuleCat.restrictScalars ψn.toRingHom).obj
    (ModuleCat.of (C ⧸ I.map (algebraMap A C) ^ n) (adicPowQuotient I C n))

/-- Scalar multiplication on the coefficient module is the quotient action
through the supplied residue algebra map. -/
theorem coefficientModule_smul (I : Ideal A) {C : Type u} [CommRing C] [Algebra A C]
    {n : ℕ} (ψn : B →ₐ[A] C ⧸ I.map (algebraMap A C) ^ n) (scalar : B) :
    (coefficientModule I ψn).smul scalar =
      (ModuleCat.of (C ⧸ I.map (algebraMap A C) ^ n)
        (adicPowQuotient I C n)).smul (ψn scalar) :=
  rfl

/-- The Hom-cokernel of precomposition with the Jacobian of a completed
polynomial presentation, modeling the first Ext group of its naive cotangent complex. -/
abbrev ext1 [Fintype ι] {I : Ideal A} (P : Presentation A B I ι) (N : Type u)
    [AddCommGroup N] [Module B N] : Type u :=
  (P.toExtension.Cotangent →ₗ[B] N) ⧸ LinearMap.range (LinearMap.lcomp B N (jacobian P))

/-- The cokernel class of a linear map from the conormal module. -/
def ext1.mk [Fintype ι] {I : Ideal A} (P : Presentation A B I ι) {N : Type u}
    [AddCommGroup N] [Module B N] (f : P.toExtension.Cotangent →ₗ[B] N) : ext1 P N :=
  Submodule.Quotient.mk f

variable {C : Type u} [CommRing C] [Algebra A C]

/-- A map from a completed polynomial presentation lifts a residue map when
its reduction agrees with that residue map composed with the presentation. -/
def IsLift {I : Ideal A} (P : Presentation A B I ι) {n : ℕ}
    (ψn : B →ₐ[A] C ⧸ I.map (algebraMap A C) ^ n)
    (ψ : polynomialCompletion A I ι →ₐ[A] C) : Prop :=
  (Ideal.Quotient.mkₐ A (I.map (algebraMap A C) ^ n)).comp ψ = ψn.comp P.toAlgHom

namespace IsLift

end IsLift

/-- Inclusion of ideal powers induces a linear map between their cotangent quotients. -/
def map_adicPowQuotient (I : Ideal A) {n n' : ℕ} (h : n' ≤ n) :
    adicPowQuotient I C n →ₗ[C] adicPowQuotient I C n' :=
  Ideal.mapCotangent (I.map (algebraMap A C) ^ n) (I.map (algebraMap A C) ^ n')
    (AlgHom.id C C) fun _ hx ↦ Ideal.pow_le_pow_right h hx

end Algebra.NaiveCotangent.Adic
