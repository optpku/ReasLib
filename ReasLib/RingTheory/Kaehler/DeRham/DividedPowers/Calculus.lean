/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Kaehler.DeRham.DividedPowers
public import ReasLib.LinearAlgebra.ExteriorPower.Wedge
public import ReasLib.RingTheory.DividedPowers.Polynomial
public import ReasLib.RingTheory.Kaehler.DeRham.Connection

/-!
# Divided power forms over a tower of algebras

The relative divided power one-forms of `B` over `A` are the Kähler differentials
modulo the divided power relations. This file names the submodule of relations,
the quotient, and its universal divided power derivation.

A divided power polynomial algebra over `B` inherits an `A`-algebra structure.
Its relative Kähler differentials admit restriction of scalars to `B` and `A`.
The exterior form modules over `B` also inherit an `A`-action along a scalar tower.
-/

public section

open CategoryTheory
open exteriorPower.form
open scoped TensorProduct

universe u

namespace DPPolynomial.DeRham

/-- Ambient algebra `A → P` through `B → P`. -/
@[expose]
noncomputable instance (priority := 1000) algebraA_polyOver
    (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] {ι : Type u} :
    Algebra A (DPPolynomial B ι) :=
  ((algebraMap B (DPPolynomial B ι)).comp (algebraMap A B)).toAlgebra

/-- Divided-power relations in `Ω[B⁄A]`. -/
@[expose]
noncomputable def relationsB (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    {J : Ideal B} (δ : DividedPowers J) : Submodule B Ω[B⁄A] :=
  KaehlerDifferential.DeRham.ambientDividedPowerRelations (A := A) δ

/-- Relative divided-power one-forms `Ω_{B/A,δ}`. -/
@[expose]
abbrev formB (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    {J : Ideal B} (δ : DividedPowers J) : Type u :=
  KaehlerDifferential.DeRham.ambientDividedPowerDifferential (A := A) δ

/-- Restrict scalars of `Ω[P⁄A]` along `B → P`. -/
@[expose]
noncomputable instance moduleB_kaehlerP (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    (ι : Type u) : Module B Ω[DPPolynomial B ι ⁄ A] :=
  Module.compHom _ (algebraMap B (DPPolynomial B ι))

/-- Restrict scalars of `Ω[P⁄A]` along `A → P`. -/
@[expose]
noncomputable instance moduleA_kaehlerP (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    (ι : Type u) : Module A Ω[DPPolynomial B ι ⁄ A] :=
  Module.compHom _ (algebraMap A (DPPolynomial B ι))

/-- The universal divided-power derivation of `B` over `A`. -/
@[expose]
noncomputable def derivationB (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    {J : Ideal B} (δ : DividedPowers J) :
    Derivation A B (formB A B δ) :=
  KaehlerDifferential.DeRham.ambientDividedPowerDifferentialDerivation (A := A) δ

section Calculus

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable {J : Ideal B} (δ : DividedPowers J)

/-- The canonical restricted scalar action on exterior-form terms. -/
@[expose]
instance formScalarModule {Ω : Type u} [AddCommGroup Ω] [Module B Ω]
    [Module A Ω] [IsScalarTower A B Ω] (degree : ℕ) :
    Module A (exteriorPower.form B Ω degree) :=
  exteriorPower.form.moduleOfScalarTower degree

end Calculus

end DPPolynomial.DeRham

end
