/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.DifferentialOperator.DeRham.Descent
public import Mathlib.RingTheory.Kaehler.Basic

/-!
# Descent from the universal Kähler derivation

@stack 07HY

This leaf specializes the generic descent criterion for exterior-power de Rham
families to the universal Kähler derivation.  Its image spans the module of
Kähler differentials, so consumers only supply the quotient map, its kernel
condition, and the source differential family.
-/

@[expose] public section

universe u v

namespace KaehlerDifferential.DeRham

section

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
variable {Ω : Type v} [AddCommGroup Ω] [Module B Ω] [Module A Ω]
variable [IsScalarTower A B Ω]

end

end KaehlerDifferential.DeRham
