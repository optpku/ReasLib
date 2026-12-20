/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Basic

/-!
# Adjointification of explicit quasi-inverses

This file turns quasi-inverse data into mathlib equivalences and records independence of the
chosen inverse functor.
-/

@[expose] public section

universe vA uA vB uB

namespace CategoryTheory.Functor.QuasiInverse

variable {A : Type uA} [Category.{vA} A]
variable {B : Type uB} [Category.{vB} B]
variable {F : A ⥤ B}

/-- Adjointify the unit of explicit quasi-inverse data to obtain mathlib's canonical equivalence.

`CategoryTheory.Equivalence` includes a triangle identity, whereas `QuasiInverse` deliberately
records only the two inverse comparisons. Accordingly, `Equivalence.mk` retains the supplied
forward functor, inverse functor, and counit, and adjointifies the unit. -/
def adjointifyUnit (e : QuasiInverse F) : A ≌ B :=
  Equivalence.mk F e.inverse e.unitIso e.counitIso

/-- Adjointify the counit of explicit quasi-inverse data while retaining the supplied unit.

This is the symmetric counterpart of `adjointifyUnit`: reverse the quasi-inverse data,
adjointify its unit, and reverse the resulting equivalence. -/
def adjointifyCounit (e : QuasiInverse F) : A ≌ B :=
  e.symm.adjointifyUnit.symm

end CategoryTheory.Functor.QuasiInverse
