/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.Kaehler.DeRham.Map
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# Wedge multiplication on relative differential forms

This file constructs the canonical wedge product on the quotient presentation of relative
differential forms and packages it for morphisms of commutative rings.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace KaehlerDifferential.DeRham

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- Concatenation and multiplication on two formal linear combinations of basic forms. -/
def freeWedgeFun (p q : ℕ) (x : Free B p) (y : Free B q) : Form A B (p + q) :=
  x.sum fun x r ↦ y.sum fun y s ↦
    (r * s) • basic A B (p + q) (x.1 * y.1) (Fin.append x.2 y.2)

end KaehlerDifferential.DeRham

namespace CommRingCat.DeRham

variable {A B : CommRingCat.{u}}

end CommRingCat.DeRham
