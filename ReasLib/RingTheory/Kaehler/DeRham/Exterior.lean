/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.RingTheory.Kaehler.DeRham
public import ReasLib.RingTheory.Kaehler.DeRham.DividedPowers.Calculus

/-!
# Exterior forms for algebraic and divided power de Rham theory

This module re-exports the algebraic de Rham complex, including the presentation of
relative differential forms by basic forms and their comparison with exterior powers
of Kähler differentials. It also re-exports relative divided power one-forms, their
universal derivation, and scalar restriction for exterior forms.
-/

@[expose] public section
open CategoryTheory
universe u
namespace CrystallinePDDeRham
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

end CrystallinePDDeRham
