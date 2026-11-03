/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.BeauvilleLaszlo.Equivalence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Beauville-Laszlo replacement modules

For a module that need not be glueable, the cycles of its canonical module
Cech sequence form a glueable replacement.  The canonical map to that
replacement becomes an isomorphism after base change and after localization,
and is already surjective over the base ring.

@stack 0BP9
-/

@[expose] public section

open CategoryTheory

universe u

noncomputable section

namespace LocalizedModule.Away.BeauvilleLaszlo

variable {R : Type u} [CommRing R]

end LocalizedModule.Away.BeauvilleLaszlo
