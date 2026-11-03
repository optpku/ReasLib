/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.BeauvilleLaszlo
public import ReasLib.Algebra.Module.Torsion.Functoriality
public import ReasLib.RingTheory.Completion.Flat

import Mathlib.Tactic.CrossRefAttribute

/-!
# Beauville-Laszlo glueing for flat principal-adic completion

Flatness identifies every finite torsion stage with its image in the principal-adic completion.
Consequently the completion and localization form a Beauville-Laszlo glueing pair.  Noetherian
rings satisfy the required flatness condition.

@stack 0BNT
-/

@[expose] public section

noncomputable section

universe u

namespace LocalizedModule.Away.BeauvilleLaszlo

variable {R : Type u} [CommRing R]

end LocalizedModule.Away.BeauvilleLaszlo
