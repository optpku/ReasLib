/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Noetherian.Basic
public import ReasLib.RingTheory.Regular.RingMap
public import ReasLib.RingTheory.RingHom.IndSmooth.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Reduction of ind-smoothness to field sources

The field-case hypothesis is phrased for arbitrary ring homomorphisms out of a
field.  This removes the incidental choice of an `Algebra` instance and makes
the reduction reusable for maps obtained by base change or localization.
-/

@[expose] public section

universe u v u' v'

namespace RingHom.IndSmooth

end RingHom.IndSmooth
