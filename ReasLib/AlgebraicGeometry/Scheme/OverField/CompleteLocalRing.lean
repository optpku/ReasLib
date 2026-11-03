/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.Scheme.LocalRing.Completion
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Local

/-!
# Completed local rings of schemes over a field

This leaf provides coefficient-field presentations of completed local rings
for locally Noetherian schemes over a field.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k]
variable (X : Over (Spec (CommRingCat.of k))) [IsLocallyNoetherian X.left]

namespace SchemeOverField

end SchemeOverField

end AlgebraicGeometry
