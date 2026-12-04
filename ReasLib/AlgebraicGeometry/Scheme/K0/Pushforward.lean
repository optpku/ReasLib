/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.K0

/-!
# Imports for proper pushforward on coherent Grothendieck groups

This module brings together the Grothendieck group of coherent sheaves and the
coherence theory for higher direct images under proper morphisms with locally
Noetherian target. These are the ingredients for the pushforward that takes a
coherent sheaf class to the alternating sum of its higher direct image classes.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.K0'

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [IsProper f]

end AlgebraicGeometry.Scheme.K0'
