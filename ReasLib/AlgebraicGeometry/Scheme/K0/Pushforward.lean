/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.K0

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.K0'

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [IsProper f]

end AlgebraicGeometry.Scheme.K0'
