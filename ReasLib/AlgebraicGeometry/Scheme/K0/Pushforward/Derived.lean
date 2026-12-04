/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.K0.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.K0.Pushforward

/-!
# Derived direct image and coherent K-theory

This module gathers derived direct image on ringed spaces, coherent higher
direct images, and the Grothendieck groups associated to coherent sheaves and
bounded derived categories. These are the ingredients for expressing proper
pushforward in coherent K-theory using the alternating sum of higher direct
image classes.
-/

@[expose] public section

open CategoryTheory
open DerivedCategory.TStructure
open DerivedCategory.Bounded.CohomologyIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.K0'

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [IsProper f]

end AlgebraicGeometry.Scheme.K0'
