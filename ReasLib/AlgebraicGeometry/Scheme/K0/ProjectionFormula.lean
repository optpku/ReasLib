/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.K0.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.K0.Action
public import ReasLib.AlgebraicGeometry.Scheme.K0.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.ProjectionFormula

/-!
# Imports for the Grothendieck group projection formula

This module collects the pullback, action, and proper pushforward interfaces
for Grothendieck groups of schemes. It also re-exports the derived projection
formula interface for perfect complexes on ringed spaces, which relates derived
pushforward of a tensor product with a pulled-back perfect complex to tensoring
the derived pushforward with that perfect complex on the target.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.K0'

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [IsProper f]

end AlgebraicGeometry.Scheme.K0'
