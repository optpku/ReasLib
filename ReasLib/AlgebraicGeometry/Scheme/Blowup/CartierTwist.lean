/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.TwistingSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.CartierTwist
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.IdealSheaf

/-!
# Cartier twists on blowups

This module brings together the twisting sheaves of a blowup and the
ideal-sheaf description of effective Cartier divisors. It also re-exports
the module theory for Cartier twists and coherent sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open SheafOfModules.RingedSite.IdealSheaf

noncomputable section

universe u

namespace AlgebraicGeometry.IsBlowup

variable {A : Type u} [CommRing A] (I : Ideal A) {X : Scheme.{u}}
variable (p : X ⟶ Spec (CommRingCat.of A))

end AlgebraicGeometry.IsBlowup
