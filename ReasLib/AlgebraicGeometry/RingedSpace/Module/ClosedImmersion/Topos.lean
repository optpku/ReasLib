/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedImmersion
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite
public import ReasLib.AlgebraicGeometry.RingedSite.Topos
public import ReasLib.CategoryTheory.Sites.Topos.ClosedImmersion.Basic

/-!
# The topos morphism underlying a closed immersion of ringed spaces

This file connects the geometric closed-embedding and locally-surjective hypotheses for a
morphism of ringed spaces to the corresponding properties of its opens-ringed-site morphism.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom.ClosedImmersion

variable {X Z : RingedSpace.{u}} (i : Z ⟶ X)

end AlgebraicGeometry.RingedSpace.Hom.ClosedImmersion
