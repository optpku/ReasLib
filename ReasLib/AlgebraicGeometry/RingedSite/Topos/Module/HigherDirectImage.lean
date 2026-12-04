/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module
public import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# Higher direct images of modules on ringed topoi

This module re-exports the ordinary module direct image for morphisms of ringed topoi,
the abelian category structure on module sheaves, and the machinery for right derived
functors. Higher direct images are the right derived functors of ordinary direct image
in each degree.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe uX vX uY vY w

namespace RingedSite.ToposHom

variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]

end RingedSite.ToposHom
