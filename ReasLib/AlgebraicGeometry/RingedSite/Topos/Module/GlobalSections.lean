/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Imports for global sections of modules on ringed topoi

This module brings together the description of ring-valued global sections as
compatible families, inverse and direct image for sheaves of modules on ringed
topoi, and change of rings for modules. These imports provide the setting for
viewing the global sections of a module sheaf as a module over the global
sections of the structure sheaf.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe uX vX uY vY w

namespace RingedSite.ToposHom

variable [UnivLE.{uX, w}] [UnivLE.{uY, w}]

end RingedSite.ToposHom
