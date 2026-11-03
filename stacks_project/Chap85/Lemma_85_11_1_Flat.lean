/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Flat

/-!
# Flat morphisms of ringed topoi

Flatness is exactness of extension of scalars along the inverse-image structure map.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open RingedSite

universe uX vX uY vY w

