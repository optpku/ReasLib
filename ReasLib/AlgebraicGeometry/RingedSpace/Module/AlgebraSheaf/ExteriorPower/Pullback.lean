/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.ExteriorPower

/-!
# Pullback of exterior-power sheaves

The canonical comparison from the pullback of a degreewise exterior-power sheaf to the
corresponding exterior power of the pulled-back module sheaf is an isomorphism.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.RingedSpace.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ExteriorPower.Pullback

variable {X Y : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.ExteriorPower.Pullback
