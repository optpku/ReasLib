/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.IdealPower.ArtinRees
public import ReasLib.AlgebraicGeometry.Scheme.Module.IdealPower.GlobalSections

/-!
# Ideal-power Hom colimits and restriction

This file constructs the canonical comparison from the colimit of morphisms out of ideal
powers of a module to morphisms between the restrictions to the complement of the ideal
support.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.Modules
