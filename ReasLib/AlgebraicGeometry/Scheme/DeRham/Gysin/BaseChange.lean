/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Gysin.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.LocalCohomology.BaseChange

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham.Gysin.BaseChange

variable {Z' X' S' Z X S : Scheme.{u}}

open SheafOfModules.RingedSite.ExteriorPower

end AlgebraicGeometry.Scheme.DeRham.Gysin.BaseChange

namespace AlgebraicGeometry.Scheme.DeRham.Gysin

end AlgebraicGeometry.Scheme.DeRham.Gysin

end
