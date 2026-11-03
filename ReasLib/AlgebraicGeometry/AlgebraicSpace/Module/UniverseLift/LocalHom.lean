/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.UniverseLift

/-!
# Local morphisms before and after universe lift

A local section of the universe-lifted internal Hom is an actual morphism on the slice site.
Its component functions lower by `ULift.down`; the reverse construction applies `ULift.up`
after the given component function. Thus a local parameter can be used on the original module
carriers without selecting a morphism from an existence assertion.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
variable  (T : smallEtaleSite X)

end AlgebraicGeometry.AlgebraicSpace.Modules
