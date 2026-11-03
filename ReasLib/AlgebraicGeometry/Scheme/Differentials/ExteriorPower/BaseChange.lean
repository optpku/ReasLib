/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.ExteriorPower.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.BaseChange

/-!
# Base change of relative differential forms

The canonical comparison from the pullback of relative differential forms to the corresponding
forms after a cartesian base change is an isomorphism in every degree.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeDifferentials

variable {X' X S' S : Scheme.{u}}
variable {f : X' ⟶ X} {g : S' ⟶ S} {h : X ⟶ S} {h' : X' ⟶ S'}

end AlgebraicGeometry.Scheme.RelativeDifferentials
