/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.ProjectiveSpace
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.RelativeVery.Criteria

/-!
# Powers of relatively ample modules

This module characterizes relative ampleness in terms of relative very ampleness of positive
tensor powers for finite-type morphisms over quasi-compact bases.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} {f : X ⟶ S} {L : X.Modules}

end AlgebraicGeometry
