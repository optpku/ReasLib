/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.RelativeVery.ProjectiveSpace
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.Relative.Characterization
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.Relative.Power

/-!
# Projective-space presentations of high tensor powers of ample modules

This file relates ample invertible modules on schemes locally of finite type over a base to
immersions into finite relative projective spaces.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} {f : X ⟶ S} {L : X.Modules}

namespace IsAmple

end IsAmple

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.RelativelyAmple

variable {X S : Scheme.{u}} {f : X ⟶ S} {L : X.Modules}

end AlgebraicGeometry.RelativelyAmple
