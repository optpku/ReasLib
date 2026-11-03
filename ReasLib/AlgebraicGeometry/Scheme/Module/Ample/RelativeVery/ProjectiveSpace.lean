/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.RelativeVery
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.RelativeVery.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.RelativeVery.Criteria
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Relative

/-!
# Finite projective-space presentations of relatively very ample modules

This file relates relative very ampleness over an affine base to immersions into finite relative
projective spaces.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

section

variable {X S : Scheme.{u}} {f : X ⟶ S} {L : X.Modules}

end

end AlgebraicGeometry
