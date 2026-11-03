/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.Relative
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveBundle.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative very ampleness of scheme modules

This module defines projective-bundle presentations of relatively very ample
modules and their basic consequences.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

section

variable {X S P : Scheme.{u}} {f : X ⟶ S} {L : X.Modules}
variable {ℰ : S.Modules}

namespace RelativelyVeryAmple

end RelativelyVeryAmple

end

end AlgebraicGeometry
