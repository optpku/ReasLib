/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Restrict
public import ReasLib.AlgebraicGeometry.Scheme.Module.FinitePresentation

/-!
# Finite presentation of scheme modules at a point

This file records finite presentation on an open neighbourhood of a point and
its relation to global finite presentation.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- A scheme module is finitely presented at a point when its restriction to some open
neighbourhood of that point is finitely presented. -/
def IsFinitePresentationAt {X : Scheme.{u}} (F : X.Modules) (x : X) : Prop :=
  ∃ U : X.Opens, x ∈ U ∧ (F.restrict U.ι).IsFinitePresentation

namespace IsFinitePresentation

end IsFinitePresentation

end AlgebraicGeometry.Scheme.Modules
