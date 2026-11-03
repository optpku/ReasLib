/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Monoidal.Skeleton
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.LocallyFree
public import ReasLib.AlgebraicGeometry.Scheme.Module.Reflexive.Normal
public import ReasLib.RingTheory.Flatness.LocallyFree
import Mathlib.Tactic.CrossRefAttribute

/-!
# Rank-one reflexive modules

This file defines rank-one reflexive module sheaves and the type of their isomorphism classes.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.ObjectProperty
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]

variable {X}

end AlgebraicGeometry.Scheme.Modules
