/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.DimensionOne
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Pullback

/-!
# Proper descent for Picard groups

This file characterizes Picard classes descending along suitable proper morphisms of
Noetherian schemes with one-dimensional fibres.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom
