/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.InheritedPrecoverage.Basic
public import ReasLib.CategoryTheory.Sites.Precoverage.Continuous
public import ReasLib.CategoryTheory.Sites.Precoverage.CoverLifting
import Mathlib.Tactic.CrossRefAttribute

/-!
# Projection from an inherited precoverage

The projection of a fibred category sends its strongly-cartesian selected covers to the
original covers and admits selected-cover lifts in the opposite direction.  This file is the
precoverage-first owner; no groupoid condition or generated topology is needed.
-/

@[expose] public section

universe uC vC uS vS

namespace CategoryTheory.Precoverage.StronglyCartesianLift.Projection

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} [Category.{vS} S]

end CategoryTheory.Precoverage.StronglyCartesianLift.Projection
