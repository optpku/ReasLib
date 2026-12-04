/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.RingTheory.Artinian.Module
public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler
public import ReasLib.CategoryTheory.Filtered.EssentiallyConstant.Presentation

/-!
# Artinian Modules and the Mittag-Leffler Condition

This module re-exports the abelian category of modules and its subobject theory, the theory of
Artinian modules, and presentations of essentially constant cones. It also re-exports the
Mittag-Leffler condition for sequential inverse systems, which asks that the images of the
transition maps into each fixed term eventually stabilize.
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace CategoryTheory.SequentialInverseSystem.IsMittagLeffler

end CategoryTheory.SequentialInverseSystem.IsMittagLeffler

namespace CategoryTheory.Limits.Cone.IsEssentiallyConstant

end CategoryTheory.Limits.Cone.IsEssentiallyConstant
