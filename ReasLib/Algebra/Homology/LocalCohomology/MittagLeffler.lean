/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.LocalCohomology.Artinian
public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler.Artinian
public import ReasLib.CategoryTheory.InverseSystem.Sequential.FGModuleCat
public import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Local cohomology and the Mittag-Leffler condition

This module re-exports local cohomology, Artinian module theory, and the
Mittag-Leffler condition for inverse systems, which asks that the images of
the transition maps into each fixed stage eventually stabilize.
It also re-exports sequential inverse systems of finitely generated modules,
including access to their underlying stage modules and successor linear maps.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace localCohomology

end localCohomology
