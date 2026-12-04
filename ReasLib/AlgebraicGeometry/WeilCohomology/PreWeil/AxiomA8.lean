/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Category.ULift
public import ReasLib.AlgebraicGeometry.Scheme.OverField.GlobalSections
public import ReasLib.AlgebraicGeometry.WeilCohomology.GradedPullback

/-!
# Imports for pre-Weil axiom A8

This module re-exports pullback on individual cohomological degrees and the
construction that takes a scheme over a field to the spectrum of its global
sections, again viewed over that field. It also exposes category universe lifts.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u v w

namespace WeilCohomology.PreWeilTheory

end WeilCohomology.PreWeilTheory
