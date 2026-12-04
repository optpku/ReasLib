/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.StrictTransform.Blowup
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.FinitePointSequence

/-!
# Strict transforms in point blowups

This module re-exports the strict-transform and blowup interfaces alongside
the imports for point blowups. These bring together blowups along subschemes,
the closed subschemes given by reduced point closures, and the comparison
between a strict transform and a blowup along the inverse-image centre.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PointBlowupSequence

end AlgebraicGeometry.Scheme.PointBlowupSequence
