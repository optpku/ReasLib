/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Curve.SemistableReduction.Model
public import ReasLib.AlgebraicGeometry.Scheme.Model.Regular.AtWorstNodal

/-!
# Regular models and semistable reduction

This module reexports the semistable-reduction model setup and the interfaces
for regular models with at worst nodal fibres. It brings together the
minimal-model and nodal-morphism material used to formulate
characterizations of semistable reduction.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
