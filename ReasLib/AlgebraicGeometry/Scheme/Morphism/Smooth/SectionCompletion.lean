/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.AtPoint
public import ReasLib.RingTheory.Smooth.Retraction.Completion

/-!
# Formal coordinates along a smooth section

This module gives compatible affine neighborhoods of a point on a section
where the conormal module is free and the completed coordinate ring is a
finite-variable formal power series algebra.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S) (σ : S ⟶ X)

end AlgebraicGeometry.Scheme.Hom
