/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Intersection.ProjectionFormula
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 33.45.7: for a morphism of proper schemes over a field, pulling back a family of
invertible modules and intersecting with an integral closed subscheme multiplies the
intersection number on its scheme-theoretic image by the induced function-field degree, or
gives zero when the image dimension drops. -/

