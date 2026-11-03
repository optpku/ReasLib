/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Open.SchemeTheoreticDensity.Flat
import StacksCheckRecall

/-!
# Flat inverse images of scheme-theoretically dense quasi-compact opens

The inverse image of a scheme-theoretically dense quasi-compact open immersion
of algebraic spaces along a flat morphism is again scheme-theoretically dense.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 67.30.11: Let `S` be a scheme. Let `f : X ⟶ Y` be a flat morphism of
algebraic spaces over `S`. Let `ι : V ⟶ Y` be a quasi-compact open immersion.
If `V` is scheme-theoretically dense in `Y`, then `openInverseImageι f ι` is
scheme-theoretically dense in `X`. -/

end AlgebraicGeometry.AlgebraicSpace
