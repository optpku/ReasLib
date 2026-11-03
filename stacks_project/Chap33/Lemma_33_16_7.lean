/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.TangentSpace.Pullback
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 33.16.7: if `x : X` and `y : Y` have the same image in `S` and both canonical
residue-field maps from that image are bijective, then the relative tangent space of the
canonical point `(x, y)` of `X ×[S] Y` is canonically the direct sum of the relative tangent
spaces at `x` and `y`. The forward map is induced by the two projections, and the inverse is
induced by the fibre morphisms `1 × y` and `x × 1`. -/

