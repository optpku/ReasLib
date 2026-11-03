/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Closure.Flat
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 29.25.15: let `f : X ⟶ Y` be a flat morphism of schemes. If `V ⊆ Y` is a
retrocompact scheme-theoretically dense open, then `f ⁻¹ᵁ V` is scheme-theoretically dense
in `X`. -/

