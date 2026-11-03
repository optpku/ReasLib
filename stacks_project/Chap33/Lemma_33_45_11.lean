/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Intersection.Whole.ProjectionFormula
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 33.45.11: let `k` be a field, let `f : Y ⟶ X` be a finite dominant morphism of proper
varieties over `k`, and let `L` be an ample invertible `𝒪_X`-module. Then the degree of `Y` with
respect to `f^*L` is the induced function-field degree of `f` times the degree of `X` with
respect to `L`. -/

