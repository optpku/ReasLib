/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Proper.Mapping
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 30.26.5 (1), closedness: if `X` and `Y` are locally of finite type over `S`,
`f : X ⟶ Y` is a morphism over `S`, `Y` is separated over `S`, and `Z ⊆ X` is closed and
proper over `S`, then `f(Z)` is closed in `Y`. -/

/- Lemma 30.26.5 (1), properness: under the same hypotheses, the exact closed image `f(Z)` is
proper over `S`. -/

/- Lemma 30.26.5 (2): if `f` is universally closed over `S` and `Z ⊆ X` is closed and proper
over `S`, then the exact closed image `f(Z)` is proper over `S`. -/

/- Lemma 30.26.5 (3): if `f : X ⟶ Y` is proper over `S` and `Z ⊆ Y` is closed and proper over
`S`, then its exact inverse image is proper over `S`. -/

