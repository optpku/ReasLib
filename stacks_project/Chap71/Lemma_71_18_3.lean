/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StrictTransform.Blowup
import StacksCheckRecall

/-!
# Strict transform as a blowup, and relative comparison of modules

In the situation of Definition 71.18.1, the strict transform of `X` is the
blowup of `X` in `f⁻¹Z`, and the strict transform of a quasi-coherent module
is canonically the pushforward of its strict transform relative to that blowup.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

/- Lemma 71.18.3 (1): the strict transform of `X` is the blowup in `f⁻¹Z`. -/

/- Lemma 71.18.3 (2): the strict transform of a quasi-coherent module is canonically
isomorphic to the pushforward of its strict transform relative to `X' ⟶ X`. -/

