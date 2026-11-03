/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Devissage
import StacksCheckRecall

open AlgebraicGeometry

universe u

/- Lemma 30.12.6: let `X` be a nonempty Noetherian scheme and let `P` be a property of
coherent `𝒪_X`-modules satisfying two-out-of-three for short exact sequences. If every
integral closed subscheme has a coherent generic-rank-one model with exact support satisfying
`P`, then `P` holds for every coherent module on `X`. -/

