/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.RationalMap.Modification
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 31.36.2: Let `S` be a scheme and let `X` and `Y` be schemes over `S`, with `X`
Noetherian and `Y` proper over `S`. Every `S`-partial map from `X` to `Y` extends after a proper
replacement of `X` that is an isomorphism over the partial map's domain. -/

