/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Reflexive.Depth
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open scoped ENat

universe u

/- Lemma 31.12.11 (1): let `X` be an integral locally Noetherian scheme, let `ℱ` be a coherent
reflexive `𝒪_X`-module, and let `x : X`. If the depth of the local ring at `x` is at least two,
then the depth of the stalk `ℱ_x` is at least two. -/

/- Lemma 31.12.11 (2): let `X` be an integral locally Noetherian scheme and let `ℱ` be a
coherent reflexive `𝒪_X`-module. If `X` satisfies `(S₂)`, then `ℱ` satisfies `(S₂)`. -/

