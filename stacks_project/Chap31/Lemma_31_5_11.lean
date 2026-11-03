/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Depth.OpenComplement
import StacksCheckRecall

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry ENat

universe u

/- Lemma 31.5.11: let `X` be a locally Noetherian scheme, let `ℱ` be a coherent
`𝒪_X`-module, and let `U` be an open subscheme of `X`. If every point outside `U` has stalk
depth at least two, then `ℱ ⟶ U.ι_* (ℱ|_U)` is an isomorphism. -/

