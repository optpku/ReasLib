/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Devissage
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped ModuleRestriction

noncomputable section

universe u

/- Lemma 30.12.2: let `X` be a Noetherian scheme, let `Z ⊆ X` be an integral closed
subscheme with generic point `ξ`, and let `ℱ` be a coherent `𝒪_X`-module whose stalk at
the image of `ξ` is annihilated by the maximal ideal of `𝒪_{X, ξ}`. Then there are a
natural number `r`, a coherent ideal sheaf `I ⊆ 𝒪_Z`, and an injective morphism
`i_*(I^{⊕ r}) ⟶ ℱ` which is an isomorphism on some open neighbourhood of `ξ`. -/

