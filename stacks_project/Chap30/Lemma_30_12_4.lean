/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Devissage
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped ZeroObject

noncomputable section

universe u

/- Lemma 30.12.4: let `X` be a Noetherian scheme and let `P` be a property of coherent
`𝒪_X`-modules. If `P` contains zero, is invariant under isomorphisms of coherent modules, is
closed under extensions along short exact sequences of coherent modules, and holds for the
pushforward of every quasi-coherent ideal sheaf on every integral closed subscheme of `X`, then
`P` holds for every coherent module on `X`. -/

