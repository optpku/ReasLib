/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Coherent.Category
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory GroupoidsOver

universe u

variable {S : Scheme.{u}} (X : GroupoidsOver S)

/- Definition 103.17.2 (1): let `X` be a locally Noetherian algebraic stack. An
`𝒪_X`-module `F` is called coherent if `F` satisfies one (and hence all) of the
equivalent conditions of Lemma 103.17.1. -/

/- Definition 103.17.2 (2): the category of coherent `𝒪_X`-modules is denoted
`Coh(𝒪_X)`. -/

/- Coherence of an `𝒪_X`-module on a locally Noetherian algebraic stack is
equivalent to finite presentation. -/

/- The forgetful inclusion `Coh(𝒪_X) ⥤ Mod(𝒪_X)`. -/

