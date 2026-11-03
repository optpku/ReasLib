/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Coherent.Serre
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack CategoryTheory
open CategoryTheory.Limits CategoryTheory.ObjectProperty GroupoidsOver

universe u

variable {S : Scheme.{u}} {X : GroupoidsOver S}  

/- Lemma 103.17.7: let `X` be a locally Noetherian algebraic stack. Then
`Coh(𝒪_X)` is a Serre subcategory of `QCoh(𝒪_X)`. -/

