/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Coherent.FiniteLocallyFree
public import stacks_project.Chap103.Lemma_103_17_3_Instances
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory GroupoidsOver
open AlgebraicGeometry.AlgebraicStack

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} (X : GroupoidsOver S)  

/- Lemma 103.17.3 (1): on a locally Noetherian algebraic stack `X`, the structure
module `𝒪_X` is coherent. -/

/- The structure module of a locally Noetherian algebraic stack is canonically
coherent. -/

end AlgebraicGeometry.AlgebraicStack
