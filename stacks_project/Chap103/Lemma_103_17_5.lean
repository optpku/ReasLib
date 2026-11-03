/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Coherent.Abelian
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack CategoryTheory
open CategoryTheory.Limits GroupoidsOver

universe u

variable {S : Scheme.{u}} {X : GroupoidsOver S}  

/- Lemma 103.17.5 (1): let `X` be a locally Noetherian algebraic stack. The
category of coherent `𝒪_X`-modules is abelian. -/

/- Lemma 103.17.5 (7): the inclusion functor `Coh(𝒪_X) ⟶ QCoh(𝒪_X)` is exact. -/

