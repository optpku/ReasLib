/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Coherent.FiniteLocallyFree
public import stacks_project.Chap103.Lemma_103_17_3_Instances
public import stacks_project.Chap103.Lemma_103_17_4_Coherent

/-!
# Elementary coherent modules on locally Noetherian algebraic stacks

On a locally Noetherian algebraic stack, the structure module `𝒪_X`, every
invertible `𝒪_X`-module, and every finite locally free `𝒪_X`-module is coherent.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory GroupoidsOver

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} {X : GroupoidsOver S}

end AlgebraicGeometry.AlgebraicStack
