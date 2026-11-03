/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.UniversallyInjective.CharacterModule.TensorHom
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Remark 35.4.13: a universally injective module morphism induces a split
epimorphism between the corresponding curried character-tensor functors. -/

