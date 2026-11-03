/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.UniversallyInjective.CharacterModule
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 35.4.12: a module morphism is universally injective if and only if
its character-dual map is a split epimorphism. -/

