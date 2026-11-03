/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Cover.Ph.Proper
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 73.8.3: Let `S` be a scheme. Let `f : Y ⟶ X` be a surjective proper morphism of
algebraic spaces over `S`. Then `{Y ⟶ X}` is a ph covering. -/

