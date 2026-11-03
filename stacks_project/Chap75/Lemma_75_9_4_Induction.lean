/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Induction
import StacksCheckRecall

/-!
# Induction on a collection of spaces-étale objects

A property of a collection `B` of objects of `X_spaces,étale` that holds for affine
objects, is closed under quasi-compact open subspaces, and is preserved by elementary
distinguished squares, with the stated size conditions, holds for every member of `B`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits

universe u

/- Lemma 75.9.4: let `S` be a scheme. Let `X` be a quasi-compact and quasi-separated
algebraic space over `S`. Let `B ⊂ Ob(X_spaces,étale)`. Let `P` be a property of the
elements of `B`. Under the stated quasi-compactness, quasi-separatedness, open-closure,
affine-membership, and distinguished-square hypotheses, `P` holds for every member of
`B`. -/

