/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.RigFlat.Composition
import StacksCheckRecall

/-!
# Composition of rig-flat morphisms

The composition of rig-flat morphisms of locally Noetherian formal algebraic
spaces is again rig-flat.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FormalAlgebraicSpace

universe u

/- Lemma 88.16.4: let `S` be a scheme. Let `f : X ⟶ Y` and `g : Y ⟶ Z` be
morphisms of locally Noetherian formal algebraic spaces over `S`. If `f` and
`g` are rig-flat, then so is `g ∘ f`. In Lean composition this is
`RigFlat (f ≫ g)`. -/

