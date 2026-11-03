/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePart.Etale
import StacksCheckRecall

/-!
# Étale criterion for the finite-part functor
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace Limits MorphismProperty

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.FinitePart

/- Lemma 79.12.8: Let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of
algebraic spaces over `S`. Suppose that `U` is a scheme, `U ⟶ Y` is an étale
morphism and `Z ⊂ U ×_Y X` is an open subspace finite over `U`. Then the
induced morphism `U ⟶ (X/Y)_fin` is étale. -/
end AlgebraicGeometry.AlgebraicSpace.FinitePart
