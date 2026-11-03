/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePart.Atlas
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LocallySurjective
import StacksCheckRecall

/-!
# Étale atlas of the finite-part functor
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MorphismProperty

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.FinitePart

/- Lemma 79.12.10: Let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of
algebraic spaces over `S`. If `f` is separated and locally quasi-finite, then
there exists a scheme `U` étale over `Y` and a surjective étale morphism
`U ⟶ (X/Y)_fin` over `Y`. -/
/- A representably étale and surjective morphism of presheaves is
étale-locally surjective. -/
end AlgebraicGeometry.AlgebraicSpace.FinitePart
