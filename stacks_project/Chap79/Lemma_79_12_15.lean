/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePart.SectionInclusion

/-! # Finite open families containing a section -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace Limits MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace.FinitePart

/- Lemma 79.12.15. Let S be a scheme, f : X ⟶ Y a morphism of algebraic spaces
 over S, and σ : Y ⟶ X a section of f. The transformation
 t : (X/Y, σ)_fin ⟶ (X/Y)_fin forgetting that the finite open family contains
 the section is representable by open immersions. If f is separated, it is
 representable by open and closed immersions. If (X/Y)_fin is an algebraic space,
 then (X/Y, σ)_fin is an algebraic space and an open subspace of it. If (X/Y)_fin
 is a scheme, then (X/Y, σ)_fin is an open subscheme of it. -/

end AlgebraicGeometry.AlgebraicSpace.FinitePart
