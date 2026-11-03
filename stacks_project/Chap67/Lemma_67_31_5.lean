/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FlatOver.Descent
import StacksCheckRecall

/-!
# Descent of relative flatness of quasi-coherent modules on algebraic spaces

Pointwise relative flatness of a quasi-coherent module over a morphism of algebraic spaces is
detected by pullback along a morphism that is flat at the given point. Globally, pullback along
a surjective flat morphism detects relative flatness.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

/- Lemma 67.31.5 (1): Let `S` be a scheme. Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of
algebraic spaces over `S`. Let `G` be a quasi-coherent sheaf on `Y`. Let `x ∈ |X|` with image
`y ∈ |Y|`. If `f` is flat at `x`, then `G` is flat over `Z` at `y` if and only if
`(pullback f).obj G` is flat over `Z` at `x`. -/

/- Lemma 67.31.5 (2): Let `S` be a scheme. Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of
algebraic spaces over `S`. Let `G` be a quasi-coherent sheaf on `Y`. If `f` is surjective and
flat, then `G` is flat over `Z` if and only if `(pullback f).obj G` is flat over `Z`. -/

end AlgebraicGeometry.AlgebraicSpace.Modules
