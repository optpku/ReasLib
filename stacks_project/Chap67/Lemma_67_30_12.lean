/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeTheoreticImage.Flat
import StacksCheckRecall

/-!
# Flat base change of scheme-theoretic images

Scheme-theoretic images of quasi-compact morphisms of algebraic spaces commute
with inverse image along a flat morphism.
-/

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace IsSchemeTheoreticImage

/- Lemma 67.30.12: Let `S` be a scheme. Let `f : X ⟶ Y` be a flat morphism of
algebraic spaces over `S`. Let `g : V ⟶ Y` be a quasi-compact morphism of
algebraic spaces. If `ι : Z ⟶ Y` is a scheme-theoretic image of `g`, then
`inverseImageι f ι` is a scheme-theoretic image of `pullback.snd g f`. In
particular the scheme-theoretic image of `V ×_Y X ⟶ X` equals `f⁻¹Z`. -/

/- Scheme-theoretic images of quasi-compact morphisms commute with pullback along
a flat morphism, as a statement about chosen pullbacks. -/

end IsSchemeTheoreticImage

namespace Hom

/- The kernel of `pullback.snd g f` equals the kernel of the closed inverse image
of the kernel-subscheme of a quasi-compact morphism `g` along a flat morphism
`f`. -/

end Hom

end AlgebraicGeometry.AlgebraicSpace
