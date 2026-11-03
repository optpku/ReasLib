/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.BaseChange
import StacksCheckRecall

/-!
# Base change of local tests of morphisms of locally countably indexed formal algebraic spaces

If `P` is a local property of morphisms of `WAdm^count` which is stable under
base change, then the equivalent tests of Lemma 87.21.3 pass from
`f : X ⟶ Y` to the projection `pullback.snd f g : X ×_Y Z ⟶ Z`.
The chosen-site formulation assumes `ChosenBigSite.IsSizeClosed 𝒮` to express
the ambient big-site convention: bounded-size schemes and countable
coproducts needed for the affine constructions are represented in the site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ChosenBigFppfSite TopologicalRing

universe u v

namespace AlgebraicGeometry.IsLocallyCountablyIndexed

/- Lemma 87.21.7: Let `S` be a scheme. Let `P` be a local property of morphisms
of `WAdm^count` which is stable under base change. Let `f : X ⟶ Y` and
`g : Z ⟶ Y` be morphisms of locally countably indexed formal algebraic spaces
over `S`. If `f` satisfies the equivalent conditions of Lemma 87.21.3, then so
does `pullback.snd f g : X ×_Y Z ⟶ Z`. The chosen-site size-closure premise
records the ambient big-site convention for the required affine constructions. -/

end AlgebraicGeometry.IsLocallyCountablyIndexed
