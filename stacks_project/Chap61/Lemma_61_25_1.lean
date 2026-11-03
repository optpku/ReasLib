/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.AffineIndEtaleClosedImmersion

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme.ProEt

noncomputable section

universe u

variable {X Z : Scheme.{u}} [IsAffine X] [IsAffine Z] (i : Z ⟶ X) [IsClosedImmersion i]

/- Lemma 61.25.1 (1): the base change functor `u` sending `U` to `U ×_X Z` is
continuous on the affine ind-étale sites. -/

/- Lemma 61.25.1 (2): `u` has a fully faithful left adjoint `v`. -/

/- Lemma 61.25.1 (2): full faithfulness of the constructed left adjoint. -/

/- Lemma 61.25.1 (3): for `V` in the affine ind-étale site of `Z`, the morphism
`V ⟶ v(V)` is a closed immersion. -/

/- Lemma 61.25.1 (4): the closed immersion identifies `V` with
`u(v(V)) = v(V) ×_X Z`. -/

/- Lemma 61.25.1 (4): the comparison square is a pullback. -/

/- Lemma 61.25.1 (5): every point of `v(V)` specializes to a point of `V`. -/

/- Lemma 61.25.1 (6): the functor `v` is cocontinuous. -/

/- Lemma 61.25.1 (7): the functor `v` sends covering families to covering
families. -/

