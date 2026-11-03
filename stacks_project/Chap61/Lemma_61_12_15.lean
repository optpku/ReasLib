/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.ChosenPresentation.Big
import ReasLib.CategoryTheory.Limits.Over.CartesianSquare

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open AlgebraicGeometry
open scoped MorphismOfTopoiIn

noncomputable section

universe u v

namespace AlgebraicGeometry.ChosenBigProetaleSite

/- Lemma 61.12.15 (1): postcomposition on chosen big pro-étale slices is
cocontinuous. -/

/- Lemma 61.12.15 (2): postcomposition has a continuous right adjoint given by
pullback along `f`. -/

/- Lemma 61.12.15 (3): postcomposition and pullback induce the same morphism of
topoi from the big pro-étale topos of `T` to that of `S`. -/

/- Lemma 61.12.15 (4): inverse image is computed by evaluating on the same
object viewed over `S`. -/

/- Lemma 61.12.15 (5): direct image is computed by evaluating on the fibre
product over `T`. -/

/- Lemma 61.12.15 (6): inverse image has a left adjoint given by lower
shriek. -/

/- Lemma 61.12.15 (7): lower shriek preserves fibre products. -/

/- Lemma 61.12.15 (8): lower shriek preserves equalizers. -/

end AlgebraicGeometry.ChosenBigProetaleSite
