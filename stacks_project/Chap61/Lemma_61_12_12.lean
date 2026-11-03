/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.ChosenPresentation.SmallToBig

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open AlgebraicGeometry
open scoped MorphismOfTopoiIn

noncomputable section

universe u v

namespace AlgebraicGeometry.ChosenBigProetaleSite

/- Lemma 61.12.12 (1): the relocalization functor is cocontinuous. -/

/- Lemma 61.12.12 (2): the relocalization induces a morphism from the small
pro-étale topos of `T` to the big pro-étale slice topos over `S`. -/

/- Lemma 61.12.12 (3): inverse image is computed by evaluating on the same
object viewed over `S`. -/

/- Lemma 61.12.12 (4): lower shriek is left adjoint to inverse image. -/

/- Lemma 61.12.12 (5): lower shriek preserves fibre products. -/

/- Lemma 61.12.12 (6): lower shriek preserves equalizers. -/

end AlgebraicGeometry.ChosenBigProetaleSite
