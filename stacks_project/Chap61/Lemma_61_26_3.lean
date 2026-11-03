/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.ExtensionByZero
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open AlgebraicGeometry

noncomputable section

universe u w

namespace AlgebraicGeometry.Scheme.ProEt

/- Lemma 61.26.3: if `j : U ⟶ X` is a weakly étale morphism of schemes,
`i : Z ⟶ X` is a closed immersion such that `pullback j i` is empty, and
`V` is an affine object of `X.ProEt` such that every point of `V` specializes
to a point of `pullback i V.hom`, then
`IsZero (((abelianExtensionByZero j).obj F).obj.obj (op V))` for every
abelian sheaf `F` on `U.ProEt`. -/

end AlgebraicGeometry.Scheme.ProEt
