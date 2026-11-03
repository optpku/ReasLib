/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.PullbackSections
import StacksCheckRecall

/-!
# Lemma 61.16.2

On an affine weakly contractible object of the small pro-étale site, sections of
the Type-valued inverse image along `smallProetalePullback` are the colimit of
sections of the original sheaf along morphisms over the target.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme
open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProEt

/- Lemma 61.16.2: if `f : X ⟶ Y` is a morphism of schemes and `F` is a sheaf of
sets on `Y.ProEt`, then for an affine weakly contractible object `W` of
`X.ProEt` one has `f_small⁻¹ F(W) = colim_{W ⟶ V} F(V)`, where the colimit runs
over morphisms `W ⟶ V` over `Y` with `V` in `Y.ProEt`. -/

end AlgebraicGeometry.Scheme.ProEt
