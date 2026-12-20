/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction

set_option backward.isDefEq.respectTransparency false

/-!
# Pullback on small pro-étale sites

The small pro-étale site is a morphism-property full subcategory. This leaf
gives its base-change functor through Mathlib's generic over-category
pullback construction.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {S T : Scheme.{u}}

/-- Base change along `f` on the small pro-étale sites of schemes. -/
noncomputable abbrev smallProetalePullback (f : T ⟶ S) :
    S.ProEt ⥤ T.ProEt :=
  MorphismProperty.Over.pullback @WeaklyEtale ⊤ f

end AlgebraicGeometry.Scheme
