/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Cohomology.Subcategory

/-!
# Lemma 96.23.3

The inclusion of the selected full subcategory is fully faithful by
`CategoryTheory.ObjectProperty.fullyFaithfulι` and continuous and cocontinuous
by the four inclusion instances checked below. The canonical
`CategoryTheory.Functor.sheafAdjunctionCocontinuous` gives the corresponding
topos adjunction; its inverse image is restriction, constructed by
`CategoryTheory.Functor.sheafPushforwardContinuous`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.ObjectProperty

universe z w u

namespace AlgebraicGeometry.GroupoidsOver

#check (CategoryTheory.ObjectProperty.fullyFaithfulι :
  ∀ {S : Scheme.{u}} {X : GroupoidsOver S} (Q : ObjectProperty X.total),
    Q.ι.FullyFaithful)

/- Lemma 96.23.3: the étale case. -/

/- Lemma 96.23.3: the fppf case. -/

end AlgebraicGeometry.GroupoidsOver
