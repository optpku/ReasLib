/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Hom
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 8.12.10 -- Inverse-image/direct-image Hom functor

The source statement is owned by the neutral heterogeneous API
`CategoryTheory.CartesianBasedFunctor.PushforwardHom.functor`. Its construction composes the
stackification universal property with the canonical pushforward-pullback Hom functor; the
bundled `StackOver.InverseImage.homFunctor` is an application-facing companion.
-/

namespace CategoryTheory

/- The deterministic data owner sends morphisms out of a chosen inverse-image stack to
morphisms from the original stack into the pulled-back target stack. -/

/- Before bundling an inverse-image stack, the same construction is available for independent
total-category universes as a composite of the two canonical cartesian Hom functors. -/

/- Lemma 8.12.10 (04WK): the canonical inverse-image/direct-image Hom functor is an
equivalence of morphism categories. -/

end CategoryTheory
