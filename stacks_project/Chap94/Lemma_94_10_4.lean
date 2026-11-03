/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable.Property.FiberIsoClasses
import StacksCheckRecall

/-!
# Properties of setoid-fibration morphisms versus iso-class maps

A 1-morphism of categories fibred in setoids over `(Sch/S)_fppf` has a morphism
property `P` in the Definition 94.10.1 sense if and only if the induced map of
fiberwise isomorphism-class presheaves has `P` in the Bootstrap 80.4.1 sense.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry FiberedCategoryOver
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.Groupoids.Hom

/- Lemma 94.10.4: let `S` be an object of `Sch_fppf`. Let `P` be as in
Definition 94.10.1. Let `f : X ⟶ Y` be a 1-morphism of categories fibred in
setoids over `(Sch/S)_fppf`. Let `F` and `G` be `Type u` presentations of the
presheaves of fiberwise isomorphism classes `Functor.fiberIsoClassPresheaf X.p`
and `Functor.fiberIsoClassPresheaf Y.p`, identified after `uliftFunctor`, and
let `a : F ⟶ G` be the corresponding map of presheaves, so that
`BasedFunctor.fiberIsoClassMap (toBasedFunctor f)` matches `a` after whiskering
by `uliftFunctor`. If `a` is representable by algebraic spaces, then `a` has
property `P` in the Bootstrap 80.4.1 sense if and only if `f` has property `P`
in the Definition 94.10.1 sense. -/

end AlgebraicGeometry.Groupoids.Hom
