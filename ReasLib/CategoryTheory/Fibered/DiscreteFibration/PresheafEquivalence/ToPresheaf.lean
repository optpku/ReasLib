/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.InSets.Bicategory
public import ReasLib.CategoryTheory.Fibered.InSets.Hom
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.FullSubbicategory
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.FiberObject.Map

/-!
# Straightening discrete fibrations

This leaf packages fiber-object presheaves into the functor from categories
fibred in sets to set-valued presheaves and exposes its pointwise API.
-/

@[expose] public section

universe w u v uS vS

namespace CategoryTheory

open Opposite

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Sets

/- Axiom audit: object and component functions are explicit. The `sorryAx` dependency is confined
to naturality and functor-law proofs. -/

/- Proof strategy: unfold only the object projection of `toPresheaf`. -/

/- Proof strategy: unfold the map and component projections of `toPresheaf`; it delegates to
`BasedFunctor.fiberObjectMap`, whose component stores exactly this object function. -/

/- Proof strategy: apply `toPresheaf.map.app` and evaluate `TypeCat.ofHom`. -/

/- Proof strategy: evaluate the naturality equation of `(toPresheaf C).map F` at `x`,
then rewrite its two restriction maps by `fiberObjectPresheaf.map_apply` and its two components by
`toPresheaf.map.app_apply`. -/

end FiberedCategoryOver.Sets

end CategoryTheory
