/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

-- Import decisions:
-- * `Groupoids.Basic` is public because `toGroupoids` exposes the bundled groupoid-fibred owner.
-- * `DiscreteFibration.Fibers` is public because the object property exposes
--   `IsDiscreteFibration` and its groupoid-fibred refinement.
public import ReasLib.CategoryTheory.Fibered.Groupoids.Bicategory
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Fibers
import Mathlib.Tactic.CrossRefAttribute

/-!
# The bicategory of categories fibred in sets

The full subbicategory of based categories whose projection is a discrete fibration,
together with its object constructors and canonical forgetful views.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open Bicategory
open ObjectProperty
open scoped Bicategory

/-
The suitable owner is the direct full sub-`2`-category of `BasedCategory C` selected by
`Functor.IsDiscreteFibration X.p`. Fullness retains the canonical based functors and based
natural transformations over `C`, while the object predicate gives the groupoid-fibred refinement
through `toGroupoids`. Strict discreteness is deliberately not declared invariant under arbitrary
equivalence over `C`: the equivalence-invariant essentially-discrete layer is
`FiberedCategoryOver.Setoids`.
-/

variable {C : Type u} [Category.{v} C]

namespace BasedCategory

/-- The object property on `BasedCategory C` selecting projections fibred in sets. -/
abbrev isFiberedInSets (C : Type u) [Category.{v} C] :
    ObjectProperty (BasedCategory.{vS, w} C) :=
  fun X ↦ Functor.IsDiscreteFibration X.p

/- The implication delegates to the canonical discrete-fibration owner. Its supplied
`homLiftNonempty` and `homLiftSubsingleton` fields provide the actual lift and uniqueness data;
`toInGroupoids` packages those into the groupoid-fibred projection without introducing a new
existence witness or changing the caller's projection. -/

/-
There is deliberately no `ObjectProperty.IsClosedUnderEquivalences` instance here. Already over
the terminal base, the terminal category is equivalent to a thin groupoid with two distinct but
uniquely isomorphic objects; only the former is strictly discrete. Thus an equivalence of based
categories can preserve the associated set-valued presheaf without preserving
`Functor.IsDiscreteFibration` on the nose.
-/

end BasedCategory

set_option linter.checkUnivs false in
/-- The `2`-category of categories fibred in sets over `C`
consists of based categories over `C` whose projection is a discrete fibration. The two
total-category universes are deliberately independent although the carrier sort records only
their maximum. -/
@[stacks 04S8 "(1) categories fibred in sets over a base"]
abbrev FiberedCategoryOver.Sets (C : Type u) [Category.{v} C] :=
  ((BasedCategory.isFiberedInSets C :
    ObjectProperty (BasedCategory.{vS, w} C))).FullSubbicategory

namespace FiberedCategoryOver.Sets

variable (C) in
/-- The canonical strict inclusion into the ambient `2`-category of based categories. It is the
single structured facade for forgetting objects, `1`-morphisms, and `2`-morphisms to their
based-category representations. -/
abbrev toBased : StrictPseudofunctor
    (FiberedCategoryOver.Sets C) (BasedCategory.{vS, w} C) :=
  ObjectProperty.FullSubbicategory.ι _

/-- Build a bundled category fibred in sets over `C` from a functor to `C`. -/
def ofFunctor
    {S : Type w} [Category.{vS} S] (p : S ⥤ C) [h : Functor.IsDiscreteFibration p] :
    FiberedCategoryOver.Sets C :=
  ⟨BasedCategory.ofFunctor p, h⟩

/- Axiom audit: the total category and projection of `ofFunctor p` are explicitly those of
`BasedCategory.ofFunctor p`; its owner-membership field is the supplied discrete-fibration
instance. -/

/-- The underlying based category over `C`. -/
abbrev toBasedCategory (X : FiberedCategoryOver.Sets C) : BasedCategory.{vS, w} C :=
  X.1

/-- The total category of a bundled category fibred in sets over `C`. -/
abbrev total (X : FiberedCategoryOver.Sets C) :=
  X.toBasedCategory.obj

/-- The projection functor of a bundled category fibred in sets over `C`. -/
abbrev p (X : FiberedCategoryOver.Sets C) :=
  X.toBasedCategory.p

/- Proof strategy: unfold `ofFunctor`, `FiberedCategoryOver.Sets.p`, and
`BasedCategory.ofFunctor`; the stored projection is definitionally `p`. -/

/-- Canonical coercion to the direct ambient based-category API. -/
instance coeBasedCategory : CoeOut (FiberedCategoryOver.Sets C) (BasedCategory.{vS, w} C) where
  coe X := X.toBasedCategory

/-- The projection functor of a bundled category fibred in sets is fibred in sets. This named
instance exposes the owner property to downstream fiber and cartesian-lift inference. -/
instance projectionInSets (X : FiberedCategoryOver.Sets C) :
    Functor.IsDiscreteFibration X.p := X.property

/- Proof strategy: for each pair `X Y`, obtain groupoidality of the ambient based-functor hom
from `BasedFunctor.homGroupoid` and the groupoid-fibred structure of `Y.p`, then transport it
through `Bicategory.InducedBicategory.homGroupoid`. -/

end FiberedCategoryOver.Sets

end CategoryTheory
