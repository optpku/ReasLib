/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

-- Import decisions:
-- * `Bicategory.Equivalence` is public because the repleteness instance exposes
--   `ObjectProperty.IsClosedUnderEquivalences`.
-- * `Groupoids.Basic` is public because `toGroupoids` exposes its owner.
-- * `InSetoids` is public because it supplies the intrinsic projection predicate.
import ReasLib.CategoryTheory.Bicategory.Equivalence.Calculus.Equality
public import ReasLib.CategoryTheory.Bicategory.Equivalence.OnHom
public import ReasLib.CategoryTheory.Bicategory.Equivalence.Pseudofunctor.Mapping
public import ReasLib.CategoryTheory.Bicategory.Equivalence.ObjectProperty
public import ReasLib.CategoryTheory.Fibered.Groupoids.Bicategory
public import ReasLib.CategoryTheory.Fibered.InSetoids.Basic
public import ReasLib.CategoryTheory.Fibered.StronglyCartesian.Comparison
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Fibers
import Mathlib.Tactic.CrossRefAttribute

/-!
# The bicategory of categories fibred in setoids

The replete full subbicategory of based categories whose projections are fibred in setoids.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open Bicategory
open ObjectProperty
open scoped Bicategory

/-
The root owner is the full subbicategory of `BasedCategory C` selected by
`Functor.IsFibered.InSetoids X.p`, not a nested subtype of groupoid-fibred categories. Its
inherited `1`-morphisms are based functors over `C`; thin setoid fibres make each hom-category
thin, while the groupoid part makes it locally groupoidal.
-/

variable {C : Type u} [Category.{v} C]

namespace BasedCategory

/-- The object property on `BasedCategory C` selecting projections fibred in setoids. -/
abbrev isFiberedInSetoids (C : Type u) [Category.{v} C] :
    ObjectProperty (BasedCategory.{vS, w} C) :=
  fun X ↦ Functor.IsFibered.InSetoids X.p

/- Proof strategy: apply `Functor.IsFibered.InSetoids.toInGroupoids` to each projection. -/

/- Proof strategy: transport the groupoid-fibration component along the based equivalence and
transport faithfulness in both directions through its quasi-inverse. -/

/- Proof strategy: apply `inSetoids_iff_of_equivalence` in the forward direction. -/

end BasedCategory

set_option linter.checkUnivs false in
/-- The `2`-category of categories fibred in setoids over `C` consists of based categories whose projection
is fibred in setoids. The independent object and hom universes of the total categories are
retained even though the carrier sort sees only their maximum. -/
@[stacks 02Y1 "(1) categories fibred in setoids over a base"]
abbrev FiberedCategoryOver.Setoids (C : Type u) [Category.{v} C] :=
  ((BasedCategory.isFiberedInSetoids C : ObjectProperty (BasedCategory.{vS, w} C))).FullSubbicategory

namespace FiberedCategoryOver.Setoids

variable (C) in
/-- The canonical strict inclusion into the ambient `2`-category of based categories. It is the
single structured facade for forgetting objects, `1`-morphisms, and `2`-morphisms to their
based-category representations. -/
abbrev toBased : StrictPseudofunctor
    (FiberedCategoryOver.Setoids C) (BasedCategory.{vS, w} C) :=
  ObjectProperty.FullSubbicategory.ι _

/- Axiom audit: `toFibered` introduces no new data choice. Its non-Prop object, morphism, and
`2`-morphism actions are inherited from the two canonical forgetful strict pseudofunctors;
their `sorryAx` dependencies are confined to Prop-valued membership, hom-property, and
coherence fields. -/

/-- Build a bundled category fibred in setoids over `C` from a functor to `C`. -/
def ofFunctor
    {S : Type w} [Category.{vS} S] (p : S ⥤ C) [h : Functor.IsFibered.InSetoids p] :
    FiberedCategoryOver.Setoids C :=
  ⟨BasedCategory.ofFunctor p, h⟩

/- Axiom audit: the total category and projection of `ofFunctor p` are explicitly those of
`BasedCategory.ofFunctor p`; its owner-membership field is the supplied setoid-fibration
instance. -/

/-- The underlying based category over `C`. -/
abbrev toBasedCategory (X : FiberedCategoryOver.Setoids C) : BasedCategory.{vS, w} C :=
  X.1

/-- The total category of a bundled category fibred in setoids over `C`. -/
abbrev total (X : FiberedCategoryOver.Setoids C) :=
  X.toBasedCategory.obj

/-- The projection functor of a bundled category fibred in setoids over `C`. -/
abbrev p (X : FiberedCategoryOver.Setoids C) :=
  X.toBasedCategory.p

/- Proof strategy: unfold `ofFunctor`, `FiberedCategoryOver.Setoids.p`, and
`BasedCategory.ofFunctor`; the stored projection is definitionally `p`. -/

/-- Canonical coercion to the direct ambient based-category API. -/
instance coeBasedCategory : CoeOut (FiberedCategoryOver.Setoids C) (BasedCategory.{vS, w} C) where
  coe X := X.toBasedCategory

/-- The projection functor of a bundled category fibred in setoids is fibred in setoids. -/
instance projectionInSetoids (X : FiberedCategoryOver.Setoids C) :
    Functor.IsFibered.InSetoids X.p := X.property

/- Proof strategy: each vertical based natural-transformation component is identified by
faithfulness of the target projection. -/

/- Proof strategy: use the groupoid-fibred structure of the target projection in each ambient
based-functor hom category. -/

end FiberedCategoryOver.Setoids

end CategoryTheory
