/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Finite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Diagonal
public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Diagram
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Evaluation.At.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso
public import ReasLib.CategoryTheory.Fibered.BasedCategory.InGroupoids.PseudoPullback
public import ReasLib.CategoryTheory.Category.ULift
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Fibers
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Equivalence
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Slice
public import ReasLib.CategoryTheory.Fibered.InSets.Bicategory
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.StrongTrans.ToIndexed
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Coherence
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.OfPresheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Precomposition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Unramified
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.LocallyQuasiFinite
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Cospan.Basic.Modification
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Map.Comparison
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Map.CospanTransform
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Map.Projection
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Map.TwoCell

/-!
# Automorphism group algebraic spaces of field-valued points

For a field-valued point `p : Spec(k) ⟶ X` of a category fibred in groupoids
over `S`, the automorphism group object `G` is the Isom 2-fibre product
`Isom_X(p, p)`, with structure morphism to `Spec(k)`. A morphism property of
algebraic spaces over `S` is invariant under ground field extensions when it is
unchanged by base change along `FieldExtension.specMap`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open FiberedCategoryOver.Groupoids
open CategoryTheory.Limits
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace FieldValuedPoint

end FieldValuedPoint

namespace automorphismGroup

end automorphismGroup

/-- A morphism property of algebraic spaces over `S` is invariant under ground
field extensions if it is unchanged by base change along
`Spec(K) ⟶ Spec(k)`. -/
class IsInvariantUnderGroundFieldExtension {S : Scheme.{u}}
    (P : MorphismProperty (AlgebraicSpace S)) : Prop where
  /-- `P` holds for a morphism to `Spec(k)` if and only if it holds after base
  change along `FieldExtension.specMap k K`. -/
  iff_groundFieldExtension {k K : Type u} [Field k] [Field K] [Algebra k K]
      {σk : Spec (.of k) ⟶ S} {σK : Spec (.of K) ⟶ S}
      (hσ : FieldExtension.specMap k K ≫ σk = σK)
      {X XK : AlgebraicSpace S}
      {f : X ⟶ AlgebraicSpace.ofOver (Over.mk σk)}
      {g : XK ⟶ AlgebraicSpace.ofOver (Over.mk σK)} {h : XK ⟶ X}
      (sq : IsPullback g h
        (AlgebraicSpace.ofOverHomMk (FieldExtension.specMap k K) hσ) f) :
      P f ↔ P g

/-- Invariance under ground field extensions means `P f ↔ P g` on every
base-change square along `FieldExtension.specMap`. -/
theorem IsInvariantUnderGroundFieldExtension.iff {S : Scheme.{u}}
    {P : MorphismProperty (AlgebraicSpace S)}
    [IsInvariantUnderGroundFieldExtension P] {k K : Type u} [Field k]
    [Field K] [Algebra k K] {σk : Spec (.of k) ⟶ S}
    {σK : Spec (.of K) ⟶ S} (hσ : FieldExtension.specMap k K ≫ σk = σK)
    {X XK : AlgebraicSpace S} {f : X ⟶ AlgebraicSpace.ofOver (Over.mk σk)}
    {g : XK ⟶ AlgebraicSpace.ofOver (Over.mk σK)} {h : XK ⟶ X}
    (sq : IsPullback g h
      (AlgebraicSpace.ofOverHomMk (FieldExtension.specMap k K) hσ) f) :
    P f ↔ P g :=
  IsInvariantUnderGroundFieldExtension.iff_groundFieldExtension hσ sq

namespace automorphismGroup

namespace HasAt

end HasAt

end automorphismGroup

namespace automorphismGroup

namespace IsIsoAt

end IsIsoAt

end automorphismGroup

end AlgebraicGeometry.AlgebraicStack
