/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Equivalence
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.YonedaEvaluation.Basic
public import ReasLib.CategoryTheory.Fibered.Cleavage.SliceSection
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Identity
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Diagonal
public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Diagram
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Evaluation.At.Basic
public import ReasLib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.StrongTrans.ToIndexed
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Coherence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.OfPresheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Topology
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits

/-!
# Sheafification on the inherited fppf site

For a category fibered in groupoids over a base scheme, this module constructs
sheafification of presheaves of abelian groups for the inherited fppf topology,
in any coefficient universe that bounds the site. The construction transports
sheafification from an equivalent small model of the site.

In particular, the inclusion of abelian sheaves into abelian presheaves has
sheafification as a left adjoint.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory

noncomputable section

universe u v w z

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}

private theorem hasSheafify_addCommGrpCat_of_univLE
    {C : Type v} [Category.{w} C] (J : GrothendieckTopology C)
    [UnivLE.{max v w, z}] : HasSheafify J AddCommGrpCat.{z} := by
  have : Small.{z} C :=
    @Small.trans_univLE.{max v w, z, v} C (small_max.{w} C) inferInstance
  have : LocallySmall.{z} C :=
    ⟨fun U V => @Small.trans_univLE.{max v w, z, w} (U ⟶ V)
      (small_max.{v} (U ⟶ V)) inferInstance⟩
  let e : C ≌ SmallModel.{z} C := equivSmallModel C
  exact e.hasSheafify J (e.inverse.inducedTopology J) AddCommGrpCat.{z}

/-- Sheafification of abelian sheaves on the inherited fppf site. -/
instance inheritedFppfTopology_hasSheafify (Z : GroupoidsOver S) [UnivLE.{u + 1, z}] :
    HasSheafify (inheritedFppfTopology Z) AddCommGrpCat.{z} :=
  hasSheafify_addCommGrpCat_of_univLE _

/-- The inclusion of abelian sheaves into presheaves on the inherited fppf
site admits a left adjoint at any coefficient universe bounding the site. -/
instance (priority := 1100) inheritedFppfTopology_hasWeakSheafify (Z : GroupoidsOver S)
    [UnivLE.{u + 1, z}] :
    HasWeakSheafify (inheritedFppfTopology Z) AddCommGrpCat.{z} :=
  HasSheafify.isRightAdjoint

end AlgebraicGeometry.AlgebraicStack
