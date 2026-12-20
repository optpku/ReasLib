/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Sites.TopologyComparison.Situation
public import ReasLib.CategoryTheory.Sites.Cohomology.Objectwise
public import ReasLib.CategoryTheory.Sites.Sheafification.FreeAbelianYoneda.Pullback
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Cohomology comparisons for an exact inverse image

The generic map is built from the exact-functor action on `Ext`, the canonical pullback of the
free abelian representable, and a coefficient morphism.  The topology-comparison specialization
uses the adjunction counit, so its source is an arbitrary fine-topology sheaf; membership in the
selected coefficient family is used only by the later injectivity theorem.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.GrothendieckTopology
open CategoryTheory.Sheaf

noncomputable section

universe u v w z

namespace CategoryTheory.Sheaf.Cohomology

variable {C : Type u} [Category.{v} C]

/-- The universe-heterogeneous objectwise cohomology map induced by an exact inverse image.
The representing object is the universe-raised free abelian Yoneda sheaf, so the site universe
and the output universe of `Ext` remain independent. -/
@[stacks 0EZC "universe-heterogeneous exact inverse-image cohomology map"]
noncomputable def mapOfExactPullback
    {J K : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{max w v}]
    [HasSheafify K AddCommGrpCat.{max w v}]
    [HasExt.{z} (Sheaf J AddCommGrpCat.{max w v})]
    [HasExt.{z} (Sheaf K AddCommGrpCat.{max w v})]
    (P : Sheaf J AddCommGrpCat.{max w v} ⥤ Sheaf K AddCommGrpCat.{max w v})
    [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    (e : GrothendieckTopology.FreeAbelianYoneda.ULift.obj.{w} K U ≅
      P.obj (GrothendieckTopology.FreeAbelianYoneda.ULift.obj.{w} J U))
    {F : Sheaf J AddCommGrpCat.{max w v}}
    (target : Sheaf K AddCommGrpCat.{max w v}) (c : P.obj F ⟶ target) (p : ℕ) :
    (Sheaf.cohomologyOverPresheafFunctor J
      (uliftYoneda.{w}.obj U) p).obj F ⟶
      (Sheaf.cohomologyOverPresheafFunctor K
        (uliftYoneda.{w}.obj U) p).obj target :=
  AddCommGrpCat.ofHom <|
    ((Abelian.Ext.mk₀ c).postcomp
      (GrothendieckTopology.FreeAbelianYoneda.ULift.obj.{w} K U) (add_zero p)).comp
      (((Abelian.Ext.mk₀ e.hom).precomp (P.obj F) (zero_add p)).comp
        (P.mapExtAddHom
          (GrothendieckTopology.FreeAbelianYoneda.ULift.obj.{w} J U) F p))

end CategoryTheory.Sheaf.Cohomology

namespace CategoryTheory.GrothendieckTopology.TopologyComparison.Cohomology

variable {C : Type u} [Category.{v} C]
variable {τ τ' : GrothendieckTopology C}

/-- Classes in the target of `edgeMap` that vanish on a covering of the terminal slice
object. -/
@[stacks 0EZC "universe-heterogeneous topology-comparison locally zero class"]
def locallyZero
    (τ' : GrothendieckTopology C) (X : C)
    [HasSheafify (τ.over X) AddCommGrpCat.{max u v}]
    [HasExt.{z} (Sheaf (τ.over X) AddCommGrpCat.{max u v})]
    (F : Sheaf (τ.over X) AddCommGrpCat.{max u v}) (p : ℕ)
    (ξ : Sheaf.cohomologyOverObject F (Over.mk (𝟙 X)) p) : Prop :=
  Presheaf.IsLocallyZero (τ'.over X)
    (Sheaf.uliftCohomologyPresheaf (τ.over X) F p) ξ

end CategoryTheory.GrothendieckTopology.TopologyComparison.Cohomology
