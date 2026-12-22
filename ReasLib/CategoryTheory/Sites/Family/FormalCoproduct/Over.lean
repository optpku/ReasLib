/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Basic
public import ReasLib.CategoryTheory.Sites.Sigma
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Slice categories for formal coproducts over an object

A formal coproduct in `Over X` is an indexed family of arrows into `X`. Its localization
category is the disjoint union of the slice categories over the sources of those arrows.
The localization functor composes with the family arrows to land in `Over X`. A morphism
of formal coproducts induces a functor between the localization categories by reindexing
and composing with the corresponding component maps.

The two comparison functors identify this disjoint union with the disjoint union of the
iterated slices in `Over X`. The unit and counit are assembled from the canonical
equivalences on each component.
-/

@[expose] public section

universe w v u v' u'

namespace CategoryTheory.Limits.FormalCoproduct.Over

open Opposite _root_.CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] {X : C}

/-- The localization category of a formal coproduct of objects over a fixed target. -/
abbrev Site (K : FormalCoproduct.{w} (CategoryTheory.Over X)) :=
  Σ i : K.I, CategoryTheory.Over (K.obj i).left

/-- Localization composes each arrow to a family component with its arrow to the target. -/
def localization (K : FormalCoproduct.{w} (CategoryTheory.Over X)) :
    Site K ⥤ CategoryTheory.Over X :=
  CategoryTheory.Sigma.desc fun i => CategoryTheory.Over.map (K.obj i).hom

variable {K L : FormalCoproduct.{w} (CategoryTheory.Over X)}

/-- A family morphism induces component relocalization together with its index function. -/
def siteMap (f : K ⟶ L) : Site K ⥤ Site L :=
  CategoryTheory.Sigma.desc fun i =>
    CategoryTheory.Over.map (f.φ i).left ⋙
      CategoryTheory.Sigma.incl (C := fun j : L.I => CategoryTheory.Over (L.obj j).left) (f.f i)

/-- The componentwise comparison from iterated slices over a target to slices over the sources. -/
def iteratedForward (K : FormalCoproduct.{w} (CategoryTheory.Over X)) :
    (Σ i : K.I, CategoryTheory.Over (K.obj i)) ⥤ Site K :=
  CategoryTheory.Sigma.desc fun i =>
    (K.obj i).iteratedSliceEquiv.functor ⋙
      CategoryTheory.Sigma.incl (C := fun j : K.I => CategoryTheory.Over (K.obj j).left) i

/-- The componentwise inverse comparison from source slices to iterated slices over a target. -/
def iteratedBackward (K : FormalCoproduct.{w} (CategoryTheory.Over X)) :
    Site K ⥤ Σ i : K.I, CategoryTheory.Over (K.obj i) :=
  CategoryTheory.Sigma.desc fun i =>
    (K.obj i).iteratedSliceEquiv.inverse ⋙
      CategoryTheory.Sigma.incl (C := fun j : K.I => CategoryTheory.Over (K.obj j)) i

/-- The iterated-slice unit on the disjoint union is induced by the canonical component units. -/
def iteratedUnitIso (K : FormalCoproduct.{w} (CategoryTheory.Over X)) :
    𝟭 (Σ i : K.I, CategoryTheory.Over (K.obj i)) ≅ iteratedForward K ⋙ iteratedBackward K :=
  let sourceIncl :=
    CategoryTheory.Sigma.incl (C := fun j : K.I => CategoryTheory.Over (K.obj j).left)
  let iteratedIncl :=
    CategoryTheory.Sigma.incl (C := fun j : K.I => CategoryTheory.Over (K.obj j))
  let forwardComponents := fun i => (K.obj i).iteratedSliceEquiv.functor ⋙ sourceIncl i
  let backwardComponents := fun i => (K.obj i).iteratedSliceEquiv.inverse ⋙ iteratedIncl i
  CategoryTheory.Sigma.natIso fun i =>
    (iteratedIncl i).rightUnitor ≪≫ (iteratedIncl i).leftUnitor.symm ≪≫
      isoWhiskerRight (K.obj i).iteratedSliceEquiv.unitIso (iteratedIncl i) ≪≫
      Functor.associator _ _ _ ≪≫
      isoWhiskerLeft (K.obj i).iteratedSliceEquiv.functor
        (CategoryTheory.Sigma.inclDesc backwardComponents i).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight (CategoryTheory.Sigma.inclDesc forwardComponents i).symm
        (iteratedBackward K) ≪≫ Functor.associator _ _ _

/-- The iterated-slice counit on the disjoint union is induced by the canonical component counits. -/
def iteratedCounitIso (K : FormalCoproduct.{w} (CategoryTheory.Over X)) :
    iteratedBackward K ⋙ iteratedForward K ≅ 𝟭 (Site K) :=
  let sourceIncl :=
    CategoryTheory.Sigma.incl (C := fun j : K.I => CategoryTheory.Over (K.obj j).left)
  let iteratedIncl :=
    CategoryTheory.Sigma.incl (C := fun j : K.I => CategoryTheory.Over (K.obj j))
  let forwardComponents := fun i => (K.obj i).iteratedSliceEquiv.functor ⋙ sourceIncl i
  let backwardComponents := fun i => (K.obj i).iteratedSliceEquiv.inverse ⋙ iteratedIncl i
  CategoryTheory.Sigma.natIso fun i =>
    (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight (CategoryTheory.Sigma.inclDesc backwardComponents i)
        (iteratedForward K) ≪≫ Functor.associator _ _ _ ≪≫
      isoWhiskerLeft (K.obj i).iteratedSliceEquiv.inverse
        (CategoryTheory.Sigma.inclDesc forwardComponents i) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight (K.obj i).iteratedSliceEquiv.counitIso (sourceIncl i) ≪≫
      (sourceIncl i).leftUnitor ≪≫ (sourceIncl i).rightUnitor.symm

end CategoryTheory.Limits.FormalCoproduct.Over
