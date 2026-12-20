/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Topology.Sets.Opens
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ZariskiSite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Atlas.Input
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Subspace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ZariskiCover.Basic

/-! # The small Zariski site and the opens of the point space -/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace OpenSubspace

/-- The object of the small Zariski site determined by an open subspace. -/
def toSite {S : Scheme.{u}} {X : AlgebraicSpace S} (U : OpenSubspace X) :
    smallZariskiSite X :=
  MorphismProperty.Over.mk ⊤ U.ι U.isOpenImmersion

/-- The structural morphism of the site object of an open subspace is its inclusion. -/
theorem toSite_hom {S : Scheme.{u}} {X : AlgebraicSpace S} (U : OpenSubspace X) :
    U.toSite.hom = U.ι :=
  rfl

/-- The open subspace determined by an object of the small Zariski site. -/
def ofSite {S : Scheme.{u}} {X : AlgebraicSpace S} (U : smallZariskiSite X) :
    OpenSubspace X where
  X := U.left
  ι := U.hom
  isOpenImmersion := U.prop

/-- The inclusion of the open subspace of a site object is its structural morphism. -/
theorem ofSite_ι {S : Scheme.{u}} {X : AlgebraicSpace S} (U : smallZariskiSite X) :
    (ofSite U).ι = U.hom :=
  rfl

end OpenSubspace

end AlgebraicGeometry.AlgebraicSpace
