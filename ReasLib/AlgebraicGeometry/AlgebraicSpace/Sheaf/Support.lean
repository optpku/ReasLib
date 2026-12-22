/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Stalk
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationRestriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.AdditiveAdjunction

/-!
# Geometric stalks and support of abelian sheaves

Geometric stalks are inverse images along geometric points followed by sections over their
source spectra. The support consists of points with a nonzero geometric stalk.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.Limits

noncomputable section

universe u v

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

/-- The underlying type-valued presheaf of an abelian sheaf on `X_étale`. -/
def abelianTypePresheaf (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{v}) :
    (smallEtaleSite X)ᵒᵖ ⥤ Type v :=
  F.obj ⋙ forget AddCommGrpCat.{v}

/-- The support of an abelian sheaf on the small étale site, as the points of `|X|` admitting a
geometric point with nonzero geometric stalk. -/
def abelianSheafSupport (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{v}) :
    Set (Points X) :=
  {x | ∃ xbar : GeometricPoint X,
    xbar.image = x ∧ ¬ Subsingleton (GeometricPoint.stalk xbar (abelianTypePresheaf F))}

/-- Membership in the étale abelian-sheaf support is existence of a geometric point over the
point with nonzero geometric stalk. -/
theorem mem_abelianSheafSupport_iff_typeStalk (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{v})
    (x : Points X) :
    x ∈ abelianSheafSupport F ↔
      ∃ xbar : GeometricPoint X,
        xbar.image = x ∧ ¬ Subsingleton (GeometricPoint.stalk xbar (abelianTypePresheaf F)) := by
  rfl

end AlgebraicGeometry.AlgebraicSpace
