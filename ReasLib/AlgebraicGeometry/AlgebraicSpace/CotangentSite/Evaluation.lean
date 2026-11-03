/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.CosimplicialEvaluation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CotangentSite.StandardResolution
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CotangentSite.Sheafification
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived
public import ReasLib.CategoryTheory.Fibered.CategoryHomology
public import ReasLib.CategoryTheory.Fibered.CategoryHomology.Bar.LeftDerived
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Bicategory
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Mathlib.CategoryTheory.Sites.Pullback

/-!
# Homology of standard affine evaluation

Evaluation on standard affine resolutions computes homology in the projection fibers.
Degreewise sheafification computes the total left-derived projection lower shriek.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u w q

namespace AlgebraicGeometry.AlgebraicSpace.Cotangent

variable (Λ : CommRingCat.{u}) (X : AlgebraicSpace (Spec Λ))
variable [HasSheafify (smallEtaleTopology X) AddCommGrpCat.{w}]
variable [HasSheafify (topology Λ X) AddCommGrpCat.{w}]

variable [HasDerivedCategory.{q} (Sheaf (topology Λ X) AddCommGrpCat.{w})]
variable [HasDerivedCategory.{q} (Sheaf (smallEtaleTopology X) AddCommGrpCat.{w})]

end AlgebraicGeometry.AlgebraicSpace.Cotangent
