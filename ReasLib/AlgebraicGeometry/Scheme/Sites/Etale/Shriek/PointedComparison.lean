/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Sites.Sheafification
public import ReasLib.Algebra.Category.AddCommGrp.Pointed
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.LocallyQuasiFinite
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk.Coproduct
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk.SkyscraperProduct
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Pointed
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.Pointed
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.UpperShriek.Pointed
public import ReasLib.CategoryTheory.Sites.Point.PointedForgetful

/-!
# Coefficient comparisons for pointed shriek functors

Forgetting abelian coefficients gives lower and upper shriek comparisons compatible with their fibre descriptions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.GeometricPoint
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X Y : Scheme.{u}}
variable (f : X ⟶ Y) [LocallyQuasiFinite f]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify Y.smallEtaleTopology Pointed.{u}]

end AlgebraicGeometry.Scheme.Etale

end
