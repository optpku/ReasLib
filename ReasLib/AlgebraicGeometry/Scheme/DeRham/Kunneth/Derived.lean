/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Kunneth.Smooth
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.DerivedPushforward
public import ReasLib.AlgebraicGeometry.Scheme.Module.DifferentialOperator.Derived.GlobalCupProduct.Affine
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Kunneth.Comparison

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ComplexShape
open AlgebraicGeometry.Scheme.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham.Kunneth

variable {S X Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)

section Global

end Global

end AlgebraicGeometry.Scheme.DeRham.Kunneth

namespace AlgebraicGeometry.Scheme.DeRham.Kunneth

variable {A : CommRingCat.{u}} {X Y : Scheme.{u}}
variable (a : X ⟶ Spec A) (b : Y ⟶ Spec A)

open DerivedCategory.DerivedTensor RingedSite.Hom

variable {A : CommRingCat.{u}} {X Y : Scheme.{u}}
variable (a : X ⟶ Spec A) (b : Y ⟶ Spec A)

end AlgebraicGeometry.Scheme.DeRham.Kunneth

