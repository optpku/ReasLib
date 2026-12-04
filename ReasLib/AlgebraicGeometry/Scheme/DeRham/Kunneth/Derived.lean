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

/-!
# Derived de Rham Künneth imports

This module collects the de Rham direct-image and Künneth comparison imports,
together with derived restriction of scalars and cup products of derived global
sections over affine bases. These are the constructions used to compare tensor
products of de Rham complexes with the complex of a fiber product.
-/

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

