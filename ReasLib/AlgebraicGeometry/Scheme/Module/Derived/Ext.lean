/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Linear
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.CategoryTheory.DerivedCategory.Ext
public import ReasLib.CategoryTheory.Shift.ShiftedHom.ModuleCat

/-!
# Derived Ext over an affine base

A morphism `X ⟶ Spec A` equips shifted morphisms between derived `𝒪_X`-modules with the
`A`-module structure induced by its map on global sections.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped DerivedExt

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.DerivedExt

variable {A : Type u} [CommRing A] {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom.DerivedExt
