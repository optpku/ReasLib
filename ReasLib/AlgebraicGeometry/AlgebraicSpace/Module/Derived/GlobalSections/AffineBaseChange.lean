/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GlobalSections.MapToAffine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.AffineSpectrum
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.GlobalSections.Abelian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Adjunction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.BaseChange
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Adjunction
public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel.Composition

/-! # Scalar-valued global sections and affine base change -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry ComplexShape

noncomputable section

set_option backward.privateInPublic true

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules.AffineGlobalSections

section Comparison

variable {S : Scheme.{u}} {A B : CommRingCat.{u}} {φ : A ⟶ B}
variable {a : Spec A ⟶ S} {b : Spec B ⟶ S} {w : Spec.map φ ≫ a = b}
variable {X X' : AlgebraicSpace S} {g' : X' ⟶ X}
variable {f' : X' ⟶ ofOver (Over.mk b)}
variable {f : X ⟶ ofOver (Over.mk a)}

end Comparison

end AlgebraicGeometry.AlgebraicSpace.Modules.AffineGlobalSections
