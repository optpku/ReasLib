/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Bounded.Local
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.ProjectionFormula
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor.Bifunctor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension.Local
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cech.Coefficients
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic

/-!
# Derived module tools for relative flatness

This module re-exports locally bounded complexes, local finite Tor dimension, derived
tensor products, and projection-formula maps. It also exposes coefficient modules for a
scheme morphism, obtained by viewing modules on the source over the inverse image of the
base structure sheaf.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory ComplexShape
open CategoryTheory.MonoidalCategory
open RingedSpace.ModuleDerived
open RingedSite.Hom.DerivedAdjunction
open DerivedCategory.DerivedTensor.Bifunctor

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeFlatComplex

variable {X S : Scheme.{u}} (a : X ⟶ S)

section ModuleProjectionFormulaMap

end ModuleProjectionFormulaMap

variable [h_quasiCompact : AlgebraicGeometry.QuasiCompact a]
variable [h_quasiSeparated : AlgebraicGeometry.QuasiSeparated a]
variable (F : ℤ → Scheme.QCoh X)
variable (K : CochainComplex (ModuleCech.relativeSpace a.toShHom).Modules ℤ)
variable (termIso : ∀ n, K.X n ≅ SheafOfModules.relativeModule (F n).obj a.toShHom)

variable (hBoundedAbove : RingedSpace.CochainComplex.IsLocallyBoundedAbove K)
variable (hBoundedBelow : RingedSpace.CochainComplex.IsLocallyBoundedBelow K)

section ProjectionFormula

end ProjectionFormula

end AlgebraicGeometry.Scheme.RelativeFlatComplex
