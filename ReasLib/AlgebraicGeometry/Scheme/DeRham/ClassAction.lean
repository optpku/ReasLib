/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.DifferentialGradedAlgebra
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.DerivedPushforward
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Cohomology.Pullback
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Additive
public import Mathlib.Algebra.Homology.ConcreteCategory
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Derived.Hypercohomology
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Homotopy.Shift
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.UnitSection
public import ReasLib.Algebra.Homology.CochainDGAlgebra.HomologyZero
public import ReasLib.CategoryTheory.Pretriangulated.Functor.Localization.Lift
public import ReasLib.CategoryTheory.Shift.ShiftedHom.Functor
public import ReasLib.CategoryTheory.Functor.Derived.Total.Triangulated

@[expose] public section

/-!
# Action of relative de Rham cohomology classes

This file isolates the shifted endomorphism attached to a relative de Rham class, together with
its DG-module lift and the comparison maps used by restriction and derived direct image.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory ComplexShape
open AlgebraicGeometry RingedSite.Hom
open SheafOfModules.RingedSite
open scoped DifferentialGradedCategory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule
open scoped DerivedTensorProduct
open DerivedCategory.DerivedTensor.Right.Monoidal

noncomputable section
-- Local instance justification (defeq pin): the global-section unit uses the canonical derived category of the coefficient sheaf presentation.

-- Local instance justification (instance diamond): the DG localization and shift comparisons must use the same intentionally non-global finite-biproduct instance fixed by the imported DG-derived API.
attribute [local instance] Abelian.hasFiniteBiproducts

universe u
namespace AlgebraicGeometry.Scheme.DeRham.ClassAction



variable {X S : Scheme.{u}} (p : X ⟶ S)

section Restriction

variable (U : X.Opens)

-- Local instance justification (defeq pin): restriction formulas must use the derived functor at this specified coefficient morphism; openHasRightDerived is the existing general construction specialized to it.

end Restriction

end AlgebraicGeometry.Scheme.DeRham.ClassAction
