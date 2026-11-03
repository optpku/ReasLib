/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Nat.Derived
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cech.Coefficients
public import ReasLib.RingTheory.Kaehler.DeRham.Map

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

/-- The ringed space on `Spec A` with coefficient sheaf pulled back from `Spec R` along the
morphism induced by `f : R ⟶ A`. -/
abbrev affineCoefficientSpace {R A : CommRingCat.{u}} (f : R ⟶ A) : RingedSpace.{u} :=
  ModuleCech.relativeSpace (Spec.map f).toLRSHom.toShHom

/-- The canonical map from the base ring `R` to the global sections of the coefficient sheaf
on `Spec A`. -/
noncomputable abbrev affineBaseRingMap {R A : CommRingCat.{u}} (f : R ⟶ A) :
    R ⟶ RingedSpace.globalSectionsRing (affineCoefficientSpace f) :=
  (ΓSpecIso R).inv ≫
    (ModuleCech.relativeSpaceMap (Spec.map f).toLRSHom.toShHom).hom.c.app (Opposite.op ⊤)

end AlgebraicGeometry.Scheme.DeRham
