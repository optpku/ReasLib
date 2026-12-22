/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Single
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Sites.Limits
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Differentials
public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.CategoryTheory.Functor.Derived.Model
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SquareZeroExtension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient
public import ReasLib.CategoryTheory.Sites.LocalIsoDescent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient.Module
public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent.Presentation.Derived
public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent.Presentation.Map
public import ReasLib.CategoryTheory.DerivedCategory.Ext
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FirstOrderThickening.KernelMap

/-!
# Canonical Ext¹ obstruction of a relative first-order thickening diagram

A relative diagram of first-order thickenings of sheaves on a site determines a canonical
class in `Ext⁽1⁾(Lg^* NL(f₁), 𝒢₂)` by comparing front and back lifts of a polynomial
presentation of `NL(f₁)` on the fiber-product generator sheaf `𝒪'₁ ×_{𝒪₂} 𝒪'₂`. Vanishing
of the class is equivalent to existence of a fitting map, and the fiber is a torsor under
`Hom(Ω(f₁), g_* 𝒢₂)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.NaiveCotangent
open scoped DerivedExt SheafOfModules.RingedSite RelativeDerivation
open scoped CategoryTheory.Sheaf.FreeAlgebra

noncomputable section

set_option backward.privateInPublic true

universe u v w

namespace SheafOfModules.RingedSite.FirstOrderThickening

variable [UnivLE.{max u v, w}]

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [J.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [HasWeakSheafify J CommRingCat.{w}]
variable [J.WEqualsLocallyBijective CommRingCat.{w}]
variable [HasSheafify J AddCommGrpCat.{w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O1 O1' OB1 OB1' O2 O2' OB2 OB2' : Sheaf J CommRingCat.{w}}
variable {πO1 : O1' ⟶ O1} {πB1 : OB1' ⟶ OB1}
variable {πO2 : O2' ⟶ O2} {πB2 : OB2' ⟶ OB2}
variable [hπO1 : IsFirstOrderThickening πO1] [hπB1 : IsFirstOrderThickening πB1]
variable [hπO2 : IsFirstOrderThickening πO2] [hπB2 : IsFirstOrderThickening πB2]

namespace MapObstructionConstruction

end MapObstructionConstruction

open MapObstructionConstruction

namespace MapObstructionConstruction

/-- The degree-zero single functor on `𝒪₁`-modules used by `NaiveCotangent.differentialsComplex`. -/
private abbrev homOmegaSingleFunctor :
    SheafOfModules (ringSheaf J O1) ⥤
      CochainComplex (SheafOfModules (ringSheaf J O1)) ℤ :=
  HomologicalComplex.single (SheafOfModules (ringSheaf J O1)) (ComplexShape.up ℤ) 0

end MapObstructionConstruction

end SheafOfModules.RingedSite.FirstOrderThickening
