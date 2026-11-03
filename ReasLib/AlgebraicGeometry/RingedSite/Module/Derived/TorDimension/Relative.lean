/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.ObjectProperty.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings.Exact
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import ReasLib.AlgebraicGeometry.RingedSite.CommRing.Pullback
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Tensor
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.TorDimension.Local
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Localization

/-!
# Relative Tor-amplitude on commutative ringed sites

Restriction of scalars along `f⁻¹𝒪 ⟶ 𝒪` views a derived `𝒪_X`-module as an
object of `D(f⁻¹𝒪_Y)`. Relative Tor-amplitude and locally finite Tor dimension
are the ordinary predicates after this restriction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open ComplexShape
open RingedSite.Hom
open SheafOfModules.RingedSite
open scoped RingedSite.Hom

noncomputable section

universe uC vC uD vD w

namespace RingedSite.Hom.ModuleDerived

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable [JC.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JD.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {𝒪 : Sheaf JC CommRingCat.{w}} {𝒪' : Sheaf JD CommRingCat.{w}}

variable [UnivLE.{max uC vC, w}]

section

variable [HasWeakSheafify JC AddCommGrpCat.{w}]
variable [JC.WEqualsLocallyBijective AddCommGrpCat.{w}]

end

variable [∀ U : C, HasWeakSheafify (JC.over U) AddCommGrpCat.{w}]
variable [∀ U : C, (JC.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

end RingedSite.Hom.ModuleDerived
