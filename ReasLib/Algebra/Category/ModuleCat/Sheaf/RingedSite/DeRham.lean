/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.CommRing
public import ReasLib.RingTheory.Kaehler.DeRham.Map
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationBaseChange

/-!
# De Rham complexes on a ringed site

Relative differential forms for `φ : O₁ ⟶ O₂` are obtained by sheafifying their explicit
sectionwise presentation as `O₂`-modules.  Restricting scalars along `φ` gives the terms of the
de Rham complex over `O₁`.  The differential descends through the general compatibility of module
sheafification with restriction of scalars.
-/

@[expose] public section

noncomputable section

open CategoryTheory ComplexShape

universe u v

namespace SheafOfModules.RingedSite.DeRham

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{max u v})]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {O₁ O₂ : Sheaf J CommRingCat.{max u v}}

/-- Restriction from `O₂`-module sheaves to `O₁`-module sheaves along `φ`. -/
@[stacks 0FKM "restriction along a morphism of commutative-ring sheaves"]
abbrev restriction (φ : O₁ ⟶ O₂) := restrictionAlong φ

end SheafOfModules.RingedSite.DeRham

namespace SheafOfModules.RingedSite

end SheafOfModules.RingedSite
