/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Retract
public import ReasLib.Algebra.Homology.HomologicalComplex.ObjectProperty

/-!
# Termwise finite-free retract complexes

This leaf specializes the generic `CochainComplex.termsIn` construction to module sheaves that
are retracts of finite free module sheaves.  Boundedness is deliberately owned separately.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace SheafOfModules
namespace CochainComplex

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [J.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable {R : Sheaf J RingCat.{w}}

/-- The object property of complexes that are termwise finite-free retracts. -/
def termwiseFiniteFreeRetract :
    ObjectProperty (_root_.CochainComplex (SheafOfModules.{w} R) ℤ) :=
  _root_.CochainComplex.termsIn (finiteFreeRetractModuleProperty R)

/-- A complex of `R`-modules is termwise a retract of finite free module sheaves. -/
abbrev IsTermwiseFiniteFreeRetract
    (E : _root_.CochainComplex (SheafOfModules.{w} R) ℤ) : Prop :=
  termwiseFiniteFreeRetract E

/-- Termwise finite-free retract complexes, as a full subcategory. -/
abbrev TermwiseFiniteFreeRetract :=
  (termwiseFiniteFreeRetract (R := R)).FullSubcategory

namespace TermwiseFiniteFreeRetract

/-- The canonical inclusion of termwise finite-free retract complexes. -/
abbrev ι : TermwiseFiniteFreeRetract (R := R) ⥤
    _root_.CochainComplex (SheafOfModules.{w} R) ℤ :=
  ObjectProperty.ι _

end TermwiseFiniteFreeRetract

end CochainComplex
end SheafOfModules
