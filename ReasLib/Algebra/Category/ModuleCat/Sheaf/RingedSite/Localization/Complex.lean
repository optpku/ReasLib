/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Functor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization.Exact
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Localization.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Complex.Monoidal
public import ReasLib.CategoryTheory.Adjunction.HomotopyCategory
import Mathlib.Tactic.CrossRefAttribute

/-!
# Localization of complexes of module sheaves

The ordinary localization adjunction acts termwise on unbounded cochain complexes.  Its
restriction functor is strong monoidal, its lower shriek is the induced oplax-monoidal left
adjoint, and the lifted adjunction satisfies the projection formula.  These are the coherent
ambient structures used by differential graded localization.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.Localization

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (O : Sheaf J CommRingCat.{w}) (U : C)
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
variable [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [UnivLE.{max u v, w}]
variable [(restriction O U : SheafOfModules.{w} (ringSheaf J O) ⥤
  SheafOfModules.{w} ((ringSheaf J O).over U)).IsRightAdjoint]

end SheafOfModules.RingedSite.Localization

end
