/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.HomologicalComplex.ObjectProperty
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Action
import Mathlib.Tactic.CrossRefAttribute

/-!
# Degreewise monic ideal actions on homological complexes

This file lifts monicity of an ideal-sheaf action from module sheaves to arbitrary homological
complexes.  The owner is independent of chain/cochain orientation and of the index type.
-/

@[expose] public section

open CategoryTheory

universe u v w z

namespace SheafOfModules.RingedSite.IdealSheaf.IsActionMono

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [J.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O : Sheaf J CommRingCat.{w}}
variable {ι : Type z}

end SheafOfModules.RingedSite.IdealSheaf.IsActionMono
