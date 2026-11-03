/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Rank
import Mathlib.Tactic.CrossRefAttribute

/-!
# Morphisms between finite locally free module sheaves

The same-rank epimorphism criterion is intrinsic to module sheaves on a commutative ringed site;
it does not depend on points or on a topological-space presentation of the site.
-/

@[expose] public section

open CategoryTheory
open SheafOfModules.RingedSite

universe u v w

namespace SheafOfModules.IsFiniteLocallyFreeOfRank

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {O : Sheaf J CommRingCat.{w}}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
variable [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

end SheafOfModules.IsFiniteLocallyFreeOfRank
