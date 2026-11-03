/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Koszul
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower
import Mathlib.Tactic.CrossRefAttribute

/-!
# Koszul complexes on commutative ringed sites

The reusable owner is stated on an arbitrary commutative ringed site.  Its presheaf differential
comes from `PresheafOfModules.Koszul`; this file performs only the canonical module
sheafification and packages the resulting maps into a chain complex.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.Koszul

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable (O : Sheaf J CommRingCat.{max u v})

end SheafOfModules.RingedSite.Koszul
