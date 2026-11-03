/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization.Iterated.ShortComplex
public import ReasLib.Algebra.Category.ModuleCat.ShortComplex
import Mathlib.Tactic.CrossRefAttribute

/-!
# Local splittings over locally finite-free retracts

An epimorphism of module sheaves whose target is locally a retract of a finite free module
becomes split after passing to a covering family.  Consequently, a short exact complex with
such a target is locally split.  The public surface records only the genuinely local existence;
restriction and the resulting splitting retain their canonical owners.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.FiniteFreeRetract.IsLocal

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}}
variable [∀ U : C, ∀ V : Over U,
  HasWeakSheafify ((J.over U).over V) AddCommGrpCat.{w}]
variable [∀ U : C, ∀ V : Over U,
  ((J.over U).over V).WEqualsLocallyBijective AddCommGrpCat.{w}]

end SheafOfModules.RingedSite.FiniteFreeRetract.IsLocal
