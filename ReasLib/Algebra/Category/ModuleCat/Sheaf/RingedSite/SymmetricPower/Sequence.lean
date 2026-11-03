/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SymmetricPower.Epi
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SymmetricPower.LeftTensor
public import ReasLib.Algebra.Category.ModuleCat.SymmetricPower.Sequence
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Symmetric-power sequences on ringed sites

This file packages the two canonical symmetric-power morphisms associated to a short complex as
a new short complex.  Exactness is kept as a theorem about that reusable datum, rather than being
built into a source-specific wrapper.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.SymmetricPower

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable (𝒪 : Sheaf J CommRingCat.{max u v})

end SheafOfModules.RingedSite.SymmetricPower
