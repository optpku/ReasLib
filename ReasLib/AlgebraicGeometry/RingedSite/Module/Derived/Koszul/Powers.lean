/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Koszul.Powers
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
public import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Koszul complexes of powers on ringed sites

This module reexports the Koszul constructions for powers of a finite family
of global sections, including the maps relating successive powers. It also
exports restriction to localized ringed sites in the derived category and
the sequence-to-functor construction for indexing diagrams by natural numbers.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace SheafOfModules.RingedSite.Koszul

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
variable [J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasWeakSheafify J CommRingCat.{u}]
variable [J.WEqualsLocallyBijective CommRingCat.{u}]
variable {O : Sheaf J CommRingCat.{u}}

end SheafOfModules.RingedSite.Koszul
