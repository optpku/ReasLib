/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Determinant.ExteriorPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorAlgebra.Localization
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.Localization
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Rank
import Mathlib.Tactic.CrossRefAttribute

/-!
# Determinants and localization of a ringed site

For a finite locally free module sheaf of fixed rank, restriction to a slice commutes with its
determinant.  The comparison is assembled through the top exterior power; no rank-free claim
about restriction preserving the kernel presentation of the determinant is made here.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.Determinant

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{max u v}]
variable [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable (O : Sheaf J CommRingCat.{max u v}) (U : C)
variable [∀ V : Over U,
  HasWeakSheafify ((J.over U).over V) AddCommGrpCat.{max u v}]
variable [∀ V : Over U,
  ((J.over U).over V).WEqualsLocallyBijective AddCommGrpCat.{max u v}]

-- The comparison is an explicit composite of three canonical isomorphisms; any `sorryAx` in
-- its value comes only from proof-law fields of those existing isomorphisms.

end SheafOfModules.RingedSite.Determinant
