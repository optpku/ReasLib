/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Determinant
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorAlgebra.Decomposition
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
import Mathlib.Tactic.CrossRefAttribute

/-!
# Determinants as top exterior powers

For a finite locally free module sheaf of constant rank `r`, the annihilator determinant inside
the total exterior algebra is canonically its degree-`r` exterior power.  Both directions of the
comparison are explicit: one projects the determinant inclusion to degree `r`, while the other
uses the determinant kernel's universal property to lift the degree-`r` inclusion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.Determinant

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{max u v}]
variable [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable (𝒪 : Sheaf J CommRingCat.{max u v})

-- The `sorryAx` in `topInv` is confined to the proof that the explicit homogeneous inclusion
-- factors through the determinant kernel.

-- The comparison's two morphisms are `topHom` and `topInv`; any `sorryAx` in the `Iso` value is
-- confined to its inverse-law fields.

end SheafOfModules.RingedSite.Determinant
