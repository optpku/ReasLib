/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.ModulesOnCategory.QuasiCoherent.SmallSources
import Mathlib.Tactic.CrossRefAttribute

/-!
# Brown representability for quasi-coherent derived modules on a chaotic site

This file specializes the universe-sensitive Brown API to the canonical category
`Chaotic.QC 𝒪`.  The structural closure facts remain in `ChaoticClosure`; this leaf owns
representability and right-adjoint consequences.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite
open SheafOfModules.RingedSite

universe u v w uD vD

namespace CategoryTheory.ModulesOnCategory.Chaotic

variable {C : Type u} [Category.{v} C]
variable (𝒪 : Sheaf (⊥ : GrothendieckTopology C)
  CommRingCat.{max (max u v) w})
variable [((⊥ : GrothendieckTopology C)).HasSheafCompose
  (forget₂ CommRingCat.{max (max u v) w} RingCat.{max (max u v) w})]

section RightAdjoint

variable {D : Type uD} [Category.{vD} D]
  [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [_root_.CategoryTheory.IsTriangulated D]

end RightAdjoint

end CategoryTheory.ModulesOnCategory.Chaotic
