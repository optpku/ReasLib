/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor
public import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Exactness properties of tensor products of module sheaves

This leaf records categorical infrastructure of the canonical tensor product on modules over a
commutative ring sheaf.  It is deliberately independent of flatness: additivity and right
exactness belong to tensor itself and should be reusable by every later homological development.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory

noncomputable section

universe u v w w' v'

namespace SheafOfModules.RingedSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O : Sheaf J CommRingCat.{w}}

namespace ModuleOver

end ModuleOver

end SheafOfModules.RingedSite
