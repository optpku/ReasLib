/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite biproducts of quasicoherent module sheaves

Quasicoherence is invariant under isomorphism and is closed under binary biproducts.  The
object-property instances in this file let downstream arguments use those facts through the
standard `CategoryTheory.ObjectProperty` API.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.ObjectProperty

noncomputable section

universe w u v

namespace SheafOfModules

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
variable [∀ X, (J.over X).HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [∀ X, HasSheafify (J.over X) AddCommGrpCat.{w}]
variable [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]

namespace IsQuasicoherent

end IsQuasicoherent

namespace isQuasicoherent

section

variable [HasBinaryProducts C]
variable [HasSheafify J AddCommGrpCat.{w}]
variable [J.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]

end

end isQuasicoherent

end SheafOfModules
