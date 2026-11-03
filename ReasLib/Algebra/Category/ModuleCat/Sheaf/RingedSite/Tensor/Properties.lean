/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.LocalProperties
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Local properties of tensor products of module sheaves

The tensor product is the canonical monoidal operation on module sheaves over a commutative
ring sheaf.  This leaf records its closure properties without exposing the covers, localized
tensor comparisons, or iterated-slice choices used by proofs.
-/

@[expose] public section

open CategoryTheory
open scoped SheafOfModules.RingedSite

noncomputable section

universe u v w

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O : Sheaf J CommRingCat.{w}}

section OneLevel

variable [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
variable [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

namespace IsLocallyFree

end IsLocallyFree

namespace IsFiniteLocallyFree

end IsFiniteLocallyFree

namespace IsLocallyGeneratedBySections

end IsLocallyGeneratedBySections

namespace IsFiniteType

end IsFiniteType

namespace IsQuasicoherent

end IsQuasicoherent

namespace IsFinitePresentation

end IsFinitePresentation

end OneLevel

section Iterated

variable [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
variable [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [∀ (U : C) (V : Over U),
  HasWeakSheafify ((J.over U).over V) AddCommGrpCat.{w}]
variable [∀ (U : C) (V : Over U),
  ((J.over U).over V).WEqualsLocallyBijective AddCommGrpCat.{w}]

namespace IsCoherent

end IsCoherent

end Iterated

end SheafOfModules
