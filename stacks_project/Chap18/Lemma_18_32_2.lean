/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Invertible
import StacksCheckRecall

/-!
# Lemma 18.32.2

The equivalence criterion and flatness live at the monoidal-category layer.  The finite
presentation, local retract, and duality consequences live at the generic ringed-site module
layer.  This file is only the typed source facade.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open SheafOfModules.RingedSite

noncomputable section

universe u v

namespace SheafOfModules.RingedSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {O : Sheaf J CommRingCat.{max u v}}
variable (L : ringedSiteModuleCategory J O)

section TensorInverse

/- Lemma 18.32.2 (1) iff (2) (0B8N): invertibility is equivalent to admitting a right
tensor inverse. -/

end TensorInverse

/- Lemma 18.32.2, consequence (1) (0B8N): every invertible module sheaf is flat. -/

/- Lemma 18.32.2, consequence (1) (0B8N): every invertible module sheaf is finitely presented. -/
section FinitePresentation

variable [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{max u v}]
variable [∀ U : C,
  (J.over U).WEqualsLocallyBijective AddCommGrpCat.{max u v}]

end FinitePresentation

section Retract

variable [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{max u v}]
variable [∀ U : C,
  (J.over U).WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable [∀ U : C, ∀ V : Over U,
  HasWeakSheafify ((J.over U).over V) AddCommGrpCat.{max u v}]
variable [∀ U : C, ∀ V : Over U,
  ((J.over U).over V).WEqualsLocallyBijective AddCommGrpCat.{max u v}]

/- Lemma 18.32.2, consequence (2) (0B8N): every invertible module sheaf is locally a
retract of a finite free module sheaf. -/

end Retract

section Dual

variable (N : ringedSiteModuleCategory J O)

/- Lemma 18.32.2, consequence (3) (0B8N): a specified tensor inverse determines a concrete
isomorphism to the internal-Hom dual. -/

end Dual

end SheafOfModules.RingedSite
