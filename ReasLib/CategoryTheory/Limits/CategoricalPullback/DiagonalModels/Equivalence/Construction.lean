/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Limits.CategoricalPullback.DiagonalModels.Concrete

/-!
# Equivalence of concrete diagonal models

This file constructs the explicit equivalence between the direct diagonal model and the iterated
categorical-pullback model. Computation rules and derived properties are provided in separate
modules.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Prod
open CategoricalPullback
open scoped CategoricalPullback

universe vC vS uC uS

namespace CategoryTheory.Limits

noncomputable section

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} [Category.{vS} S]
variable (G₁ G₂ : C ⥤ S)

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CategoricalPullback.DiagonalModel.equivalence.Implementation

/-- The explicit inverse image of an iterated-pullback object. -/
private def inverseObj
    (X : CategoricalPullback.DiagonalModel.iterated G₁ G₂) :
    CategoricalPullback.DiagonalModel.direct G₁ G₂ :=
  let ψ₁ := (CategoryTheory.Prod.fst C C).mapIso X.iso
  let ψ₂ := (CategoryTheory.Prod.snd C C).mapIso X.iso
  { fst := X.snd
    snd := G₁.obj X.fst.fst
    iso := Iso.prod (G₁.mapIso ψ₁.symm)
      (G₂.mapIso ψ₂.symm ≪≫ X.fst.iso.symm) }

end CategoricalPullback.DiagonalModel.equivalence.Implementation

end

end CategoryTheory.Limits
