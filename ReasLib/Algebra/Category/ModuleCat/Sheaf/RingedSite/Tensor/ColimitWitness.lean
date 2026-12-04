/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Adjunction.ReflectiveColimits
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits

/-!
# Colimits and tensor products of module sheaves

This module re-exports the tensor product of sheaves of modules over a sheaf of commutative
rings, together with the colimit theory for sheaves of modules. It also re-exports constructions
that use an adjunction to show that the image of a colimit cocone under a left adjoint is a
colimit cocone, and that transport colimit witnesses through a reflective presentation.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
noncomputable section
universe u v w

namespace SheafOfModules.RingedSite.Tensor
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O : Sheaf J CommRingCat.{w}}

end SheafOfModules.RingedSite.Tensor
