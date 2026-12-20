/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Differentials.BaseChange
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Conormal
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Tactic.CrossRefAttribute

/-!
# Conormal sequences on a ringed site

This module constructs the conormal sequence of composable morphisms of commutative-ring
sheaves on an arbitrary site.  It exposes both the objectwise formula
`I / I ^ 2 ⟶ O₃ ⊗[O₂] Ω(O₂/O₁)` and the sheaf-level short exact sequence.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open SheafOfModules.RingedSite
open scoped TensorProduct

noncomputable section

universe c v w

namespace SheafOfModules.RingedSite

variable {C : Type c} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O₁ O₂ O₃ : Sheaf J CommRingCat.{w}}

/-- The kernel ideal of a ring-sheaf morphism on one object of the site. -/
abbrev conormalIdeal
    (α : O₂ ⟶ O₃) (U : Cᵒᵖ) :
    Ideal (O₂.obj.obj U) :=
  PresheafOfModules.KernelCotangent.ideal α.hom U

section

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]

end

/-- The objectwise cotangent module `I / I ^ 2`. -/
abbrev conormalObj
    (α : O₂ ⟶ O₃) (U : Cᵒᵖ) :
    ModuleCat (O₂.obj.obj U) :=
  PresheafOfModules.KernelCotangent.obj α.hom U

end SheafOfModules.RingedSite
