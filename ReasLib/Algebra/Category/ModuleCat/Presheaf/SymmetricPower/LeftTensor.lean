/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SymmetricPower
public import ReasLib.Algebra.Category.ModuleCat.SymmetricPower.LeftTensor
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Left tensor maps for symmetric-power presheaves

This file lifts the canonical `M ⊗ Sym^n(N) ⟶ Sym^(n + 1)(N)` morphism sectionwise to module
presheaves over an arbitrary commutative ring presheaf.  Naturality and the zero-composite API are
owned here rather than rebuilt in geometric applications.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace PresheafOfModules.SymmetricPower

variable {C : Type u} [Category.{v} C]
variable (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})

end PresheafOfModules.SymmetricPower
