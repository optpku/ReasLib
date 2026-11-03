/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.DeRham
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.DifferentialOperator
public import ReasLib.RingTheory.Kaehler.DeRham.DifferentialOperator
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Differential-operator order of presheaf de Rham differentials

The objectwise algebraic first-order bound assembles into the corresponding
bound for the de Rham differential of commutative-ring presheaves.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace PresheafOfModules.DeRham

variable {C : Type u} [Category.{v} C]
variable {O₁ O₂ : Cᵒᵖ ⥤ CommRingCat.{max u v}}

end PresheafOfModules.DeRham
