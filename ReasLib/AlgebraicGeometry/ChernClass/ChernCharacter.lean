/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.PowerSeries.Exp
public import ReasLib.AlgebraicGeometry.ChernClass.Total

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w x

namespace AlgebraicGeometry.ChernClass

namespace ChernCharacter

/-- The formal exponential of an element of a ring over `ℚ`, represented coefficientwise
as a power series. -/
def exp {R : Type u} [Ring R] [Algebra ℚ R] (a : R) : PowerSeries R :=
  PowerSeries.mk fun i ↦ algebraMap ℚ R ((i.factorial : ℚ)⁻¹) * a ^ i

end ChernCharacter

namespace ChernCharacter

variable {C : Type u} [Category.{v} C] (toScheme : C ⥤ Scheme.{w})
  (A : Cᵒᵖ ⥤ RingCat.{x})
  (Agrade : ∀ X, ℕ → Submodule ℤ (A.obj (Opposite.op X)))
  [∀ X, GradedAlgebra (Agrade X)]
  
  [∀ X, Algebra ℚ (A.obj (Opposite.op X))]

end ChernCharacter

end AlgebraicGeometry.ChernClass
