/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SameSiteTensorExtension.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import Mathlib.CategoryTheory.Localization.Monoidal.Functor

/-!
# Commutativity of sections under scalar extension

For a sheaf of commutative rings the underlying ring sheaf still has
commutative multiplication on each object.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe c v w

namespace SheafOfModules.TensorScalarExtension.Commutative

variable {C : Type c} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {R : Sheaf J CommRingCat.{w}}

/-- Passing to the underlying ring sheaf preserves commutativity on sections. -/
theorem section_mul_comm (U : Cᵒᵖ) (x y : (Sheaf.ringSheafOfComm R).obj.obj U) :
    x * y = y * x :=
  @mul_comm (R.obj.obj U) inferInstance x y

end SheafOfModules.TensorScalarExtension.Commutative
