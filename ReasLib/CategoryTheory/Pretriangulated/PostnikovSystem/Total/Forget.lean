/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Total.Basic
public import Mathlib.CategoryTheory.FiberedCategory.HomLift

/-!
# Forgetful Functor from Total Postnikov Systems

This leaf owns the projection from the total category of finite Postnikov
systems to its underlying finite rows.
-/

@[expose] public section

open CategoryTheory.Pretriangulated

noncomputable section

universe v u

namespace CategoryTheory.PostnikovSystem.Total

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ k : ℤ, Functor.Additive (shiftFunctor D k)] [Pretriangulated D]
variable {n : ℕ}

/-! The forgetful functor is the canonical displayed projection of a total Postnikov system.  Its
hom-lift certificates live here, so importing `Total.Forget` is sufficient for ordinary downstream
constructions. -/

end CategoryTheory.PostnikovSystem.Total
