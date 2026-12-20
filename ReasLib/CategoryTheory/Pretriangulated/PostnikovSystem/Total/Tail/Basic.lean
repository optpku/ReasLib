/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Total.Basic
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Morphism.Transport

/-!
# Truncation of Total Finite Postnikov Systems

This leaf owns the tail functor on total finite Postnikov systems and its
object and morphism computations. Compatibility with the forgetful functor is
developed in `Total.Tail.Forget`.
-/

@[expose] public section

open CategoryTheory.Pretriangulated

noncomputable section

universe v u

namespace CategoryTheory.PostnikovSystem.Total

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ k : ℤ, Functor.Additive (shiftFunctor D k)] [Pretriangulated D]

/-- Remove the first stage from an object of the total category of finite Postnikov systems. -/
@[stacks 0D7Z "tail of a total finite Postnikov system"]
def tailObj {n : ℕ} (P : Total D (n + 1)) : Total D n where
  base := P.base.δ₀
  system := P.system.tail

end CategoryTheory.PostnikovSystem.Total
