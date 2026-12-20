/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Stages.Maps

/-!
# Stage Triangles of Finite Postnikov Systems

This leaf packages each indexed stage as a stable triangle and provides its
projection, recursion, and distinguishedness API.
-/

@[expose] public section

open CategoryTheory.Pretriangulated

universe v u

namespace CategoryTheory.PostnikovSystem

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, Functor.Additive (shiftFunctor D n)] [Pretriangulated D]
variable {n : ℕ} {X : ComposableArrows D n}

/-- The distinguished triangle associated to a stage of a Postnikov system. -/
@[stacks 0D7Z]
def triangle (P : PostnikovSystem X) (i : Fin n) : Triangle D :=
  Triangle.mk (P.toX i.castSucc) (P.toNext i) (P.connecting i)

end CategoryTheory.PostnikovSystem
