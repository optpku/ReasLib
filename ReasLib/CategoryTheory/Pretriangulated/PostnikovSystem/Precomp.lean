/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.ComposableArrows.ZeroPrecomp
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Recursive
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Precomposition of Finite Postnikov Rows

This leaf owns the behavior of finite Postnikov-system existence and row
complexness under left precomposition. It keeps the row operation in the
canonical `ComposableArrows` API rather than introducing a second padded-row
representation.
-/

open scoped ZeroObject

universe v u

namespace CategoryTheory

section

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ m : ℤ, Functor.Additive (shiftFunctor D m)] [Pretriangulated D]

namespace PostnikovSystem

/-- Restrict a Postnikov system through a finite string of zero precompositions. -/
@[stacks 0D81]
noncomputable def ofZeroPrecomp {n : ℕ} (X : ComposableArrows D n) :
    (m : ℕ) → PostnikovSystem (X.zeroPrecomp m) → PostnikovSystem X
  | 0, P => P
  | m + 1, P => ofZeroPrecomp X m P.tail

end PostnikovSystem

end

end CategoryTheory
