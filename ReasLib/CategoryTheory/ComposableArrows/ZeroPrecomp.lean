/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.ComposableArrows.Complex
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Zero Precomposition of Composable Rows

This leaf owns the explicit operation of adjoining finitely many zero arrows
to the left of a finite composable row and its basic complexness API.
-/

open scoped ZeroObject

universe v u

namespace CategoryTheory

namespace ComposableArrows

section

variable {D : Type u} [Category.{v} D] [Limits.HasZeroMorphisms D] [Limits.HasZeroObject D]

/-- Prefix a finite row by `m` zero morphisms. -/
@[stacks 0D81]
noncomputable def zeroPrecomp {n : ℕ} (X : ComposableArrows D n) :
    (m : ℕ) → ComposableArrows D (n + m)
  | 0 => X
  | m + 1 => (zeroPrecomp X m).precomp (0 : (0 : D) ⟶ (zeroPrecomp X m).left)

/-- Zero precomposition by no arrows is the original row. -/
@[stacks 0D81, simp]
theorem zeroPrecomp_zero {n : ℕ} (X : ComposableArrows D n) :
    X.zeroPrecomp 0 = X := rfl

/-- Zero precomposition by a successor number of arrows is one further left precomposition. -/
@[stacks 0D81, simp]
theorem zeroPrecomp_succ {n : ℕ} (X : ComposableArrows D n) (m : ℕ) :
    X.zeroPrecomp (m + 1) =
      (X.zeroPrecomp m).precomp (0 : (0 : D) ⟶ (X.zeroPrecomp m).left) := rfl

namespace IsComplex

end IsComplex

end

end ComposableArrows

end CategoryTheory
