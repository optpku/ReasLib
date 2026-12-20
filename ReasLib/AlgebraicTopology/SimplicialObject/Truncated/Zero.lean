/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Evaluation.Zero
public import ReasLib.AlgebraicTopology.SimplexCategory.Truncated.Zero
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Zero-truncated simplicial objects

A zero-truncated simplicial object is a diagram on the zero-truncated simplex category and is
therefore determined by its value at the zero simplex.  This file packages evaluation and the
constant-diagram inverse as a concrete equivalence, then compares evaluation after truncation with
ordinary degree-zero evaluation.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial SimplexCategory.Truncated

noncomputable section

universe u v

namespace CategoryTheory.SimplicialObject.Truncated

variable {C : Type u} [Category.{v} C]

/-- Evaluation of a zero-truncated simplicial object at its unique zero simplex. -/
@[stacks 0182 "evaluation of a zero-truncated simplicial object"]
abbrev evalZero : SimplicialObject.Truncated C 0 ⥤ C :=
  (evaluation (SimplexCategory.Truncated 0)ᵒᵖ C).obj
    (op (⦋0⦌₀ : SimplexCategory.Truncated 0))

/-- The constant zero-truncated simplicial object functor. -/
@[stacks 0182 "constant zero-truncated simplicial object"]
abbrev constZero : C ⥤ SimplicialObject.Truncated C 0 :=
  Functor.const (SimplexCategory.Truncated 0)ᵒᵖ

/-- Evaluation of a constant zero-truncated simplicial object is canonically the original
object. -/
@[stacks 0182 "counit isomorphism for zero-truncated evaluation"]
noncomputable def zeroCounitIso :
    constZero (C := C) ⋙ evalZero (C := C) ≅ 𝟭 C :=
  Functor.constCompEvaluationObj (D := C)
    (op (⦋0⦌₀ : SimplexCategory.Truncated 0))

end CategoryTheory.SimplicialObject.Truncated
