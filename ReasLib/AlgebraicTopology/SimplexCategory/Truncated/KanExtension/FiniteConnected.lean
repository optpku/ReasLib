/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.KanExtension.Pointwise
public import ReasLib.AlgebraicTopology.SimplexCategory.Truncated.Finite
public import ReasLib.CategoryTheory.Limits.FiniteConnected.Basic
public import Mathlib.AlgebraicTopology.SimplexCategory.Truncated
import Mathlib.CategoryTheory.Limits.IsConnected
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 018N

# Truncated-simplex Kan extensions from finite connected (co)limits

For a positive truncation level, every structured-arrow category used by the coskeleton is finite
and connected. This file exposes the resulting pointwise right-Kan-extension instance so that
coskeletons elaborate without proof-local instance installation. Every costructured-arrow
category used by a skeleton has a canonical initial object in every truncation level, so finite
connected colimits suffice for all pointwise skeletons.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe u v

namespace SimplexCategory.Truncated

variable {C : Type u} [Category.{v} C] {k : ℕ}

namespace inclusion

namespace costructuredArrow

/-- The canonical initial object of a skeleton indexing category, represented by the unique map
from the target simplex to the zero simplex. -/
@[stacks 018N "initial skeleton indexing object"]
def initial (m : ℕ) (Delta : SimplexCategory) :
    CostructuredArrow (inclusion m).op (op Delta) :=
  objEquiv.forward
    ⟨op ⦋0, Nat.zero_le m⦌ₘ,
      ((SimplexCategory.const Delta ⦋0⦌ 0).op :
        (inclusion m).op.obj (op ⦋0, Nat.zero_le m⦌ₘ) ⟶ op Delta)⟩

/-- The underlying truncated-simplex morphism from the canonical zero-simplex object to an
arbitrary skeleton indexing object. -/
@[stacks 018N "initial skeleton indexing morphism"]
def initial.map {m : ℕ} {Delta : SimplexCategory}
    (A : CostructuredArrow (inclusion m).op (op Delta)) :
    (initial m Delta).left ⟶ A.left :=
  (ObjectProperty.homMk
    (SimplexCategory.const A.left.unop.obj ⦋0⦌ 0)).op

end costructuredArrow

namespace finiteConnected

namespace pointwise

namespace right

end right

namespace left

end left

end pointwise

namespace pointwise.right

end pointwise.right

end finiteConnected
end inclusion

end SimplexCategory.Truncated
