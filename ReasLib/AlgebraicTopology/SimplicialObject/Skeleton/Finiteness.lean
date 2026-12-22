/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.KanExtension.Pointwise
public import ReasLib.AlgebraicTopology.SimplexCategory.Truncated.Finite
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import ReasLib.AlgebraicTopology.SimplicialSet.Objwise
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Skeleton.Degreewise
public import Mathlib.CategoryTheory.Limits.FintypeCat
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finiteness and nonemptiness of simplicial skeletons

The primary finiteness instance is stated for the left extension of a truncated simplicial set.
The full skeleton has a low-priority presentation bridge because typeclass search does not unfold
through Mathlib's bundled `SSet.sk` composition far enough to reuse the primary instance directly.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.SimplicialObject.Truncated.skeleton.degree
open scoped Simplicial

noncomputable section

universe w

namespace SSet.Truncated

end SSet.Truncated

namespace SSet

/-- Truncation preserves objectwise finiteness. This named bridge exposes the generic
precomposition instance without requiring typeclass search to unfold `SSet.truncation`. -/
@[stacks 017E "truncation preserves degreewise finiteness"]
instance truncation.objFinite (n : ℕ) (U : SSet.{w}) [U.ObjFinite] :
    ((truncation n).obj U).ObjFinite :=
  CategoryTheory.Functor.ObjFinite.comp
    (SimplexCategory.Truncated.inclusion n).op U

/-- Skeleton preserves the existence of a vertex. -/
@[stacks 018V "skeleton preserves nonemptiness"]
instance sk.nonempty (n : ℕ) (U : SSet.{w}) [U.Nonempty] :
    ((sk n).obj U).Nonempty :=
  Nonempty.map
    (((skAdj n).unit.app ((truncation n).obj U)).app
      (op (⟨SimplexCategory.mk 0, Nat.zero_le n⟩ : SimplexCategory.Truncated n)))
    (inferInstance : U.Nonempty)

end SSet
