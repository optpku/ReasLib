/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.EilenbergMacLane.Truncation
public import ReasLib.AlgebraicTopology.SimplexCategory.Truncated.KanExtension.FiniteConnected
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Skeleton.Skeletal

/-!
@stack 0191

# Skeleton model of Eilenberg-MacLane simplicial objects

The left Kan extension of a truncated object concentrated in degree `k` is canonically the
Eilenberg-MacLane object `K(B, k)`. The objectwise comparison requires only the chosen pointwise
skeleton of that concentrated object. Uniform skeleton existence enters only when these
comparisons are assembled naturally in the coefficient object.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex
open scoped Simplicial

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject.eilenbergMacLane.skeleton

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasZeroObject A]
  [HasFiniteCoproducts A]

variable (k : ℕ)

section Objectwise

variable (B : A)

end Objectwise

section Functorial

variable [SimplicialObject.Truncated.HasPointwiseSkeletons A k]

end Functorial

end CategoryTheory.SimplicialObject.eilenbergMacLane.skeleton

namespace CategoryTheory.SimplicialObject.eilenbergMacLane

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasZeroObject A]
  [HasFiniteCoproducts A]

variable (B : A) (k : ℕ)

end CategoryTheory.SimplicialObject.eilenbergMacLane
