/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.EilenbergMacLane.Skeleton
import StacksCheckRecall

@[expose] public section

/-!
@stack 0191

# Source-facing bridge for Definition 14.22.3

The concentrated truncated object is owned by `Truncated.Single.Object`; its canonical Dold-Kan
skeleton model is imported directly from the mathematical `Skeleton` leaf.
-/

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

noncomputable section

universe v u

namespace CategoryTheory

variable {A : Type u} [Category.{v} A] [Abelian A]
variable (X : A) (k : ℕ)

/- Definition 14.22.3: `K(X, k)` is the left Kan extension of the truncated simplicial object
concentrated in degree `k`. -/
@[stacks 0191]
#check (SimplicialObject.eilenbergMacLane X k : SimplicialObject A)

/- The canonical skeleton comparison is a reusable companion to the source-facing object owner. -/

#check (SimplicialObject.eilenbergMacLane.functor (A := A) k)

#check SimplicialObject.IsSkeletal.truncation.homEquiv

end CategoryTheory
