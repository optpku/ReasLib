/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.InverseSystem.Sequential

/-!
# Cones over Sequential Inverse Systems

This leaf provides stagewise notation and tail restriction for cones over sequential inverse
systems. Tail restriction is the existing `Limits.Cone.whisker` construction applied to the
canonical tail reindexing functor, so no second cone naturality datum is introduced.
-/

@[expose] public section

open CategoryTheory Opposite

universe v u

namespace CategoryTheory.Limits.Cone

variable {A : Type u} [Category.{v} A] {K : SequentialInverseSystem A}

/-- The map from the vertex of a cone over a sequential inverse system to its `i`th stage. -/
def stageMap (s : Cone K) (i : ℕ) : s.pt ⟶ K.obj (Opposite.op i) :=
  s.π.app (Opposite.op i)

/-- Restrict a cone over a sequential inverse system to the tail beginning at `n`. -/
def shift (s : Cone K) (n : ℕ) : Cone (K.shift n) :=
  s.whisker (SequentialInverseSystem.tailFunctor n)

end CategoryTheory.Limits.Cone
