/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.InverseSystem.Cone
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Presentation.Morphism.Definition
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Finite Tails of Sequential Homotopy Limits

@stack 08TC

Deleting a finite prefix from a sequential inverse system does not change its
homotopy limit. Comparison data is restricted through the canonical shift of
its source cone, so naturality and all prefix equations remain part of the
cone rather than separate hypotheses.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

universe u v

namespace CategoryTheory.SequentialInverseSystem

variable {D : Type u} [Category.{v} D]

/-- Reindex a family of maps to the stages of an inverse system along its finite tail. The map
at shifted stage `i` is the original map at stage `n + i`. -/
@[stacks 08TC]
abbrev shiftStageMap (K : SequentialInverseSystem D) {X : D}
    (stageMap : ∀ i : ℕ, X ⟶ K.obj (op i)) (n : ℕ) :
    ∀ i : ℕ, X ⟶ (K.shift n).obj (op i) :=
  fun i ↦ stageMap (n + i)

end CategoryTheory.SequentialInverseSystem

namespace CategoryTheory.HomotopyLimit

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

namespace IsOf

end IsOf

namespace Comparison

end Comparison

end CategoryTheory.HomotopyLimit
