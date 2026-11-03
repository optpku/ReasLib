/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Limit.MilnorTriangle
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Functoriality of Sequential Derived Limits

TR3 extends a commuting square between the Milnor difference maps of two
chosen derived-limit triangles to a morphism of triangles. The first component
is generally nonunique, so this leaf exposes existence statements rather than
choosing a map between derived limits.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

universe v u

namespace CategoryTheory

section

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor D n)] [Pretriangulated D]

namespace HasMilnorTriangle

namespace Morphism

end Morphism

end HasMilnorTriangle

namespace IsDerivedLimit

end IsDerivedLimit

end

end CategoryTheory
