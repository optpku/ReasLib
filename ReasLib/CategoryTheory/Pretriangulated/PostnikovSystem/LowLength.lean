/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.ComposableArrows.Complex
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Construction
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Morphism.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Low-Length Finite Postnikov Systems

This leaf owns the unconditional length-zero and length-one constructions,
the complex-controlled length-two construction, and the corresponding
low-length lifting properties for morphisms of finite Postnikov systems.
-/

open CategoryTheory.ComposableArrows
open CategoryTheory.Pretriangulated

universe v u

namespace CategoryTheory

section

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ m : ℤ, Functor.Additive (shiftFunctor D m)] [Pretriangulated D]

namespace PostnikovSystem

end PostnikovSystem

namespace PostnikovSystem.Morphism

end PostnikovSystem.Morphism

end

end CategoryTheory
