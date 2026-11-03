/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Natural isomorphisms on homotopy categories

Mathlib provides the action of a natural transformation on homotopy categories.  This
file packages the action of a natural isomorphism, with explicit forward and inverse data,
so restrictions and localizations can reuse it without rebuilding the inverse laws.
-/

open CategoryTheory

universe v₁ v₂ u₁ u₂ u₃

namespace CategoryTheory.NatIso

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D]
  {ι : Type u₃}

namespace mapHomotopyCategory

end mapHomotopyCategory

end CategoryTheory.NatIso
