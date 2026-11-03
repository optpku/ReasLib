/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Functors on bounded cochain complexes

This file restricts the termwise action of a zero-morphism-preserving functor to
bounded-above and bounded cochain complexes.  It owns the preservation statements,
the restricted functors, and their inclusion-level computation API.
-/

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.Cochain

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroMorphisms C] [HasZeroMorphisms D]

namespace Minus

end Minus

namespace Bounded

end Bounded

end CategoryTheory.Functor.Cochain
