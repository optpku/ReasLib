/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.DeltaFunctor.Composition
public import ReasLib.CategoryTheory.Pretriangulated.DeltaFunctor.Morphism
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Functoriality of Composition of Delta Functors

Exact postcomposition and precomposition act on morphisms of delta functors.
This upgrades the object-level constructors in `Composition` to functors.
-/

open CategoryTheory.Pretriangulated

noncomputable section

universe vA vA' vD vD' uA uA' uD uD'

namespace CategoryTheory.DeltaFunctor

section Postcompose

variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable {D : Type uD} [Category.{vD} D] [Limits.HasZeroObject D]
  [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
variable {D' : Type uD'} [Category.{vD'} D'] [Limits.HasZeroObject D']
  [HasShift D' ℤ] [Preadditive D']
  [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
variable (F : D ⥤ D') [F.CommShift ℤ] [F.IsTriangulated]

namespace postcomposeExactFunctor

end postcomposeExactFunctor

end Postcompose

section Precompose

variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable {A' : Type uA'} [Category.{vA'} A'] [Abelian A']
variable {D : Type uD} [Category.{vD} D] [Limits.HasZeroObject D]
  [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
variable (H : A' ⥤ₑ A)

namespace precomposeExactFunctor

end precomposeExactFunctor

end Precompose

end CategoryTheory.DeltaFunctor
