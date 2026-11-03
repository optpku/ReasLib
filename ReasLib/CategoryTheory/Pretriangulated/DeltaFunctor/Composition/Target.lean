/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.DeltaFunctor.Composition.Naturality
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Naturality in the Target Exact Functor

A shift-compatible natural transformation between exact triangulated target
functors induces a morphism between the corresponding postcomposed delta
functors.
-/

open CategoryTheory.Pretriangulated

noncomputable section

universe vA vD vD' uA uD uD'

namespace CategoryTheory.DeltaFunctor.postcomposeExactFunctor.target

variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable {D : Type uD} [Category.{vD} D] [Limits.HasZeroObject D]
  [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
variable {D' : Type uD'} [Category.{vD'} D'] [Limits.HasZeroObject D']
  [HasShift D' ℤ] [Preadditive D']
  [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
variable (G : DeltaFunctor A D)

end CategoryTheory.DeltaFunctor.postcomposeExactFunctor.target
