/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.DeltaFunctor.Cohomological
public import ReasLib.CategoryTheory.Pretriangulated.DeltaFunctor.Morphism
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Naturality of the Cohomological Delta-Functor Construction

A morphism of pretriangulated delta functors induces a morphism of the
cohomological delta functors obtained by postcomposing with a fixed
homological functor.
-/

open CategoryTheory.Pretriangulated

noncomputable section

universe vA vB vD uA uB uD

namespace CategoryTheory.DeltaFunctor.toCohomologicalDeltaFunctor

variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable {B : Type uB} [Category.{vB} B] [Abelian B]
variable {D : Type uD} [Category.{vD} D] [Limits.HasZeroObject D]
  [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
variable (H : D ⥤ B) [H.IsHomological] [H.ShiftSequence ℤ]

end CategoryTheory.DeltaFunctor.toCohomologicalDeltaFunctor
