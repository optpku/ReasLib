/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Abelian.EnoughNegativeObjects
public import ReasLib.CategoryTheory.DerivedCategory.Bounded.SingleFunctor
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Shift.ShiftedHom
public import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Imports for functors out of bounded derived categories

This module re-exports the enough-negative-objects condition on abelian categories and the
single-object functor API for bounded derived categories. It also exposes Mathlib's API for
essential images, fully faithful functors, morphisms into shifts, and triangulated functors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe wA vA uA vD uD

namespace CategoryTheory.Functor

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
variable {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [_root_.CategoryTheory.IsTriangulated D]

end CategoryTheory.Functor
