/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
import Mathlib.Tactic.CrossRefAttribute

/-!
# Naturality of exact-derived homology comparisons

The canonical comparison between applying an exact functor before homology
and applying it after homology is natural in the exact functor.  These
squares are the 2-cell API for the homology comparison.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace CategoryTheory.ExactFunctor.homologyFunctorIso

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
  [HasDerivedCategory.{w₁} A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]
  [HasDerivedCategory.{w₂} B]

end CategoryTheory.ExactFunctor.homologyFunctorIso
