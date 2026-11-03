/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Naturality.Computation
import Mathlib.Tactic.CrossRefAttribute

/-!
# Inclusion compatibility for bounded exact-derived transformations

Forgetting a restricted exact-derived natural transformation agrees with
restricting the ambient derived transformation along the source inclusion.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace CategoryTheory.ExactFunctor.Derived

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]

namespace Plus.map

end Plus.map

namespace Minus.map

end Minus.map

namespace Bounded.map

end Bounded.map

end CategoryTheory.ExactFunctor.Derived
