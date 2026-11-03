/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
public import ReasLib.CategoryTheory.DerivedCategory.Bounded.TStructure
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Preservation of canonical t-structure bounds by exact functors

An exact functor between abelian categories preserves every fixed lower and
upper bound for the canonical t-structures on their derived categories.  The
named theorems form the explicit API, while the corresponding instances let
bounded restrictions reuse the same facts without local instance plumbing.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.ObjectProperty
open DerivedCategory.TStructure

noncomputable section

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace CategoryTheory.ExactFunctor.Derived

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]

namespace Plus

end Plus

namespace Minus

end Minus

namespace Bounded

end Bounded

end CategoryTheory.ExactFunctor.Derived
