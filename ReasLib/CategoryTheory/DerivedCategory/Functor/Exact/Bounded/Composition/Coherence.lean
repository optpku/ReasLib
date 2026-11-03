/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Composition.Naturality
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Identity
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Composition.Coherence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Coherence of bounded exact-derived functors

The identity and composition comparisons for exact functors on the
bounded-below, bounded-above, and bounded derived categories satisfy the
pseudofunctor associativity and unit laws.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.ExactFunctor.Derived

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]
variable {C : Type u₃} [Category.{v₃} C] [Abelian C] [HasDerivedCategory.{w₃} C]
variable {D : Type u₄} [Category.{v₄} D] [Abelian D] [HasDerivedCategory.{w₄} D]

namespace Plus.compFunctorIso

end Plus.compFunctorIso

namespace Minus.compFunctorIso

end Minus.compFunctorIso

namespace Bounded.compFunctorIso

end Bounded.compFunctorIso

end CategoryTheory.ExactFunctor.Derived
