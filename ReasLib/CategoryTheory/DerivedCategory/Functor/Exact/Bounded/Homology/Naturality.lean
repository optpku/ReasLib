/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Homology
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Naturality
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology.Naturality
import Mathlib.Tactic.CrossRefAttribute

/-!
# Naturality of bounded exact-derived homology comparisons

The homology comparisons on bounded-below, bounded-above, and bounded
derived categories are natural in morphisms of bundled exact functors.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace CategoryTheory.ExactFunctor.Derived

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
  [HasDerivedCategory.{w₁} A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]
  [HasDerivedCategory.{w₂} B]

namespace Plus.homologyFunctorIso

end Plus.homologyFunctorIso

namespace Minus.homologyFunctorIso

end Minus.homologyFunctorIso

namespace Bounded.homologyFunctorIso

end Bounded.homologyFunctorIso

end CategoryTheory.ExactFunctor.Derived
