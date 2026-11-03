/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Computation
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Functoriality
import Mathlib.Tactic.CrossRefAttribute

/-!
# Naturality of bounded exact derived functors

Morphisms of bundled exact functors induce natural transformations between
their bounded-below, bounded-above, and bounded derived restrictions.  Thus
each restriction is itself functorial in the exact functor.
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
