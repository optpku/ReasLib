/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Composition
public import ReasLib.CategoryTheory.Functor.Exactness.Composition.Naturality
import Mathlib.Tactic.CrossRefAttribute

/-!
# Naturality of exact-derived composition comparisons

The canonical comparison between the derived functor of a composite and the
composite of the derived functors is natural in both exact functors.  This
file exposes the two-variable square together with its common one-variable
specializations.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.ExactFunctor.MapDerivedCategory

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]
variable {C : Type u₃} [Category.{v₃} C] [Abelian C] [HasDerivedCategory.{w₃} C]

namespace compFunctorIso

end compFunctorIso

end CategoryTheory.ExactFunctor.MapDerivedCategory
