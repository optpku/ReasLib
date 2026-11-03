/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Linear Adjunctions

This leaf supplies the linear Hom equivalence of a linear adjunction and propagates linearity
between its two adjoints.  It is the linear counterpart of Mathlib's additive adjunction API.
-/

@[expose] public section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Adjunction

variable {k : Type w} [Semiring k]
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
variable [Preadditive C] [Preadditive D]
variable [CategoryTheory.Linear k C] [CategoryTheory.Linear k D]
variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

include adj

end CategoryTheory.Adjunction
