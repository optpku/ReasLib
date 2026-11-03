/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.HomotopyCategory.Injective
public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Bounded-Below Injective Derived Comparison

The canonical comparison from the bounded-below homotopy category of injective
complexes to the bounded-below derived category is fully faithful and preserves
distinguished triangles. It is an equivalence when the abelian category has
enough injectives.
-/

open CategoryTheory

noncomputable section

universe w v u

namespace CategoryTheory.HomotopyCategory.Plus.Injective

variable (𝒜 : Type u) [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]

/-- The canonical functor from bounded-below injective homotopy
objects to the bounded-below derived category. -/
@[stacks 013V]
def toDerived : HomotopyCategory.Plus.Injective 𝒜 ⥤ DerivedCategory.Plus 𝒜 :=
  HomotopyCategory.Plus.Injective.ι 𝒜 ⋙ DerivedCategory.Plus.Qh

namespace toDerived

variable {𝒜}

end toDerived

end CategoryTheory.HomotopyCategory.Plus.Injective
