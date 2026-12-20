/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Abelian.Subobject
public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
public import ReasLib.CategoryTheory.Generator.Subobject
public import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Subobject bounds from a separator

The factor-set map sends a subobject of `X` to the set of morphisms from a fixed
object that factor through it.  A separator makes this map injective, yielding chain
and cardinality bounds for subobjects.
-/

@[expose] public section

open CategoryTheory.Limits

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {G X : C}

namespace Subobject

/-- The morphisms `G ⟶ X` that factor through a subobject `S` of `X`. -/
@[stacks 0E8N "factor-set owner"]
def factorSet (S : Subobject X) (G : C) : Set (G ⟶ X) :=
  { f | S.Factors f }

namespace GeneratorBound

variable [Preadditive C] [Balanced C] [HasKernels C]

end GeneratorBound

end Subobject

end CategoryTheory
