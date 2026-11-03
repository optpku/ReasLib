/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
import Mathlib.Tactic.CrossRefAttribute

/-!
# Zero Functors

Functorial properties of the canonical zero functor, stated at the category-theoretic level rather
than for a particular module category.
-/

@[expose] public section

namespace CategoryTheory.Functor

open CategoryTheory.Limits
open scoped ZeroObject

universe v u

section

variable {C : Type u} [Category.{v} C] [HasZeroObject C]

end

section

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]

end

end CategoryTheory.Functor
