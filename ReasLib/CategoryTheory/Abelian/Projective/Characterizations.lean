/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.Projective.Basic
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Characterizations of projective objects

This module re-exports the characterization of projective objects in an abelian
category by preservation of finite colimits under the preadditive co-Yoneda functor.
It also exposes bundled left exact, right exact, and exact functors and Mathlib's
cross-reference attributes.
-/

@[expose] public section

open CategoryTheory.Abelian
open CategoryTheory.Limits

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]

end CategoryTheory
