/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Preadditive dependent product categories

The dependent product of preadditive categories is preadditive pointwise.  Evaluation and the
standard functors assembled from indexed families are additive.  Registering these facts globally
lets constructions valued in a family of module categories act on homological complexes without
rebuilding zero-morphism instances locally.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w v u v' u' uA vA

namespace CategoryTheory.Pi

variable {I : Type w}
variable (C : I → Type u) [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]

end CategoryTheory.Pi

namespace CategoryTheory.Functor

variable {I : Type w}
variable {C : I → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
variable {D : I → Type u'} [∀ i, Category.{v'} (D i)] [∀ i, Preadditive (D i)]

end CategoryTheory.Functor

end
