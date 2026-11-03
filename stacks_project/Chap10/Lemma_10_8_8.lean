/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import StacksCheckRecall

/-!
# Homology and directed colimits of modules

@stack 00DB
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ShortComplex

universe u v

noncomputable section

variable {R : Type u} [Ring R]
variable {I : Type v} [Preorder I]
variable {L M N : I ⥤ ModuleCat R}
variable {φ : L ⟶ M} {ψ : M ⟶ N}

variable [IsDirectedOrder I]

@[stacks 00DB "short-complex diagrams in a functor category"]
#check @ShortComplex.functorEquivalence

@[stacks 00DB "homology functor"]
#check @ShortComplex.homologyFunctor

@[stacks 00DB "canonical colimit comparison"]
#check @CategoryTheory.Limits.colimit.post
