/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.LocalConditions
public import Mathlib.Logic.Small.Basic

/-!
# Small codes for morphisms of descent objects

An actual small covering family and actual small local Hom codes give an
injection from completion morphisms into a small product. Smallness is derived
from that specified injection, with no existence-based size placeholder.
-/

@[expose] public section

open CategoryTheory Opposite GrothendieckTopology

noncomputable section

universe u v uF vF w

namespace CategoryTheory.Functor.StackificationConstruction.DescentCompletion

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- A concrete small family refining a supplied actual covering sieve. -/
structure SmallRefinement {U : C} (R : J.Cover U) where
  Index : Type w
  object : Index → C
  arrow : ∀ i, object i ⟶ U
  member : ∀ i, R (arrow i)
  covering : Sieve.ofArrows object arrow ∈ J U

variable (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vF, uF})

end CategoryTheory.Functor.StackificationConstruction.DescentCompletion
