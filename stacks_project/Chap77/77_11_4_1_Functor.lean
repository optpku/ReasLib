/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Subfunctor.Basic
public import stacks_project.Chap67.Definition_67_40_1_FiniteType
public import stacks_project.Chap77.Lemma_77_11_2_InDimensions
public import stacks_project.Chap77.«77_7_1_1_BaseChange»
public import stacks_project.Chap77.«77_7_1_1_IsomorphismFunctor»

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Flattening.InDimensions

/-!
# The flat-in-dimensions functor on algebraic spaces

Typed checks of the canonical functor and its flatness specifications, retaining
the import surface used by existing consumers.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry CategoryTheory.Limits
open AlgebraicGeometry.AlgebraicSpace

universe u

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) 
variable [LocallyOfFiniteType f]   (n : ℕ)

