/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.LocallyQuasiFinite
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Topology.Order
public import stacks_project.Chap101.Definition_101_4_1_Separation
public import stacks_project.Chap101.Definition_101_13_2_Closed
public import stacks_project.Chap101.Lemma_101_17_5_LocallyOfFiniteType

/-!
# Locally quasi-finite morphisms of algebraic stacks

A morphism of algebraic stacks is locally quasi-finite when it is quasi-DM,
locally of finite type, and every field-valued 2-fibre has discrete space of
points. Competing topologies on `Points` remain explicit parameters.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

end AlgebraicGeometry.AlgebraicStack
