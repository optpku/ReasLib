/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Sober
public import stacks_project.Chap65.Definition_65_12_1_Subspace
public import stacks_project.Chap65.Definition_65_13_2_Separation
public import stacks_project.Chap66.Lemma_66_12_3
public import stacks_project.Chap68.Definition_68_22_1_GenericPoints
public import stacks_project.Chap68.Lemma_68_12_8_Decent
public import stacks_project.Chap72.Definition_72_4_1_Integral
public import stacks_project.Chap72.Lemma_72_4_7_IntegralClosed

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Separation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.IrreducibleComponent

/-!
# Irreducible components of closed subspaces

The component constructions and their specifications are provided by the shared
mathematical owners. These checks preserve the component API for chapter consumers.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.ClosedSubspace

universe u

#check (_root_.genericPoints.equiv :
  ∀ {α : Type u} [TopologicalSpace α] [T0Space α] [QuasiSober α],
    _root_.genericPoints α ≃ irreducibleComponents α)

#check (_root_.genericPoints.isGenericPoint_ofComponent :
  ∀ {α : Type u} [TopologicalSpace α] [QuasiSober α]
    (T : irreducibleComponents α),
    IsGenericPoint (_root_.genericPoints.ofComponent T).1 (T : Set α))

