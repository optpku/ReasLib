/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Sets.Closeds
public import stacks_project.Chap66.Lemma_66_4_6_Topology
public import stacks_project.Chap75.Definition_75_3_2_SupportedOn
public import stacks_project.Chap75.Lemma_75_13_6_PseudoCoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.PerfectApproximation

universe u

/- Definition 75.14.1: approximation for a closed subset, a quasi-coherent derived
object, and an integer is the existence of a supported perfect approximation. -/

open CategoryTheory AlgebraicGeometry TopologicalSpace

