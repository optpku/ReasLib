/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Integral
public import Mathlib.Topology.Sets.Closeds
public import Mathlib.Topology.Sober
public import stacks_project.Chap66.Definition_66_12_5_Reduced
public import stacks_project.Chap68.Lemma_68_12_3
public import stacks_project.Chap68.Proposition_68_12_4
public import stacks_project.Chap72.Definition_72_4_1_Integral

/-!
# Points, irreducible closed subsets, and integral closed subspaces

On a decent algebraic space, the sober space of points is in bijection with
irreducible closed subsets via singleton closures. Each irreducible closed
subset carries a canonical integral closed subspace, namely its reduced
induced structure, recovered uniquely up to a morphism over the ambient space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
