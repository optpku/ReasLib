/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap72.Lemma_72_4_7_IntegralClosed
import StacksCheckRecall

/-!
# Lemma 72.4.7

Let `S` be a scheme. Let `X` be a decent algebraic space over `S`. There are
canonical bijections between the set of points of `X`, the set of irreducible
closed subsets of `Points X`, and the set of integral closed subspaces of `X`.
The bijection from points to irreducible closed subsets sends `x` to
`closure {x}`. The bijection from integral closed subspaces to irreducible
closed subsets sends `Z` to `Z.pointsSet`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 72.4.7. For a decent algebraic space, points, irreducible closed subsets,
and integral closed subspaces are canonically in bijection. The maps to irreducible
closed subsets are singleton closure and the underlying support, respectively. -/

#check (coe_irreducibleEquivPoints_symm_apply :
  ∀ {α : Type u} [TopologicalSpace α] [QuasiSober α] [T0Space α] (x : α),
    (irreducibleSetEquivPoints.toEquiv.symm x : Set α) = closure {x})

end AlgebraicGeometry.AlgebraicSpace
