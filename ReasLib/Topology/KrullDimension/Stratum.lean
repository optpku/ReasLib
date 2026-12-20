/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Topology.KrullDimension.Local
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Dimension strata of a topological space

This leaf owns the topological, ring-independent part of the dimension
stratification used by finite-type Cohen--Macaulay arguments. Clopen strata,
equidimensionality, and product decompositions belong to specialized leaves;
the present API only records the local-dimension fibers and their elementary
cover and bound operations.
-/

universe u

variable (X : Type u) [TopologicalSpace X]

/-- The stratum of `X` on which the local topological Krull dimension is
the natural number `d`. -/
@[stacks 00OV "local-dimension stratum"]
def topologicalKrullDimStratum (d : ℕ) : Set X :=
  {x | topologicalKrullDimAt x = d}

/-- Membership in a dimension stratum is the defining local-dimension equality. -/
@[simp, stacks 00OV "stratum membership"]
theorem mem_topologicalKrullDimStratum (x : X) (d : ℕ) :
    x ∈ topologicalKrullDimStratum X d ↔ topologicalKrullDimAt x = d := Iff.rfl

/- Proof strategy: use `Set.disjoint_left`; two membership equalities give
an equality of natural numbers after `exact_mod_cast`, contradicting `hde`. -/

/- Proof strategy: introduce distinct indices and apply
`disjoint_topologicalKrullDimStratum_of_ne`. -/

/- Proof strategy: rewrite indexed-union membership with `Set.mem_iUnion` and
then use `mem_topologicalKrullDimStratum`. -/

/- Proof strategy: prove the set equality pointwise and use
`mem_iUnion_topologicalKrullDimStratum_iff` in both directions. -/

/- Proof strategy: compare `topologicalKrullDimAt x` with the global dimension
using `topologicalKrullDimAt_le_topologicalKrullDim`, rewrite `hx`, and cast the resulting
`WithBot ℕ∞` inequality back to `ℕ`. -/

/- Proof strategy: embed the index set into `Set.Iic n` with
`topologicalKrullDimStratum_index_le_of_topologicalKrullDim_le`, then use
`Set.Finite.subset`. -/

/- Proof strategy: choose the natural stratum supplied by `hcover`, bound its
index with `topologicalKrullDimStratum_index_le_of_topologicalKrullDim_le`, and package
it as an element of `Fin (n + 1)`. -/
