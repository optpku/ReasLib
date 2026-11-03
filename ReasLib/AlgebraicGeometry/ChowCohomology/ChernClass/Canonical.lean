/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Reanchor
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.RankDecomposition

/-!
# The canonical operational Chern-class theory

The Chern classes `c_i(E) ∈ A^i(X)` of a finite locally free module, glued from
the fixed-rank classes on the clopen rank loci (Stacks, Remark 0ESW), form a
base-wide Chern-class theory.  Following the source, the classes are only
defined for finite locally free modules; on any other module the theory uses the
zero bivariant class, and every field which is not trivially true for zero
assumes finite local freeness.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.ChernClass

variable {S : Scheme.{u}} (δ : S → ℤ) [UniversallyCatenary S] [IsDimensionFunction δ]

end AlgebraicGeometry.ChernClass
