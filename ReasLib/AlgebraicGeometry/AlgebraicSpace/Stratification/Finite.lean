/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Stratification
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Reasonable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IsScheme

/-!
# Finite nested open filtrations of reasonable algebraic spaces by scheme strata

Terminating nested open subspaces of an algebraic space carry
separated-scheme surjective étale presentations
that are isomorphisms over the successive reduced differences.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

namespace FiniteSchemeStratumFiltration

end FiniteSchemeStratumFiltration

end AlgebraicGeometry.AlgebraicSpace
