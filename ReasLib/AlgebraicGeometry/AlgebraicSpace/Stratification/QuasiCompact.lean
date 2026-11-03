/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Stratification.Finite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Absolute

/-!
# Finite nested open filtrations of qcqs algebraic spaces by scheme strata

Terminating nested open subspaces of a quasi-compact absolutely
quasi-separated algebraic space together with quasi-compact separated-scheme
surjective étale presentations that are isomorphisms over the successive
reduced differences.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

namespace QuasiCompactFiniteSchemeStratumFiltration

end QuasiCompactFiniteSchemeStratumFiltration

end AlgebraicGeometry.AlgebraicSpace
