/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Hilbert.Functor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeOver.ValuativeCriterion

/-!
# Hilbert functors and the valuative criterion

This module brings together the Hilbert functor setup for proper, flat,
finitely presented families of closed subspaces and the existence part of the
valuative criterion for presheaves on schemes over an algebraic space. The
criterion asks for a generic point of the presheaf to extend over a dominating
extension of the valuation ring.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hilbert

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.Hilbert
