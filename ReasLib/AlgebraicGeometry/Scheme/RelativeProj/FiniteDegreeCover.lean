/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Functor
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A common degree for a quasi-compact test scheme

Pull back the complete positive-degree cover, choose an actual finite subcover,
and take the product of its degrees. The canonical degree transitions put every
selected piece in that single common chart. No quasi-compactness assumption is
placed on the base or on the whole relative projective spectrum.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped BigOperators AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RelativeProjFunctor

variable {S : Scheme.{u}} {𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf}

end AlgebraicGeometry.RelativeProjFunctor
