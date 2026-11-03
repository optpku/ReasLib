/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeTheoreticImage.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Factorization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Topology
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale

/-!
# Scheme-theoretic images of reduced algebraic spaces

The scheme-theoretic image of a morphism from a reduced algebraic space is the
reduced induced closed structure on the closure of its point-image. Formation
of this image commutes with étale base change.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace IsSchemeTheoreticImage

end IsSchemeTheoreticImage

end AlgebraicGeometry.AlgebraicSpace
