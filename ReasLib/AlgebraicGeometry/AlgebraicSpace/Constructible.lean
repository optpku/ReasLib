/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.Topology.Constructible
public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison

/-!
# Étale-local constructibility for algebraic spaces

A subset of the points of an algebraic space is checked for constructibility after inverse
image along étale morphisms from schemes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Topology

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace IsEtaleLocallyConstructible

namespace forallAffine

end forallAffine

namespace existsSurjective

end existsSurjective

end IsEtaleLocallyConstructible

end AlgebraicGeometry.AlgebraicSpace
