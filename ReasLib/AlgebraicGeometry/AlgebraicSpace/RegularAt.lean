/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Topology

/-!
# Regularity of an algebraic space at a point

An algebraic space is regular at a point when the local ring of every étale scheme chart
through that point is a regular local ring. Equivalently, this holds for some such chart.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace RegularAt

end RegularAt

end AlgebraicGeometry.AlgebraicSpace
