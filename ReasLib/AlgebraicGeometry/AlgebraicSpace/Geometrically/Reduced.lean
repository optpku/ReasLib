/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocalRing.OverField
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Geometrically
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Reduced
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced

/-!
# Pointwise geometric reducedness of algebraic spaces

Geometric reducedness of étale local rings characterizes geometric reducedness
pointwise, and agrees with the corresponding property for schemes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CommRingCat

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {k : Type u} [Field k]

end AlgebraicGeometry.AlgebraicSpace
