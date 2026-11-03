/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.HenselianLocalRing.Unibranch

/-!
# Unibranch decent algebraic spaces

A decent algebraic space is unibranch at a point when its henselian local ring
there is unibranch, and unibranch when this holds at every point.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

section

variable {S : Scheme.{u}} (X : AlgebraicSpace S) [IsDecent X]

end

end AlgebraicGeometry.AlgebraicSpace
