/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.CycleGroup.FlatPullback

open CategoryTheory AlgebraicGeometry

universe u

section

variable {S : Scheme.{u}} [UniversallyCatenary S]
variable (δ : S → ℤ) [IsDimensionFunction δ]
variable (X Y : Over S) [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
variable (f : X ⟶ Y) (r : ℕ) [Flat f.left] [Scheme.Hom.RelativeDimension f.left r]
variable (k : ℤ)

/- Definition 42.14.1: Flat pullback sends a degree-`k` cycle on `Y` to the degree-`k + r`
cycle on `X` obtained by extending the scheme-theoretic inverse-image cycle of each integral
generator additively. -/

variable (x : X.left)

end
