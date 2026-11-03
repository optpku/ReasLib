/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.CycleGroup.FlatPullback

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.CycleGroup

variable {S : Scheme.{u}} [UniversallyCatenary S]
variable (δ : S → ℤ) [IsDimensionFunction δ]
variable (X Y : Over S) [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
variable (f : X ⟶ Y) (r : ℕ) [Flat f.left] [Scheme.Hom.RelativeDimension f.left r]
variable (k : ℤ)

/- The fixed-dimension flat-pullback homomorphism is provided by the shared cycle API. -/

/- Forgetting the grading agrees with flat pullback of the underlying algebraic cycle. -/

variable (x : X.left)

/- Coefficients are computed from the scheme-theoretic inverse images of point closures. -/

end AlgebraicGeometry.CycleGroup
