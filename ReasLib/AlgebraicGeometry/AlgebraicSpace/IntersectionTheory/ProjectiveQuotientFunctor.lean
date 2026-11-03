/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InvertibleQuotient.Pullback

/-! Actual E-dependent quotient functor, before constructing its small representing atlas.
No projective bundle, tautological line, or higher Chern family is selected here.
-/
@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open CategoryTheory.MonoidalCategory
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.ProjectiveQuotientFunctor
variable {S : Scheme.{u}} {X : AlgebraicSpace S} 

end AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.ProjectiveQuotientFunctor
