/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Degree.GradedPullback

/-!
# Comparison data for relative projective-spectrum functors

This leaf packages a chosen graded pullback together with the pointwise data
needed to compare the associated degreewise relative projective-spectrum
functors.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {S S' : Scheme.{u}}
variable {𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf}
variable {d : ℕ}

namespace RelativeProjDegreeFunctorPullback

end RelativeProjDegreeFunctorPullback

namespace RelativeProjDegreeFunctorBaseChangeComparison

end RelativeProjDegreeFunctorBaseChangeComparison

namespace RelativeProjDegreeFunctorPullback

end RelativeProjDegreeFunctorPullback

end AlgebraicGeometry.Scheme
