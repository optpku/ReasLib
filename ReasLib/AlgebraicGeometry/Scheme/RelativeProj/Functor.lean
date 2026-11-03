/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Representability
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Degree.Transition

/-!
# Relative projective-spectrum functors

This module packages a relative projective-spectrum functor together with its
representable positive-degree open charts, their canonical quadruple classifications,
and a covering map compatible with the specified degree transitions.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry

section

variable {S : Scheme.{u}}
variable (𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf)

namespace RelativeProjFunctor

end RelativeProjFunctor

end

end AlgebraicGeometry
