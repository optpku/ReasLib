/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.LocalCohomology.FundamentalClass.Presentation

/-!
# Local presentations for the fundamental class

This module re-exports the category of charts used to present the local
cohomology fundamental class of a closed immersion. A chart either gives
equations on an ambient open or is disjoint from the closed support. The
chart category uses inclusions of ambient opens and has a functor that sends
each chart to its open.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.LocalCohomology

variable {X Z : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom.LocalCohomology

end
