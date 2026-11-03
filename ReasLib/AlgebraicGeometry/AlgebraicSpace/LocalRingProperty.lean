/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.GermProperty.LocalRing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GermProperty

/-!
# Local-ring properties on algebraic spaces

A local-ring property holds at a point of an algebraic space when it holds on the stalk
of an étale scheme chart through that point. For étale-local germ properties this agrees
with the universal chart condition and with stalk evaluation on schemes.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

namespace AlgebraicSpace

namespace localRingHas

end localRingHas

end AlgebraicSpace

end AlgebraicGeometry
