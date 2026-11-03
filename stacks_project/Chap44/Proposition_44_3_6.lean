/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Hilbert.SmoothProperCurve
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Hilbert

/- Proposition 44.3.6: the degree-`d` Hilbert functor of a geometrically irreducible smooth
proper curve over a field is representable. -/

/- The chosen degree-`d` representing scheme is a smooth proper variety of relative
dimension `d`. -/

/- Over every field extension `K/k`, rational points of the degree-`d` Hilbert scheme
correspond to degree-`d` effective divisors on the base-changed curve. -/

/- Addition of effective divisors of degrees `d₁` and `d₂` is finite locally free of rank
`(d₁ + d₂).choose d₁`. -/

end AlgebraicGeometry.Hilbert
