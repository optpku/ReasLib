/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.DualNumber.Presentation
public import ReasLib.RingTheory.Flatness.MittagLeffler
import ReasLib.Algebra.Category.ModuleCat.DualNumber.ResidueQuotient
import ReasLib.RingTheory.Flatness.MittagLeffler.Equiv
import ReasLib.RingTheory.Flatness.MittagLeffler.Projective
import ReasLib.RingTheory.Flatness.MittagLeffler.Quotient
import ReasLib.RingTheory.Flatness.MittagLeffler.RestrictScalars

@[expose] public section

/-!
# Mittag-Leffler modules over the dual numbers

The square-zero module attached to a presentation is free after restriction to the base ring.
It yields the standard failure of ascent of the Mittag-Leffler property to the dual numbers.
-/

universe u v w₀ w₁

open scoped DualNumber

namespace Module.MittagLeffler.DualNumber

variable {R : Type u} [CommRing R]

end Module.MittagLeffler.DualNumber
