/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Smooth.Standard.Element.Selected
public import ReasLib.RingTheory.Smooth.Standard.Presentation.Fin
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite-presentation views of standard elements

This leaf bridges `Fin`-indexed initial-coordinate witnesses to the generic
standard-element predicates.
-/

@[expose] public section

universe u v

namespace Algebra

variable {R : Type u} [CommRing R] {A : Type v} [CommRing A] [Algebra R A]
variable (R)

namespace Presentation.IsElementaryStandard

end Presentation.IsElementaryStandard

namespace Presentation.IsStrictlyStandard

end Presentation.IsStrictlyStandard

namespace IsElementaryStandard

end IsElementaryStandard

namespace IsStrictlyStandard

end IsStrictlyStandard

end Algebra
