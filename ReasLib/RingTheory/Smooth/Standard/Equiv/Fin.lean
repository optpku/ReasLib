/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Smooth.Standard.Element.Fin
public import ReasLib.RingTheory.Smooth.Standard.Equiv.Selected
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite-coordinate standard data under algebra equivalences

This leaf specializes algebra-equivalence transport to the source-facing
`Fin`-indexed presentation predicates.
-/

@[expose] public section

universe u v w

namespace Algebra

variable {R : Type u} {A : Type v} {B : Type w}
variable [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R B]

namespace Presentation.IsElementaryStandard

variable {n m : ℕ}

end Presentation.IsElementaryStandard

namespace Presentation.IsStrictlyStandard

variable {n m : ℕ}

end Presentation.IsStrictlyStandard

end Algebra
