/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Smooth.Standard.Element.Fin
public import ReasLib.RingTheory.Smooth.Standard.Localization.Selected
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite-coordinate standard elements and principal localizations

This leaf specializes localization results to the source-facing `Fin`-indexed
presentation predicates.
-/

@[expose] public section

universe u v

namespace Algebra.Presentation

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
variable {n m : ℕ}

namespace IsElementaryStandard

end IsElementaryStandard

namespace IsStrictlyStandard

end IsStrictlyStandard

end Algebra.Presentation
