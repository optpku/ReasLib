/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import ReasLib.Algebra.Module.StableFree
public import ReasLib.RingTheory.Smooth.Standard.Element.Selected
import Mathlib.Tactic.CrossRefAttribute

/-!
# Selected standard elements and principal localizations

This leaf relates embedding-indexed standard data and the global standard
predicates to principal localizations. It also owns the presentation-independent
eventual-power converses.
-/

@[expose] public section

universe u v w t

namespace Algebra

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

namespace Presentation.IsElementaryFor

variable {ι : Type w} {σ : Type t} [Finite ι] [Finite σ]

end Presentation.IsElementaryFor

namespace Presentation.IsStrictlyFor

variable {ι : Type w} {σ : Type t} [Finite ι] [Finite σ]

end Presentation.IsStrictlyFor

namespace IsElementaryStandard

end IsElementaryStandard

namespace IsStrictlyStandard

end IsStrictlyStandard

namespace IsElementaryStandard

end IsElementaryStandard

end Algebra
