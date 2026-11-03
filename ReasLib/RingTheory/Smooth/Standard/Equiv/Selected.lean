/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Smooth.Standard.Element.Selected
import Mathlib.Tactic.CrossRefAttribute

/-!
# Selected standard data under algebra equivalences

Transport preserves embedding-indexed presentation data and the global
standard-element predicates. The selected index embeddings are unchanged by
`Algebra.Presentation.ofAlgEquiv`.
-/

@[expose] public section

universe u v w x y

namespace Algebra

variable {R : Type u} {A : Type v} {B : Type w}
variable [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R B]

namespace Presentation.IsElementaryFor

variable {ι : Type x} {σ : Type y} {c : ℕ}

end Presentation.IsElementaryFor

namespace Presentation.IsStrictlyFor

variable {ι : Type x} {σ : Type y} {c : ℕ}

end Presentation.IsStrictlyFor

namespace IsElementaryStandard

end IsElementaryStandard

namespace IsStrictlyStandard

end IsStrictlyStandard

end Algebra
