/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Extension.Presentation.Jacobian.BaseChange
public import ReasLib.RingTheory.Extension.Presentation.RelationIdeal.BaseChange
public import ReasLib.RingTheory.Smooth.Standard.Element.Selected
import Mathlib.Tactic.CrossRefAttribute

/-!
# Base change for selected standard data

This leaf owns base-change results for embedding-indexed presentation data and
for the presentation-independent standard-element predicates.
-/

@[expose] public section

open scoped TensorProduct

universe u v w t x

section

variable {R : Type u} {A : Type v} {R' : Type w}
variable [CommRing R] [CommRing A] [CommRing R']
variable [Algebra R A] [Algebra R R']

namespace Algebra.Presentation.IsElementaryFor

variable {ι : Type t} {σ : Type x} {c : ℕ}

end Algebra.Presentation.IsElementaryFor

namespace Algebra.Presentation.IsStrictlyFor

variable {ι : Type t} {σ : Type x} {c : ℕ}

end Algebra.Presentation.IsStrictlyFor

namespace Algebra

end Algebra

end
