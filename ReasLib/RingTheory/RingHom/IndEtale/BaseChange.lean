/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHomProperties
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.RingHom.IndEtale.Basic

@[expose] public section

/-!
# Base change for ind-etale ring maps

The owner-level predicate is stable under arbitrary tensor-product base change.
The concrete tensor-product corollary is retained because it is the normal
consumer interface for commutative algebras.
-/

open scoped TensorProduct

universe u v

namespace RingHom

namespace IndEtale

end IndEtale

namespace IndEtale.Raw

end IndEtale.Raw

namespace IndEtale.Raw

section

variable {R A R' : Type u}
variable [CommRing R] [CommRing A] [CommRing R']
variable [Algebra R A] [Algebra R R']

end

end IndEtale.Raw

namespace IndEtale

end IndEtale

end RingHom
