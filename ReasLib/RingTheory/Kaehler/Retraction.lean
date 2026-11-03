/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Smooth.Kaehler
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Cotangent Modules of Algebra Retractions

The cotangent module of the kernel of an `R`-algebra retraction inherits
finiteness and projectivity from the Kahler differentials of the ambient
algebra. The retraction itself supplies its left-inverse law, so callers do
not carry a redundant equation.
-/

@[expose] public section

open scoped TensorProduct

namespace KaehlerDifferential.Retraction

universe u v

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

end KaehlerDifferential.Retraction
