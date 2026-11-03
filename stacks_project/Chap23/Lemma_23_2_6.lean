/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.LocallyNilpotent
import StacksCheckRecall

@[expose] public section

universe u

section

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]
variable {I : Ideal A} (gamma : DividedPowers I)

/- Lemma 23.2.6 (07GR): under quotient nilpotence of a prime, a divided-power ideal is locally
nilpotent exactly when that prime is nilpotent in the ambient ring. -/

end

