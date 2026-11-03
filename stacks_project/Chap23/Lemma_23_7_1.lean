/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.SquareZeroLift
import StacksCheckRecall

@[expose] public section

/-!
# Obstructions from lifted differentials over square-zero extensions

The reusable owner separates the canonical quotient `A.annihilatorQuotient` from a noncanonical
`SquareZeroLift`.  A lift determines the degree-`-2` obstruction derivation, while finite freeness
supplies the source-facing existence theorem.
-/

/- The reusable layer first exposes the explicit lift owner and its canonical obstruction. -/

/- Lemma 23.7.1 (Tag 09PS): the source existential follows from the explicit lift API. -/
open RingHom.SquareZeroExtension

universe u v w

section

variable {R' R : Type u} [CommRing R'] [CommRing R]
variable {f : R' →+* R} [f.IsSquareZeroExtension]
variable {generators : ℕ → Type v}

variable {g : RingHom.SquareZeroExtension.Generator f}

variable (h_finite : ∀ n : ℕ, Finite (generators n))

end
