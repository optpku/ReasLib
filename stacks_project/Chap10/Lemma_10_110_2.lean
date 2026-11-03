/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.GlobalDimension.Localization.AtPrime
import StacksCheckRecall

/-!
# Detecting a Global-Dimension Bound at Maximal Ideals

@stack 00O9
-/

@[expose] public section

universe u

variable {R : Type u} [CommRing R] [IsNoetherianRing R] (n : ℕ)

/- Lemma 10.110.2 (Stacks `00O9`): a commutative Noetherian ring has global dimension at most the
fixed bound `n` if and only if every maximal localization has global dimension at most `n`. -/

/- The prime-local and existential finite-global-dimension formulations are canonical companions
to the fixed maximal-local bound in the source. -/

