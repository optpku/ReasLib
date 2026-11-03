/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Injective.Torsion
import StacksCheckRecall

@[expose] public section

universe u v

variable (R : Type u) [CommRing R] [IsNoetherianRing R]
variable (I : Type v) [AddCommGroup I] [Module R I] [Module.Injective R I]

/- Lemma 47.3.9 (1): The submodule of an injective module consisting of the elements
annihilated by some power of `f` is injective. -/

/- Lemma 47.3.9 (2): The `J`-power torsion submodule of an injective module is
injective. -/

