/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.IdealPower.Serre
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 15.89.4

@stack 05EB
-/

universe u v

section

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/- Lemma 15.89.4 (1) (Stacks 05EB): quotienting by the primary component leaves no
stage-one `I`-power torsion. -/

/- Lemma 15.89.4 (2) (Stacks 05EB): ideal-power torsion is closed under extensions. -/

end
