/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Cech.Torsion.IdealPower
import StacksCheckRecall

/-!
# Lemma 15.89.3

@stack 05EA
-/

@[expose] public section

universe u v w

section

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {ι : Type w} [Finite ι]

/- Lemma 15.89.3 (05EA): for a finite generating family of `I`, the
vanishing of `M[I]`, vanishing of all positive power-torsion stages, and
injectivity of the principal-open localization-family map are equivalent. -/

/- The reusable implication from localization-family injectivity to every
positive power-torsion stage. -/

end
