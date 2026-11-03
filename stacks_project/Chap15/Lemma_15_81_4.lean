/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.FinitePresentation.Relative.Localization
import StacksCheckRecall

/-!
Lemma 15.81.4 (065A): localization of a relatively finitely presented module.

@stack 065A
-/

@[expose] public section

universe u v w

variable {R : Type u} [CommRing R] {f : R}
variable {A : Type v} [CommRing A] [Algebra R A] [Algebra (Localization.Away f) A]
variable [IsScalarTower R (Localization.Away f) A]
variable [Algebra.FiniteType (Localization.Away f) A]
variable {g : A} {M : Type w} [AddCommGroup M] [Module A M]

/- Lemma 15.81.4 (065A): localizing over the target turns relative finite presentation over
`Localization.Away f` into relative finite presentation over `R`. -/

