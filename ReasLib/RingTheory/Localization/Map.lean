/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Algebra structures on maps of localizations

This file provides the canonical algebra structure induced by a ring map that carries one
denominator submonoid into another. It is a named construction rather than a global instance, so
that users can select it without introducing localization diamonds.

@stack 07F9
-/

@[expose] public section

universe u v

namespace Localization

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
variable {S : Submonoid A} {S' : Submonoid B}

/-- The algebra structure on `Localization S → Localization S'` induced by `A → B` when the
image of `S` lies in `S'`. -/
@[stacks 07F9 "localization map algebra structure", implicit_reducible]
noncomputable def mapAlgebra (h : S ≤ S'.comap (algebraMap A B)) :
    Algebra (Localization S) (Localization S') :=
  RingHom.toAlgebra (IsLocalization.map (Localization S') (algebraMap A B) h)

end Localization

namespace AlgHom

universe w

variable {R : Type u} {A : Type v} {Λ : Type w}
variable [CommRing R] [CommRing A] [CommRing Λ]
variable [Algebra R A] [Algebra R Λ]

end AlgHom
