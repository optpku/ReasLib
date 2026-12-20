/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.RingTheory.Localization.Basic
public import ReasLib.RingTheory.Etale.Weakly
import Mathlib.Tactic.CrossRefAttribute

/-!
# Weakly etale localizations and filtered colimits

Weakly etale algebras include localizations and etale algebras, and are closed under filtered
colimits in the under-category over the fixed base ring.

@stack 092N
-/

@[expose] public section

open CategoryTheory Limits

universe u v w

namespace CommRingCat

/-- The morphism property on commutative rings whose arrows are weakly etale after installing the
algebra structure induced by the arrow. -/
@[stacks 092N "weakly etale morphism property"]
abbrev weaklyEtale : MorphismProperty CommRingCat :=
  RingHom.toMorphismProperty fun {A B} [CommRing A] [CommRing B] (f : A →+* B) ↦
    letI : Algebra A B := f.toAlgebra
    Algebra.WeaklyEtale A B

end CommRingCat

namespace Algebra.WeaklyEtale

section Localization

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

end Localization

section FilteredColimit

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {J : Type w} [Category.{w} J] [IsFiltered J]

end FilteredColimit

end Algebra.WeaklyEtale
