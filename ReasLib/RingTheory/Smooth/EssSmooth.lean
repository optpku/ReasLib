/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Algebra.TensorProduct.RightMap
public import ReasLib.RingTheory.EssentialFiniteness.Basic

/-!
# Essentially smooth algebras

This leaf owns the localization-of-a-smooth-algebra formulation of essential
smoothness and its basic introduction interfaces.
-/

@[expose] public section

universe u v w

namespace Algebra

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

/-- The essentially smooth algebra predicate used in Lemma 23.10.1 (0FCW): formal smoothness
together with essential finite presentation.  The equivalent localization-of-a-smooth-algebra
presentation is exposed by `Algebra.essSmooth_iff_exists_smooth`. -/
@[stacks 0FCW "essentially smooth algebra predicate"]
class EssSmooth : Prop where
  /-- An essentially smooth algebra is formally smooth. -/
  formallySmooth : FormallySmooth R S
  /-- An essentially smooth algebra is essentially finitely presented. -/
  essFinitePresentation : EssFinitePresentation R S

attribute [instance] EssSmooth.formallySmooth EssSmooth.essFinitePresentation 

end Algebra

namespace RingHom

/-- The map-first essentially smooth predicate used in Lemma 23.10.1 (0FCW), formed using the
algebra structure induced by the map itself. -/
@[algebraize RingHom.EssSmooth.toAlgebra,
  stacks 0FCW "essentially smooth ring-map predicate"]
def EssSmooth {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) : Prop :=
  @Algebra.EssSmooth R S _ _ f.toAlgebra

namespace EssSmooth

variable {R : Type u} {S : Type v} {T : Type*}
variable [CommRing R] [CommRing S] [CommRing T]

end EssSmooth

end RingHom
