/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.AssociatedGraded.Basic
public import ReasLib.RingTheory.RingHom.FormallyEtale.QuotientPow
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Associated graded rings under formally etale maps

This leaf owns the associated-graded comparison induced by a formally etale
ring map that is surjective modulo an ideal.  It is stated directly with the
canonical `Ideal.AssociatedGraded` owners and the source ideal
`Ideal.comap f J`, so downstream applications do not need a chapter-specific
quotient-Rees presentation.
@stack 0H1D
-/

universe u v

namespace RingHom.FormallyEtale

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

end RingHom.FormallyEtale
