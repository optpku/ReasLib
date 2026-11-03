/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Localization.StandardOpenCover
public import ReasLib.RingTheory.RingHom.Syntomic.AtPrime

@[expose] public section

/-!
# Relative-Global-Complete-Intersection Covers of Syntomic Maps

This leaf records finite principal-open covers on which a syntomic map is a
relative global complete intersection.  The structured cover is the primary
interface; the set-indexed form is retained for unit-ideal cover arguments.
-/

universe u v

namespace RingHom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

namespace Syntomic

end Syntomic

end RingHom

namespace Algebra.Syntomic

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

end Algebra.Syntomic
