/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.Basic
public import ReasLib.RingTheory.Extension.Presentation.Localization

@[expose] public section

/-!
# Local Data of Relative Global Complete Intersection Presentations

This leaf owns the prime-local relation sequence attached to a fixed relative
global complete intersection presentation.  The ordering of the relations is
part of the presentation data, so these statements belong here rather than at
the intrinsic algebra or ring-hom layer.

@stack 00SV
-/

noncomputable section

universe u v

namespace Algebra

namespace Presentation

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {n c : ℕ}

namespace IsRelativeGlobalCompleteIntersection

end IsRelativeGlobalCompleteIntersection

end Presentation

end Algebra
