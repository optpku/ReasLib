/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.Basic
public import ReasLib.RingTheory.RingHom.Syntomic.Cover

@[expose] public section

/-!
# Lifting Relative Global Complete Intersections Across Quotients

@stack 00T0

This leaf separates the algebra-level lifting of a relative global complete
intersection from the syntomic principal-open cover that uses it.
-/

universe u v

namespace Algebra

namespace IsRelativeGlobalCompleteIntersection

variable {R : Type u} {T : Type v} [CommRing R] {I : Ideal R}
variable [CommRing T] [Algebra (R ⧸ I) T]

end IsRelativeGlobalCompleteIntersection

namespace Syntomic

variable {R : Type u} {Sbar : Type v} [CommRing R] {I : Ideal R}
variable [CommRing Sbar] [Algebra (R ⧸ I) Sbar]

end Syntomic

end Algebra
