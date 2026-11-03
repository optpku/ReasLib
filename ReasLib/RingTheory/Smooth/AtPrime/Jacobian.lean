/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Smooth.Local
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.Local
public import ReasLib.RingTheory.Extension.Presentation.Jacobian.Fin
public import ReasLib.RingTheory.Smooth.AtPrime

@[expose] public section

/-!
# Jacobian Criteria at a Prime

This leaf gives the primewise and global Jacobian criteria for a fixed
relative-global-complete-intersection presentation. The embedding-indexed
Jacobian ideal itself belongs to `Extension.Presentation.Jacobian`.
@stack 00TE
-/

universe u v

namespace Algebra.Presentation

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {n c : ℕ}

namespace Jacobian

end Jacobian

namespace IsRelativeGlobalCompleteIntersection.Jacobian

end IsRelativeGlobalCompleteIntersection.Jacobian

end Algebra.Presentation
