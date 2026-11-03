/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CompleteIntersection.OverField.Equidimensional
public import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.Basic
public import ReasLib.RingTheory.KrullDimension.Relative

@[expose] public section

/-!
# Relative Dimension of Global Complete Intersections

This module relates the local dimensions of residue-field fibers of a relative
global complete-intersection presentation to its presentation dimension.
-/

universe u v

namespace Algebra

namespace Presentation

section

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
variable {n c : ℕ}

namespace IsRelativeGlobalCompleteIntersection

end IsRelativeGlobalCompleteIntersection

end

end Presentation

end Algebra
