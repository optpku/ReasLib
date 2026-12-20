/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.CompleteIntersection.Local
public import ReasLib.RingTheory.FormalFiber.FieldProperty.Laws

/-!
# Local complete intersections as a formal-fiber property

`FieldAlgebraProperty.localCompleteIntersectionRing` expresses the local complete
intersection condition in the interface for formal fibers. It depends only on the
underlying ring of the field algebra. The ring must be Noetherian, and the
maximal-ideal completion of every prime localization must be a complete intersection.
-/

@[expose] public section

universe u v

namespace FieldAlgebraProperty

/-- The intrinsic local-complete-intersection property of a field algebra, independent of its
displayed ground field. -/
abbrev localCompleteIntersectionRing : FieldAlgebraProperty.{u, v} :=
  fun _ R ↦ IsLocalCompleteIntersectionRing R

namespace localCompleteIntersectionRing

end localCompleteIntersectionRing

end FieldAlgebraProperty
