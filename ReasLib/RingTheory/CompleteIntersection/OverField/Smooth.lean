/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CompleteIntersection.OverField
public import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.OverField
public import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.StandardSmooth

@[expose] public section

/-!
# Smooth Algebras over a Field as Local Complete Intersections

This leaf records the intrinsic consequence of smoothness over a field.  The
standard-smooth cover and the relative-global complete-intersection bridges
remain owned by their respective layers.
-/

universe u v

namespace Algebra

namespace Smooth

variable {k : Type u} [Field k]
variable {S : Type v} [CommRing S] [Algebra k S]

end Smooth

end Algebra
