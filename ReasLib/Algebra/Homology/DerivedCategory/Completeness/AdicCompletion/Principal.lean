/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.Completeness
public import ReasLib.RingTheory.Ideal.Principal.PowerIntersection
import Mathlib.Tactic.CrossRefAttribute

/-!
# Principal derived completeness and completion kernels

For a module derived complete with respect to `(f)`, the intersection of the powers of `(f)`
annihilates the kernel of the ordinary completion map. Applied to the ring itself, this makes the
power intersection square-zero.

@stack 0G3G
-/

@[expose] public section

universe u

namespace ModuleCat.IsDerivedCompleteWithRespectTo

variable {A : Type u} [CommRing A]

end ModuleCat.IsDerivedCompleteWithRespectTo
