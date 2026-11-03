/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Unramified.Finite
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Localization.Away.Idempotent

/-!
# The diagonal of a formally unramified algebra

For an essentially finite-type formally unramified algebra, Mathlib's
canonical separability element cuts out the diagonal as localization at an
idempotent.  The public localization statement is map-level and does not ask
callers to install an algebra structure on the multiplication map.

@stack 02FL
-/

@[expose] public section

open scoped TensorProduct

universe u v

namespace Algebra.FormallyUnramified.Diagonal

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]
variable [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S]

end Algebra.FormallyUnramified.Diagonal
