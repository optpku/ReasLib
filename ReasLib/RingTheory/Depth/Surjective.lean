/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Depth
public import ReasLib.RingTheory.Sequence.Regularity

@[expose] public section

/-!
# Depth Under Surjective Scalar Maps

@stack 00LI

This leaf owns the scalar-restriction invariance of regular-sequence lengths
and depth along a surjective algebra map.  The ideal-level statements are
independent of locality; local depth is their maximal-ideal specialization.
-/

universe u v w

namespace Ideal

variable {R : Type u} {S : Type v} {M : Type w}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

end Ideal

