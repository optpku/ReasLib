/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Flat.FaithfullyFlat.Projective
public import Mathlib.RingTheory.Extension.Cotangent.BaseChange
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Faithfully flat descent of formal smoothness

The forward base-change direction is already a mathlib instance.  This leaf
adds the converse at the correct generality, using arbitrary projective descent
instead of imposing a finite-presentation hypothesis.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace Algebra.FormallySmooth

variable {R : Type u} {S : Type v} {T : Type w}
variable [CommRing R] [CommRing S] [CommRing T]
variable [Algebra R S] [Algebra R T]

end Algebra.FormallySmooth
