/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Ideal.Pure
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Ideal.Idempotent
public import ReasLib.RingTheory.Ideal.Pure.Projective

/-!
# Pure Ideals and the Prime Spectrum

@stack 04PU
@stack 05KK

This leaf contains the bridge between a pure ideal and the topology of its
zero locus. It is independent of any finite-projectivity application.
-/

@[expose] public section

universe u

namespace Ideal.Pure

variable {R : Type u} [CommRing R]

end Ideal.Pure
