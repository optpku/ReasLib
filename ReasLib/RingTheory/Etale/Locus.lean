/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Smooth.Fiber
public import ReasLib.RingTheory.Etale.LocalRing
public import ReasLib.RingTheory.Unramified.Locus

/-!
# Tools for studying the étale locus

This module brings together the theory of essentially étale maps and the
unramified locus, which consists of the primes where the localized algebra is
unramified. It also re-exports Mathlib's results on smoothness and fibers.
-/

@[expose] public section

universe u v

namespace Algebra.IsEtaleAt

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

end Algebra.IsEtaleAt

end
